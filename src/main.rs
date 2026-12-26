use ab_glyph::{Font, FontRef, PxScale, ScaleFont};
use memmap2::Mmap;
use softbuffer::{Context, Surface};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::ffi::{c_char, c_int, c_ulong, c_void};
use std::io::{IsTerminal, Read};
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use winit::application::ApplicationHandler;
use winit::dpi::LogicalSize;
use winit::event::{ElementState, MouseButton, MouseScrollDelta, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop, EventLoopProxy};
use winit::keyboard::{Key, NamedKey};
use winit::platform::wayland::WindowAttributesExtWayland;
use winit::window::{CursorIcon, Window, WindowId};

const SUPPORTED_EXTS: &[&str] = &[
    "png", "jpg", "jpeg", "jfif", "webp", "gif", "bmp", "tif", "tiff", "ico", "qoi", "ppm", "pgm",
    "pbm", "pnm", "tga", "dds", "hdr", "exr", "ff", "svg", "svgz", "avif", "heif", "heic", "hif",
    "jxl", "psd", "jp2", "j2k", "dng", "cr2", "cr3", "nef", "arw", "raf", "orf", "rw2", "pef",
    "srw",
];

const DEFAULT_WIN_W: u32 = 960;
const DEFAULT_WIN_H: u32 = 640;
const DEFAULT_SIDEBAR_W: u32 = 184;
const MIN_SIDEBAR_W: u32 = 110;
const MAX_SIDEBAR_W: u32 = 360;
const THUMB_MAX_DIM: u32 = 144;
const THUMB_CACHE_LIMIT: usize = 64;
const FULL_CACHE_LIMIT: usize = 5;
/// Byte budget for decoded images (mipmaps included); the displayed image is always kept.
const FULL_CACHE_BYTES: usize = 256 << 20;
/// Larger images are not preloaded, so the current one and both neighbors fit the budget.
const PRELOAD_MAX_BYTES: usize = FULL_CACHE_BYTES / 3;
const ITEM_PADDING: i32 = 8;
const ITEM_GAP: i32 = 6;
const THUMB_H: i32 = 96;
const LABEL_H: i32 = 22;
const ITEM_H: i32 = THUMB_H + LABEL_H + 8;
const MIN_ZOOM: f32 = 0.05;
const MAX_ZOOM: f32 = 50.0;

#[inline(always)]
const fn rgb(r: u8, g: u8, b: u8) -> u32 {
    ((r as u32) << 16) | ((g as u32) << 8) | (b as u32)
}

#[inline(always)]
const fn rgb_t(c: (u8, u8, u8)) -> u32 {
    rgb(c.0, c.1, c.2)
}

fn mix_rgb(a: (u8, u8, u8), b: (u8, u8, u8), t: f32) -> (u8, u8, u8) {
    let t = t.clamp(0.0, 1.0);
    let inv = 1.0 - t;
    (
        (a.0 as f32 * inv + b.0 as f32 * t).round().clamp(0.0, 255.0) as u8,
        (a.1 as f32 * inv + b.1 as f32 * t).round().clamp(0.0, 255.0) as u8,
        (a.2 as f32 * inv + b.2 as f32 * t).round().clamp(0.0, 255.0) as u8,
    )
}

#[derive(Clone, Copy)]
struct Theme {
    bg_canvas_rgb: (u8, u8, u8),
    bg_card_rgb: (u8, u8, u8),
    bg_canvas: u32,
    bg_sidebar: u32,
    bg_divider: u32,
    bg_card: u32,
    bg_card_hover: u32,
    bg_card_sel: u32,
    border_sel: u32,
    bg_thumb_empty: u32,
    text_normal: (u8, u8, u8),
    text_sel: (u8, u8, u8),
    text_muted: (u8, u8, u8),
    text_err: (u8, u8, u8),
}

impl Default for Theme {
    fn default() -> Self {
        Self {
            bg_canvas_rgb: (16, 16, 19),
            bg_card_rgb: (31, 31, 37),
            bg_canvas: rgb(16, 16, 19),
            bg_sidebar: rgb(24, 24, 28),
            bg_divider: rgb(44, 44, 52),
            bg_card: rgb(31, 31, 37),
            bg_card_hover: rgb(40, 40, 48),
            bg_card_sel: rgb(48, 63, 88),
            border_sel: rgb(106, 162, 245),
            bg_thumb_empty: rgb(20, 20, 24),
            text_normal: (198, 198, 208),
            text_sel: (242, 246, 255),
            text_muted: (138, 138, 148),
            text_err: (224, 112, 112),
        }
    }
}

fn gtk_config_paths() -> Vec<PathBuf> {
    let base = std::env::var_os("XDG_CONFIG_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".config")));
    let Some(cfg) = base else {
        return Vec::new();
    };
    vec![
        cfg.join("gtk-3.0").join("colors.css"),
        cfg.join("gtk-3.0").join("gtk.css"),
        cfg.join("gtk-4.0").join("colors.css"),
        cfg.join("gtk-4.0").join("gtk.css"),
    ]
}

fn gtk_css_mtime() -> Option<SystemTime> {
    gtk_config_paths()
        .into_iter()
        .filter_map(|p| std::fs::metadata(p).ok()?.modified().ok())
        .max()
}

fn strip_css_comments(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let bytes = input.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else {
            let ch = input[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn collect_gtk_css_colors(
    path: &Path,
    defs: &mut HashMap<String, String>,
    visited: &mut HashSet<PathBuf>,
    depth: usize,
) {
    if depth > 6 {
        return;
    }
    let canon = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    if !visited.insert(canon) {
        return;
    }
    let Ok(raw) = std::fs::read_to_string(path) else {
        return;
    };
    let clean = strip_css_comments(&raw);
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    for stmt in clean.split(';') {
        let s = stmt.trim();
        if let Some(rest) = s.strip_prefix("@import") {
            let r = rest.trim();
            let inner = if let Some(u) = r.strip_prefix("url(").and_then(|x| x.strip_suffix(')')) {
                u.trim()
            } else {
                r
            };
            let target = inner.trim_matches(|c| c == '"' || c == '\'');
            if !target.is_empty() && !target.starts_with("resource:") {
                let target_path = if Path::new(target).is_absolute() {
                    PathBuf::from(target)
                } else {
                    dir.join(target)
                };
                collect_gtk_css_colors(&target_path, defs, visited, depth + 1);
            }
        } else if let Some(rest) = s.strip_prefix("@define-color") {
            let r = rest.trim();
            if let Some((name, val)) = r.split_once(char::is_whitespace) {
                let name = name.trim();
                let val = val.trim();
                if !name.is_empty() && !val.is_empty() {
                    defs.insert(name.to_string(), val.to_string());
                }
            }
        }
    }
}

fn split_top_level_args(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        out.push(s[start..].trim());
    }
    out
}

fn parse_hex_color(hex: &str) -> Option<(u8, u8, u8)> {
    let h = hex.strip_prefix('#')?;
    match h.len() {
        3 | 4 => {
            let r = u8::from_str_radix(&h[0..1], 16).ok()?;
            let g = u8::from_str_radix(&h[1..2], 16).ok()?;
            let b = u8::from_str_radix(&h[2..3], 16).ok()?;
            Some((r * 17, g * 17, b * 17))
        }
        6 | 8 => {
            let r = u8::from_str_radix(&h[0..2], 16).ok()?;
            let g = u8::from_str_radix(&h[2..4], 16).ok()?;
            let b = u8::from_str_radix(&h[4..6], 16).ok()?;
            Some((r, g, b))
        }
        _ => None,
    }
}

fn resolve_css_color(
    expr: &str,
    defs: &HashMap<String, String>,
    depth: usize,
) -> Option<(u8, u8, u8)> {
    if depth > 10 {
        return None;
    }
    let s = expr.trim();
    if s.starts_with('#') {
        return parse_hex_color(s);
    }
    if let Some(name) = s.strip_prefix('@') {
        let val = defs.get(name.trim())?;
        return resolve_css_color(val, defs, depth + 1);
    }
    if let Some(inner) = s.strip_prefix("rgb(").and_then(|x| x.strip_suffix(')')) {
        let parts = split_top_level_args(inner);
        if parts.len() == 3 {
            let r = parts[0].parse::<f32>().ok()?.round().clamp(0.0, 255.0) as u8;
            let g = parts[1].parse::<f32>().ok()?.round().clamp(0.0, 255.0) as u8;
            let b = parts[2].parse::<f32>().ok()?.round().clamp(0.0, 255.0) as u8;
            return Some((r, g, b));
        }
    }
    if let Some(inner) = s.strip_prefix("rgba(").and_then(|x| x.strip_suffix(')')) {
        let parts = split_top_level_args(inner);
        if parts.len() >= 3 {
            let r = parts[0].parse::<f32>().ok()?.round().clamp(0.0, 255.0) as u8;
            let g = parts[1].parse::<f32>().ok()?.round().clamp(0.0, 255.0) as u8;
            let b = parts[2].parse::<f32>().ok()?.round().clamp(0.0, 255.0) as u8;
            return Some((r, g, b));
        }
    }
    if let Some(inner) = s.strip_prefix("mix(").and_then(|x| x.strip_suffix(')')) {
        let parts = split_top_level_args(inner);
        if parts.len() == 3 {
            let a = resolve_css_color(parts[0], defs, depth + 1)?;
            let b = resolve_css_color(parts[1], defs, depth + 1)?;
            let f = parts[2].parse::<f32>().ok()?;
            return Some(mix_rgb(a, b, f));
        }
    }
    if let Some(inner) = s.strip_prefix("shade(").and_then(|x| x.strip_suffix(')')) {
        let parts = split_top_level_args(inner);
        if parts.len() == 2 {
            let c = resolve_css_color(parts[0], defs, depth + 1)?;
            let f = parts[1].parse::<f32>().ok()?;
            return Some((
                (c.0 as f32 * f).round().clamp(0.0, 255.0) as u8,
                (c.1 as f32 * f).round().clamp(0.0, 255.0) as u8,
                (c.2 as f32 * f).round().clamp(0.0, 255.0) as u8,
            ));
        }
    }
    if let Some(inner) = s.strip_prefix("alpha(").and_then(|x| x.strip_suffix(')')) {
        let parts = split_top_level_args(inner);
        if let Some(first) = parts.first() {
            return resolve_css_color(first, defs, depth + 1);
        }
    }
    None
}

impl Theme {
    fn load_gtk() -> Self {
        let mut defs = HashMap::new();
        let mut visited = HashSet::new();
        // Load GTK3 first, then GTK4 so GTK4 overrides when both exist
        for path in gtk_config_paths() {
            collect_gtk_css_colors(&path, &mut defs, &mut visited, 0);
        }
        if defs.is_empty() {
            return Self::default();
        }

        let get = |names: &[&str]| -> Option<(u8, u8, u8)> {
            for &name in names {
                if let Some(val) = defs.get(name) {
                    if let Some(c) = resolve_css_color(val, &defs, 0) {
                        return Some(c);
                    }
                }
            }
            None
        };

        let def = Self::default();
        let bg_canvas_rgb =
            get(&["view_bg_color", "theme_base_color", "window_bg_color", "theme_bg_color"])
                .unwrap_or(def.bg_canvas_rgb);
        let bg_sidebar_rgb =
            get(&["sidebar_bg_color", "window_bg_color", "headerbar_bg_color", "theme_bg_color"])
                .unwrap_or(bg_canvas_rgb);
        let text_normal =
            get(&["view_fg_color", "window_fg_color", "theme_fg_color"]).unwrap_or(def.text_normal);
        let text_sel =
            get(&["window_fg_color", "view_fg_color", "theme_fg_color"]).unwrap_or(text_normal);
        let accent = get(&["accent_color", "accent_bg_color", "theme_selected_bg_color"])
            .unwrap_or((106, 162, 245));
        let mut bg_card_rgb = get(&["card_bg_color", "view_bg_color"]).unwrap_or_else(|| {
            mix_rgb(bg_sidebar_rgb, text_normal, 0.05)
        });
        if bg_card_rgb == bg_sidebar_rgb {
            bg_card_rgb = mix_rgb(bg_sidebar_rgb, text_normal, 0.05);
        }
        let bg_divider_rgb = get(&["borders", "sidebar_border_color"])
            .map(|b| mix_rgb(bg_sidebar_rgb, b, 0.65))
            .unwrap_or_else(|| mix_rgb(bg_sidebar_rgb, text_normal, 0.14));
        let bg_card_hover_rgb = mix_rgb(bg_card_rgb, accent, 0.10);
        let bg_card_sel_rgb = mix_rgb(bg_card_rgb, accent, 0.22);
        let luma = (bg_card_rgb.0 as u32 * 299
            + bg_card_rgb.1 as u32 * 587
            + bg_card_rgb.2 as u32 * 114)
            / 1000;
        let bg_thumb_empty_rgb = if luma < 128 {
            mix_rgb(bg_card_rgb, (0, 0, 0), 0.20)
        } else {
            mix_rgb(bg_card_rgb, (0, 0, 0), 0.06)
        };
        let text_muted = mix_rgb(text_normal, bg_canvas_rgb, 0.40);
        let text_err = get(&["error_color", "destructive_bg_color"]).unwrap_or(def.text_err);

        Self {
            bg_canvas_rgb,
            bg_card_rgb,
            bg_canvas: rgb_t(bg_canvas_rgb),
            bg_sidebar: rgb_t(bg_sidebar_rgb),
            bg_divider: rgb_t(bg_divider_rgb),
            bg_card: rgb_t(bg_card_rgb),
            bg_card_hover: rgb_t(bg_card_hover_rgb),
            bg_card_sel: rgb_t(bg_card_sel_rgb),
            border_sel: rgb_t(accent),
            bg_thumb_empty: rgb_t(bg_thumb_empty_rgb),
            text_normal,
            text_sel,
            text_muted,
            text_err,
        }
    }
}

#[derive(Clone)]
struct PixelBuf {
    width: u32,
    height: u32,
    /// Packed 0x00RRGGBB premultiplied against background
    pixels: Vec<u32>,
}

/// Decoded image plus a pre-built mipmap chain (each level is 2x smaller)
/// so zoomed-out blitting is both razor-sharp (no aliasing) and L2-cache friendly.
struct DecodedImage {
    levels: Vec<PixelBuf>,
}

impl DecodedImage {
    fn base(&self) -> &PixelBuf {
        &self.levels[0]
    }

    fn bytes(&self) -> usize {
        self.levels.iter().map(|l| l.pixels.len() * 4).sum()
    }

    /// Pick the coarsest mipmap level that is still >= target dimensions.
    fn pick_level(&self, target_w: i32, target_h: i32) -> &PixelBuf {
        let tw = target_w.max(1) as u32;
        let th = target_h.max(1) as u32;
        let mut best = &self.levels[0];
        for lvl in self.levels.iter().skip(1) {
            if lvl.width >= tw && lvl.height >= th {
                best = lvl;
            } else {
                break;
            }
        }
        best
    }
}

impl PixelBuf {
    fn from_dynamic(img: image::DynamicImage, bg: (u8, u8, u8)) -> Self {
        // Fast path for RGB8 (JPEGs, opaque PNGs): avoids allocating an intermediate RGBA8 buffer
        match img {
            image::DynamicImage::ImageRgb8(rgb_img) => {
                let (w, h) = rgb_img.dimensions();
                let raw = rgb_img.as_raw();
                let total = (w as usize) * (h as usize);
                let mut pixels = vec![0u32; total];
                if total >= 500_000 {
                    let threads = thread::available_parallelism()
                        .map(|n| n.get().clamp(2, 8))
                        .unwrap_or(4);
                    let chunk_px = (total + threads - 1) / threads;
                    thread::scope(|s| {
                        for (dst, src) in pixels
                            .chunks_mut(chunk_px)
                            .zip(raw.chunks(chunk_px * 3))
                        {
                            s.spawn(move || {
                                for (o, px) in dst.iter_mut().zip(src.chunks_exact(3)) {
                                    *o = rgb(px[0], px[1], px[2]);
                                }
                            });
                        }
                    });
                } else {
                    for (o, px) in pixels.iter_mut().zip(raw.chunks_exact(3)) {
                        *o = rgb(px[0], px[1], px[2]);
                    }
                }
                Self {
                    width: w,
                    height: h,
                    pixels,
                }
            }
            image::DynamicImage::ImageRgba8(rgba_img) => Self::from_rgba8_raw(
                rgba_img.width(),
                rgba_img.height(),
                rgba_img.as_raw(),
                bg,
            ),
            other => {
                let rgba = other.to_rgba8();
                Self::from_rgba8_raw(rgba.width(), rgba.height(), rgba.as_raw(), bg)
            }
        }
    }

    fn from_rgba8_raw(w: u32, h: u32, raw: &[u8], bg: (u8, u8, u8)) -> Self {
        let total = (w as usize) * (h as usize);
        let mut pixels = vec![0u32; total];
        let bg_px = rgb(bg.0, bg.1, bg.2);
        let bgr = bg.0 as u32;
        let bgg = bg.1 as u32;
        let bgb = bg.2 as u32;
        let convert = |dst: &mut [u32], src: &[u8]| {
            for (o, px) in dst.iter_mut().zip(src.chunks_exact(4)) {
                let a = px[3] as u32;
                if a == 255 {
                    *o = rgb(px[0], px[1], px[2]);
                } else if a == 0 {
                    *o = bg_px;
                } else {
                    let inv = 255 - a;
                    let r = ((px[0] as u32 * a + bgr * inv + 127) / 255) as u8;
                    let g = ((px[1] as u32 * a + bgg * inv + 127) / 255) as u8;
                    let b = ((px[2] as u32 * a + bgb * inv + 127) / 255) as u8;
                    *o = rgb(r, g, b);
                }
            }
        };
        if total >= 500_000 {
            let threads = thread::available_parallelism()
                .map(|n| n.get().clamp(2, 8))
                .unwrap_or(4);
            let chunk_px = (total + threads - 1) / threads;
            thread::scope(|s| {
                for (dst, src) in pixels
                    .chunks_mut(chunk_px)
                    .zip(raw.chunks(chunk_px * 4))
                {
                    s.spawn(move || convert(dst, src));
                }
            });
        } else {
            convert(&mut pixels, raw);
        }
        Self {
            width: w,
            height: h,
            pixels,
        }
    }

    /// Direct single-pass downscale from raw RGB8/RGBA8 bytes into a <= THUMB_MAX_DIM thumbnail.
    /// Avoids allocating a full-resolution 33MB Vec<u32> buffer for 4K/8K thumbnails.
    fn thumb_from_dynamic(img: image::DynamicImage, bg: (u8, u8, u8)) -> Self {
        let (sw, sh) = (img.width(), img.height());
        if sw <= THUMB_MAX_DIM && sh <= THUMB_MAX_DIM {
            return Self::from_dynamic(img, bg);
        }
        let scale = (THUMB_MAX_DIM as f32 / sw as f32).min(THUMB_MAX_DIM as f32 / sh as f32);
        let tw = ((sw as f32 * scale).round() as u32).max(1);
        let th = ((sh as f32 * scale).round() as u32).max(1);
        let mut pixels = vec![rgb_t(bg); (tw * th) as usize];

        let step_x = sw as f32 / tw as f32;
        let step_y = sh as f32 / th as f32;
        let max_x = (sw - 1) as usize;
        let max_y = (sh - 1) as usize;
        let sw_u = sw as usize;

        match img {
            image::DynamicImage::ImageRgb8(rgb_img) => {
                let raw = rgb_img.as_raw();
                for y in 0..th as usize {
                    let sy0 = (((y as f32 + 0.25) * step_y) as usize).min(max_y);
                    let sy1 = (((y as f32 + 0.75) * step_y) as usize).min(max_y);
                    let row0 = sy0 * sw_u * 3;
                    let row1 = sy1 * sw_u * 3;
                    let dst_row = &mut pixels[y * tw as usize..(y + 1) * tw as usize];
                    for x in 0..tw as usize {
                        let sx0 = (((x as f32 + 0.25) * step_x) as usize).min(max_x) * 3;
                        let sx1 = (((x as f32 + 0.75) * step_x) as usize).min(max_x) * 3;
                        let i00 = row0 + sx0;
                        let i10 = row0 + sx1;
                        let i01 = row1 + sx0;
                        let i11 = row1 + sx1;
                        let r = ((raw[i00] as u32 + raw[i10] as u32 + raw[i01] as u32 + raw[i11] as u32 + 2) >> 2) as u8;
                        let g = ((raw[i00 + 1] as u32 + raw[i10 + 1] as u32 + raw[i01 + 1] as u32 + raw[i11 + 1] as u32 + 2) >> 2) as u8;
                        let b = ((raw[i00 + 2] as u32 + raw[i10 + 2] as u32 + raw[i01 + 2] as u32 + raw[i11 + 2] as u32 + 2) >> 2) as u8;
                        dst_row[x] = rgb(r, g, b);
                    }
                }
                Self { width: tw, height: th, pixels }
            }
            other => {
                let rgba = other.to_rgba8();
                let raw = rgba.as_raw();
                let (bgr, bgg, bgb) = (bg.0 as u32, bg.1 as u32, bg.2 as u32);
                let sample = |idx: usize| -> (u32, u32, u32) {
                    let a = raw[idx + 3] as u32;
                    if a == 255 {
                        (raw[idx] as u32, raw[idx + 1] as u32, raw[idx + 2] as u32)
                    } else if a == 0 {
                        (bgr, bgg, bgb)
                    } else {
                        let inv = 255 - a;
                        (
                            (raw[idx] as u32 * a + bgr * inv + 127) / 255,
                            (raw[idx + 1] as u32 * a + bgg * inv + 127) / 255,
                            (raw[idx + 2] as u32 * a + bgb * inv + 127) / 255,
                        )
                    }
                };
                for y in 0..th as usize {
                    let sy0 = (((y as f32 + 0.25) * step_y) as usize).min(max_y);
                    let sy1 = (((y as f32 + 0.75) * step_y) as usize).min(max_y);
                    let row0 = sy0 * sw_u * 4;
                    let row1 = sy1 * sw_u * 4;
                    let dst_row = &mut pixels[y * tw as usize..(y + 1) * tw as usize];
                    for x in 0..tw as usize {
                        let sx0 = (((x as f32 + 0.25) * step_x) as usize).min(max_x) * 4;
                        let sx1 = (((x as f32 + 0.75) * step_x) as usize).min(max_x) * 4;
                        let c00 = sample(row0 + sx0);
                        let c10 = sample(row0 + sx1);
                        let c01 = sample(row1 + sx0);
                        let c11 = sample(row1 + sx1);
                        let r = ((c00.0 + c10.0 + c01.0 + c11.0 + 2) >> 2) as u8;
                        let g = ((c00.1 + c10.1 + c01.1 + c11.1 + 2) >> 2) as u8;
                        let b = ((c00.2 + c10.2 + c01.2 + c11.2 + 2) >> 2) as u8;
                        dst_row[x] = rgb(r, g, b);
                    }
                }
                Self { width: tw, height: th, pixels }
            }
        }
    }

    /// Derive a thumbnail from an already-decoded PixelBuf (e.g. coarsest mipmap level) in ~0.05ms.
    fn make_thumb(&self, bg: u32) -> Self {
        if self.width <= THUMB_MAX_DIM && self.height <= THUMB_MAX_DIM {
            return self.clone();
        }
        let scale = (THUMB_MAX_DIM as f32 / self.width as f32)
            .min(THUMB_MAX_DIM as f32 / self.height as f32);
        let tw = ((self.width as f32 * scale).round() as u32).max(1);
        let th = ((self.height as f32 * scale).round() as u32).max(1);
        let mut out = vec![bg; (tw * th) as usize];
        let dst = Rect {
            x: 0,
            y: 0,
            w: tw as i32,
            h: th as i32,
        };
        blit_scaled_fast(&mut out, tw as i32, th as i32, self, dst, dst, true);
        Self {
            width: tw,
            height: th,
            pixels: out,
        }
    }

    /// Ultra-fast 2x2 box downscale (half width, half height).
    fn downscale_half(&self) -> Self {
        let nw = (self.width / 2).max(1);
        let nh = (self.height / 2).max(1);
        let sw = self.width as usize;
        let sh = self.height as usize;
        let nw_u = nw as usize;
        let nh_u = nh as usize;
        let mut out = vec![0u32; nw_u * nh_u];
        let src = &self.pixels;
        let process_rows = |dst_chunk: &mut [u32], y_start: usize| {
            for (dy, dst_row) in dst_chunk.chunks_exact_mut(nw_u).enumerate() {
                let y = y_start + dy;
                let y0 = y * 2;
                let y1 = (y0 + 1).min(sh - 1);
                let row0 = &src[y0 * sw..(y0 + 1) * sw];
                let row1 = &src[y1 * sw..(y1 + 1) * sw];
                for (x, o) in dst_row.iter_mut().enumerate() {
                    let x0 = x * 2;
                    let x1 = (x0 + 1).min(sw - 1);
                    let p00 = row0[x0];
                    let p10 = row0[x1];
                    let p01 = row1[x0];
                    let p11 = row1[x1];
                    let rb = ((p00 & 0x00FF_00FF)
                        + (p10 & 0x00FF_00FF)
                        + (p01 & 0x00FF_00FF)
                        + (p11 & 0x00FF_00FF)
                        + 0x0002_0002)
                        >> 2;
                    let g = (((p00 & 0x0000_FF00)
                        + (p10 & 0x0000_FF00)
                        + (p01 & 0x0000_FF00)
                        + (p11 & 0x0000_FF00)
                        + 0x0000_0200)
                        >> 2)
                        & 0x0000_FF00;
                    *o = (rb & 0x00FF_00FF) | g;
                }
            }
        };
        if nw_u * nh_u >= 250_000 {
            let threads = thread::available_parallelism()
                .map(|n| n.get().clamp(2, 8))
                .unwrap_or(4);
            let rows_per_chunk = (nh_u + threads - 1) / threads;
            thread::scope(|s| {
                for (ci, chunk) in out.chunks_mut(rows_per_chunk * nw_u).enumerate() {
                    let y_start = ci * rows_per_chunk;
                    s.spawn(move || process_rows(chunk, y_start));
                }
            });
        } else {
            process_rows(&mut out, 0);
        }
        Self {
            width: nw,
            height: nh,
            pixels: out,
        }
    }
}

fn build_decoded_image(base: PixelBuf) -> DecodedImage {
    let mut levels = Vec::with_capacity(4);
    levels.push(base);
    // Generate 2x mipmaps while image is large (> 1024px) for fast, crisp zoomed-out rendering
    while {
        let last = levels.last().unwrap();
        (last.width > 1024 || last.height > 1024) && levels.len() < 4
    } {
        let next = levels.last().unwrap().downscale_half();
        levels.push(next);
    }
    DecodedImage { levels }
}

struct FullReq {
    session: u64,
    index: usize,
    path: PathBuf,
    high_priority: bool,
    bg: (u8, u8, u8),
}

struct FullResp {
    session: u64,
    index: usize,
    /// None: preload skipped because the image is too large
    result: Option<Result<Arc<DecodedImage>, String>>,
}

struct ThumbReq {
    session: u64,
    index: usize,
    path: PathBuf,
    bg: (u8, u8, u8),
}

struct ThumbResp {
    session: u64,
    index: usize,
    image: Option<PixelBuf>,
}

#[derive(Debug, Clone, Copy)]
enum UserEvent {
    WorkerReady,
}

/// LIFO / priority work queue so visible thumbnails and the currently selected image
/// always jump to the front ahead of stale scrolled-past items.
struct WorkQueue<T> {
    items: Mutex<VecDeque<T>>,
    cv: Condvar,
}

impl<T> WorkQueue<T> {
    fn new() -> Self {
        Self {
            items: Mutex::new(VecDeque::new()),
            cv: Condvar::new(),
        }
    }

    fn push_front(&self, item: T) {
        let mut q = self.items.lock().unwrap();
        q.push_front(item);
        self.cv.notify_one();
    }

    fn push_front_capped(&self, item: T, cap: usize) -> Option<T> {
        let mut q = self.items.lock().unwrap();
        q.push_front(item);
        let evicted = if q.len() > cap { q.pop_back() } else { None };
        self.cv.notify_one();
        evicted
    }

    fn push_back(&self, item: T) {
        let mut q = self.items.lock().unwrap();
        q.push_back(item);
        self.cv.notify_one();
    }

    fn clear(&self) {
        let mut q = self.items.lock().unwrap();
        q.clear();
    }

    /// Remove and return every queued item matching `pred`.
    fn take_if(&self, pred: impl Fn(&T) -> bool) -> Vec<T> {
        let mut q = self.items.lock().unwrap();
        let (taken, kept) = q.drain(..).partition::<Vec<T>, _>(pred);
        q.extend(kept);
        taken
    }

    fn pop_blocking(&self) -> Option<T> {
        let mut q = self.items.lock().unwrap();
        loop {
            if let Some(item) = q.pop_front() {
                return Some(item);
            }
            q = self.cv.wait(q).unwrap();
        }
    }
}

struct SavedState {
    width: u32,
    height: u32,
    sidebar_w: u32,
}

impl Default for SavedState {
    fn default() -> Self {
        Self {
            width: DEFAULT_WIN_W,
            height: DEFAULT_WIN_H,
            sidebar_w: DEFAULT_SIDEBAR_W,
        }
    }
}

fn state_file_path() -> Option<PathBuf> {
    if let Ok(xdg) = std::env::var("XDG_CONFIG_HOME") {
        if !xdg.is_empty() {
            return Some(PathBuf::from(xdg).join("simv").join("state"));
        }
    }
    std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".config").join("simv").join("state"))
}

fn load_state() -> SavedState {
    let mut state = SavedState::default();
    let Some(path) = state_file_path() else {
        return state;
    };
    let Ok(content) = std::fs::read_to_string(path) else {
        return state;
    };
    for line in content.lines() {
        if let Some((k, v)) = line.split_once('=') {
            if let Ok(val) = v.trim().parse::<u32>() {
                match k.trim() {
                    "width" => state.width = val.clamp(400, 7680),
                    "height" => state.height = val.clamp(300, 4320),
                    "sidebar_w" => state.sidebar_w = val.clamp(MIN_SIDEBAR_W, MAX_SIDEBAR_W),
                    _ => {}
                }
            }
        }
    }
    state
}

fn save_state(state: &SavedState) {
    let Some(path) = state_file_path() else {
        return;
    };
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let body = format!(
        "width={}\nheight={}\nsidebar_w={}\n",
        state.width, state.height, state.sidebar_w
    );
    let _ = std::fs::write(path, body);
}

struct GlyphBitmap {
    width: i32,
    height: i32,
    left: i32,
    top: i32,
    advance: f32,
    alpha: Vec<u8>,
}

struct FontCache {
    _mmap: Option<Mmap>,
    font_ptr: Option<(*const u8, usize)>,
    glyphs: HashMap<(char, u16), GlyphBitmap>,
}

impl FontCache {
    fn new() -> Self {
        let candidates = [
            "/usr/share/fonts/TTF/LXGWWenKaiMonoGBScreen.ttf",
            "/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc",
            "/usr/share/fonts/noto/NotoSans-Regular.ttf",
            "/usr/share/fonts/TTF/DejaVuSans.ttf",
        ];
        for path in candidates {
            if let Ok(file) = File::open(path) {
                if let Ok(mmap) = unsafe { Mmap::map(&file) } {
                    let slice: &[u8] = &mmap;
                    if FontRef::try_from_slice(slice).is_ok() {
                        let ptr = (slice.as_ptr(), slice.len());
                        return Self {
                            _mmap: Some(mmap),
                            font_ptr: Some(ptr),
                            glyphs: HashMap::new(),
                        };
                    }
                }
            }
        }
        Self {
            _mmap: None,
            font_ptr: None,
            glyphs: HashMap::new(),
        }
    }

    fn draw_text_centered(
        &mut self,
        buf: &mut [u32],
        buf_w: i32,
        buf_h: i32,
        rect: Rect,
        text: &str,
        px_size: f32,
        color: (u8, u8, u8),
    ) {
        let Some((ptr, len)) = self.font_ptr else {
            return;
        };
        let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
        let Ok(font) = FontRef::try_from_slice(slice) else {
            return;
        };
        let scale = PxScale::from(px_size);
        let scaled = font.as_scaled(scale);
        let ascent = scaled.ascent();
        let descent = scaled.descent();
        let size_key = (px_size * 10.0) as u16;

        let max_w = (rect.w - 6).max(8) as f32;
        let mut chars: Vec<char> = text.chars().collect();
        let mut total_w: f32 = chars
            .iter()
            .map(|&c| scaled.h_advance(font.glyph_id(c)))
            .sum();

        if total_w > max_w {
            let ell_w = scaled.h_advance(font.glyph_id('…'));
            let mut acc = 0.0;
            let mut keep = 0;
            for &c in &chars {
                let adv = scaled.h_advance(font.glyph_id(c));
                if acc + adv + ell_w > max_w {
                    break;
                }
                acc += adv;
                keep += 1;
            }
            chars.truncate(keep);
            chars.push('…');
            total_w = acc + ell_w;
        }

        for &c in &chars {
            if !self.glyphs.contains_key(&(c, size_key)) {
                if self.glyphs.len() >= MAX_GLYPH_CACHE {
                    self.glyphs.clear();
                }
                let glyph_id = font.glyph_id(c);
                let advance = scaled.h_advance(glyph_id);
                let glyph = glyph_id.with_scale(scale);
                let bm = if let Some(outline) = font.outline_glyph(glyph) {
                    let bb = outline.px_bounds();
                    let w = (bb.width().ceil() as i32).max(0);
                    let h = (bb.height().ceil() as i32).max(0);
                    let mut alpha = vec![0u8; (w * h) as usize];
                    outline.draw(|gx, gy, cov| {
                        let idx = (gy as i32 * w + gx as i32) as usize;
                        if idx < alpha.len() {
                            alpha[idx] = (cov.clamp(0.0, 1.0) * 255.0) as u8;
                        }
                    });
                    GlyphBitmap {
                        width: w,
                        height: h,
                        left: bb.min.x.floor() as i32,
                        top: bb.min.y.floor() as i32,
                        advance,
                        alpha,
                    }
                } else {
                    GlyphBitmap {
                        width: 0,
                        height: 0,
                        left: 0,
                        top: 0,
                        advance,
                        alpha: Vec::new(),
                    }
                };
                self.glyphs.insert((c, size_key), bm);
            }
        }

        let start_x = rect.x as f32 + ((rect.w as f32 - total_w) * 0.5).max(3.0);
        let baseline_y = rect.y as f32 + (rect.h as f32 + ascent + descent) * 0.5;
        let mut cursor_x = start_x;

        let clip_x0 = rect.x.max(0);
        let clip_y0 = rect.y.max(0);
        let clip_x1 = (rect.x + rect.w).min(buf_w);
        let clip_y1 = (rect.y + rect.h).min(buf_h);

        for &c in &chars {
            let Some(bm) = self.glyphs.get(&(c, size_key)) else {
                continue;
            };
            let gx0 = cursor_x.round() as i32 + bm.left;
            let gy0 = baseline_y.round() as i32 + bm.top;

            for py in 0..bm.height {
                let sy = gy0 + py;
                if sy < clip_y0 || sy >= clip_y1 {
                    continue;
                }
                let row_off = (sy * buf_w) as usize;
                let g_off = (py * bm.width) as usize;
                for px in 0..bm.width {
                    let sx = gx0 + px;
                    if sx < clip_x0 || sx >= clip_x1 {
                        continue;
                    }
                    let a = bm.alpha[g_off + px as usize] as u32;
                    if a == 0 {
                        continue;
                    }
                    let dst_idx = row_off + sx as usize;
                    if a == 255 {
                        buf[dst_idx] = rgb(color.0, color.1, color.2);
                    } else {
                        let dst = buf[dst_idx];
                        let dr = (dst >> 16) & 0xFF;
                        let dg = (dst >> 8) & 0xFF;
                        let db = dst & 0xFF;
                        let inv = 255 - a;
                        let r = ((color.0 as u32 * a + dr * inv) / 255) as u8;
                        let g = ((color.1 as u32 * a + dg * inv) / 255) as u8;
                        let b = ((color.2 as u32 * a + db * inv) / 255) as u8;
                        buf[dst_idx] = rgb(r, g, b);
                    }
                }
            }
            cursor_x += bm.advance;
        }
    }
}

#[derive(Clone, Copy)]
struct Rect {
    x: i32,
    y: i32,
    w: i32,
    h: i32,
}

struct SimvApp {
    window: Option<Arc<Window>>,
    surface: Option<Surface<Arc<Window>, Arc<Window>>>,
    surface_size: (u32, u32),
    win_w: u32,
    win_h: u32,
    scale_factor: f64,
    saved_state: SavedState,
    sidebar_w: u32,
    theme: Theme,
    theme_mtime: Option<SystemTime>,

    dir: PathBuf,
    files: Vec<PathBuf>,
    selected: Option<usize>,
    session: u64,
    stdin_temp: Option<PathBuf>,

    // Full-image LRU cache (instant 0ms switch for adjacent preloaded images)
    full_cache: HashMap<usize, Result<Arc<DecodedImage>, String>>,
    full_order: VecDeque<usize>,
    full_pending: HashSet<usize>,
    current_img: Option<Arc<DecodedImage>>,
    load_error: Option<String>,
    loading: bool,

    // View transform (in physical pixels relative to canvas center)
    zoom: f32,
    pan_x: f32,
    pan_y: f32,

    // Sidebar scroll & interaction
    scroll_y: f32,
    cursor_x: f32,
    cursor_y: f32,
    dragging_canvas: bool,
    dragging_divider: bool,
    last_drag_x: f32,
    last_drag_y: f32,
    last_click_time: Option<Instant>,
    last_click_pos: (f32, f32),

    // Bounded thumbnail LRU cache
    thumbs: HashMap<usize, Option<PixelBuf>>,
    thumb_order: VecDeque<usize>,
    thumb_pending: HashSet<usize>,
    sidebar_buf: Vec<u32>,
    sidebar_key: (i32, i32, i32, Option<usize>, Option<usize>, u64),
    sidebar_gen: u64,

    fonts: FontCache,

    full_queue: Arc<WorkQueue<FullReq>>,
    full_rx: Receiver<FullResp>,
    thumb_queue: Arc<WorkQueue<ThumbReq>>,
    thumb_rx: Receiver<ThumbResp>,
}

impl SimvApp {
    fn new(input: StartupInput, proxy: EventLoopProxy<UserEvent>) -> Self {
        let saved_state = load_state();
        let theme = Theme::load_gtk();
        let theme_mtime = gtk_css_mtime();
        let (dir, files, selected, stdin_temp) = match input {
            StartupInput::Target(target) => {
                let (dir, initial_file) = resolve_target(target);
                let files = scan_images(&dir);
                let selected = initial_file
                    .as_ref()
                    .and_then(|f| files.iter().position(|p| p == f))
                    .or_else(|| if files.is_empty() { None } else { Some(0) });
                (dir, files, selected, None)
            }
            StartupInput::FileList { dir, files, temp_file } => {
                let selected = if files.is_empty() { None } else { Some(0) };
                (dir, files, selected, temp_file)
            }
        };

        // 2-thread full-image decoder pool (selected image jumps to front; adjacent images preload)
        let full_queue = Arc::new(WorkQueue::<FullReq>::new());
        let (full_resp_tx, full_rx) = mpsc::channel::<FullResp>();
        for _ in 0..2 {
            let q = full_queue.clone();
            let tx: Sender<FullResp> = full_resp_tx.clone();
            let p = proxy.clone();
            thread::spawn(move || {
                while let Some(req) = q.pop_blocking() {
                    let result = if !req.high_priority && too_big_to_preload(&req.path) {
                        None
                    } else {
                        Some(decode_full(&req.path, req.bg).map(Arc::new))
                    };
                    let _ = tx.send(FullResp {
                        session: req.session,
                        index: req.index,
                        result,
                    });
                    let _ = p.send_event(UserEvent::WorkerReady);
                }
            });
        }

        // Multi-threaded thumbnail pool (LIFO so currently visible rows finish first)
        let thumb_workers = thread::available_parallelism()
            .map(|n| (n.get() / 2).clamp(2, 6))
            .unwrap_or(4);
        let thumb_queue = Arc::new(WorkQueue::<ThumbReq>::new());
        let (thumb_resp_tx, thumb_rx) = mpsc::channel::<ThumbResp>();
        for _ in 0..thumb_workers {
            let q = thumb_queue.clone();
            let tx: Sender<ThumbResp> = thumb_resp_tx.clone();
            let p = proxy.clone();
            thread::spawn(move || {
                while let Some(req) = q.pop_blocking() {
                    let image = decode_thumb(&req.path, req.bg);
                    let _ = tx.send(ThumbResp {
                        session: req.session,
                        index: req.index,
                        image,
                    });
                    let _ = p.send_event(UserEvent::WorkerReady);
                }
            });
        }
        prune_disk_thumbs_async();

        let mut app = Self {
            window: None,
            surface: None,
            surface_size: (0, 0),
            win_w: saved_state.width,
            win_h: saved_state.height,
            scale_factor: 1.0,
            sidebar_w: saved_state.sidebar_w,
            saved_state,
            theme,
            theme_mtime,
            dir,
            files,
            selected,
            session: 1,
            stdin_temp,
            full_cache: HashMap::new(),
            full_order: VecDeque::new(),
            full_pending: HashSet::new(),
            current_img: None,
            load_error: None,
            loading: false,
            zoom: 1.0,
            pan_x: 0.0,
            pan_y: 0.0,
            scroll_y: 0.0,
            cursor_x: 0.0,
            cursor_y: 0.0,
            dragging_canvas: false,
            dragging_divider: false,
            last_drag_x: 0.0,
            last_drag_y: 0.0,
            last_click_time: None,
            last_click_pos: (0.0, 0.0),
            thumbs: HashMap::new(),
            thumb_order: VecDeque::new(),
            thumb_pending: HashSet::new(),
            sidebar_buf: Vec::new(),
            sidebar_key: (0, 0, 0, None, None, u64::MAX),
            sidebar_gen: 0,
            fonts: FontCache::new(),
            full_queue,
            full_rx,
            thumb_queue,
            thumb_rx,
        };

        if let Some(idx) = app.selected {
            app.activate_image(idx);
            app.ensure_selected_visible();
        }
        app
    }

    fn sidebar_px(&self) -> i32 {
        ((self.sidebar_w as f64) * self.scale_factor).round() as i32
    }

    fn item_stride_px(&self) -> i32 {
        (((ITEM_H + ITEM_GAP) as f64) * self.scale_factor).round() as i32
    }

    fn max_scroll(&self) -> f32 {
        let pad = ((ITEM_PADDING * 2) as f64 * self.scale_factor) as f32;
        let content_h = (self.files.len() as f32) * (self.item_stride_px() as f32) + pad;
        (content_h - self.win_h as f32).max(0.0)
    }

    fn ensure_selected_visible(&mut self) {
        let Some(idx) = self.selected else {
            return;
        };
        let stride = self.item_stride_px() as f32;
        let pad = (ITEM_PADDING as f64 * self.scale_factor) as f32;
        let item_top = pad + idx as f32 * stride;
        let item_bottom = item_top + stride;
        if item_top < self.scroll_y {
            self.scroll_y = (item_top - pad).max(0.0);
        } else if item_bottom > self.scroll_y + self.win_h as f32 {
            self.scroll_y = (item_bottom - self.win_h as f32 + pad).min(self.max_scroll());
        }
    }

    fn open_target(&mut self, target: PathBuf) {
        let (dir, initial_file) = resolve_target(Some(target));
        self.dir = dir;
        self.files = scan_images(&self.dir);
        self.session = self.session.wrapping_add(1);
        self.full_queue.clear();
        self.thumb_queue.clear();
        self.full_cache.clear();
        self.full_order.clear();
        self.full_pending.clear();
        self.thumbs.clear();
        self.thumb_order.clear();
        self.thumb_pending.clear();
        self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
        self.current_img = None;
        self.load_error = None;
        self.scroll_y = 0.0;
        self.selected = initial_file
            .as_ref()
            .and_then(|f| self.files.iter().position(|p| p == f))
            .or_else(|| if self.files.is_empty() { None } else { Some(0) });
        if let Some(idx) = self.selected {
            self.activate_image(idx);
            self.ensure_selected_visible();
        }
        self.update_title();
        self.request_redraw();
    }

    fn select(&mut self, idx: usize) {
        if idx >= self.files.len() || self.selected == Some(idx) {
            return;
        }
        self.selected = Some(idx);
        self.activate_image(idx);
        self.ensure_selected_visible();
        self.update_title();
        self.request_redraw();
    }

    fn enqueue_full(&mut self, idx: usize, high_priority: bool) {
        if idx >= self.files.len()
            || self.full_cache.contains_key(&idx)
            || !self.full_pending.insert(idx)
        {
            return;
        }
        let req = FullReq {
            session: self.session,
            index: idx,
            path: self.files[idx].clone(),
            high_priority,
            bg: self.theme.bg_canvas_rgb,
        };
        if req.high_priority {
            self.full_queue.push_front(req);
        } else {
            self.full_queue.push_back(req);
        }
    }

    fn activate_image(&mut self, idx: usize) {
        self.zoom = 1.0;
        self.pan_x = 0.0;
        self.pan_y = 0.0;

        // Forget queued work for images we have moved past. The target is dropped too if it is
        // still waiting as a preload, so it gets re-queued at the front below.
        let len = self.files.len();
        let (next, prev) = ((idx + 1) % len, (idx + len - 1) % len);
        for req in self.full_queue.take_if(|r| r.index != next && r.index != prev) {
            self.full_pending.remove(&req.index);
        }

        if let Some(cached) = self.full_cache.get(&idx) {
            // Mark as most recently used
            self.full_order.retain(|&i| i != idx);
            self.full_order.push_back(idx);
            // Instant 0ms hit from preload cache!
            self.loading = false;
            match cached {
                Ok(img) => {
                    self.current_img = Some(img.clone());
                    self.load_error = None;
                }
                Err(err) => {
                    self.current_img = None;
                    self.load_error = Some(err.clone());
                }
            }
            self.preload_neighbors(idx);
        } else {
            self.loading = true;
            self.load_error = None;
            self.enqueue_full(idx, true);
        }
    }

    fn preload_neighbors(&mut self, idx: usize) {
        // Preload next and previous images in background for zero-latency switching
        let len = self.files.len();
        if len > 1 {
            self.enqueue_full((idx + 1) % len, false);
            if len > 2 {
                self.enqueue_full((idx + len - 1) % len, false);
            }
        }
    }

    /// Insert into the full-image cache, evicting the oldest entries (never the selected one)
    /// until both the count and byte limits hold. A preload that still cannot fit is dropped.
    fn cache_full(&mut self, idx: usize, result: Result<Arc<DecodedImage>, String>) {
        let size = |r: &Result<Arc<DecodedImage>, String>| r.as_ref().map_or(0, |i| i.bytes());
        self.full_cache.remove(&idx);
        self.full_order.retain(|&i| i != idx);
        let mut total = size(&result) + self.full_cache.values().map(size).sum::<usize>();
        while self.full_order.len() >= FULL_CACHE_LIMIT || total > FULL_CACHE_BYTES {
            let Some(pos) = self.full_order.iter().position(|&i| self.selected != Some(i)) else {
                break;
            };
            if let Some(old) = self.full_order.remove(pos).and_then(|i| self.full_cache.remove(&i)) {
                total -= size(&old);
            }
        }
        if total > FULL_CACHE_BYTES && self.selected != Some(idx) {
            return;
        }
        self.full_order.push_back(idx);
        self.full_cache.insert(idx, result);
    }

    fn poll_workers(&mut self) -> bool {
        let mut changed = false;
        while let Ok(resp) = self.full_rx.try_recv() {
            if resp.session != self.session {
                continue;
            }
            self.full_pending.remove(&resp.index);
            let Some(result) = resp.result else {
                // Selected while its preload was being skipped: decode it for real
                if self.selected == Some(resp.index) {
                    self.enqueue_full(resp.index, true);
                }
                continue;
            };
            if self.selected == Some(resp.index) {
                self.loading = false;
                match &result {
                    Ok(img) => {
                        self.current_img = Some(img.clone());
                        self.load_error = None;
                    }
                    Err(err) => {
                        self.current_img = None;
                        self.load_error = Some(err.clone());
                    }
                }
                self.preload_neighbors(resp.index);
                changed = true;
            }
            if let Ok(img) = &result {
                if !self.thumbs.contains_key(&resp.index) {
                    let thumb = img.levels.last().unwrap().make_thumb(self.theme.bg_card);
                    if let Some(p) = self.files.get(resp.index) {
                        save_disk_thumb(p, self.theme.bg_card_rgb, &thumb);
                    }
                    self.thumb_pending.remove(&resp.index);
                    if self.thumb_order.len() >= THUMB_CACHE_LIMIT {
                        if let Some(evict) = self.thumb_order.pop_front() {
                            self.thumbs.remove(&evict);
                        }
                    }
                    self.thumb_order.push_back(resp.index);
                    self.thumbs.insert(resp.index, Some(thumb));
                    self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
                    changed = true;
                }
            }
            self.cache_full(resp.index, result);
        }

        while let Ok(resp) = self.thumb_rx.try_recv() {
            if resp.session != self.session {
                continue;
            }
            self.thumb_pending.remove(&resp.index);
            if !self.thumbs.contains_key(&resp.index) {
                if self.thumb_order.len() >= THUMB_CACHE_LIMIT {
                    if let Some(evict) = self.thumb_order.pop_front() {
                        self.thumbs.remove(&evict);
                    }
                }
                self.thumb_order.push_back(resp.index);
            }
            self.thumbs.insert(resp.index, resp.image);
            self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
            changed = true;
        }
        changed
    }

    fn update_title(&self) {
        let Some(win) = &self.window else {
            return;
        };
        let title = match self.selected.and_then(|i| self.files.get(i).map(|p| (i, p))) {
            Some((idx, path)) => {
                let name = path
                    .file_name()
                    .map(|n| n.to_string_lossy())
                    .unwrap_or_default();
                let pct = (self.zoom * 100.0).round() as u32;
                format!("simv — {} ({}/{}) [{}%]", name, idx + 1, self.files.len(), pct)
            }
            None => format!("simv — {}", self.dir.display()),
        };
        win.set_title(&title);
    }

    fn request_redraw(&self) {
        if let Some(win) = &self.window {
            win.request_redraw();
        }
    }

    fn sidebar_item_at(&self, px: f32, py: f32) -> Option<usize> {
        let sb_w = self.sidebar_px();
        if px < 0.0 || px >= sb_w as f32 {
            return None;
        }
        let pad = (ITEM_PADDING as f64 * self.scale_factor) as f32;
        let stride = self.item_stride_px() as f32;
        let y_in_list = py + self.scroll_y - pad;
        if y_in_list < 0.0 {
            return None;
        }
        let idx = (y_in_list / stride) as usize;
        if idx < self.files.len() {
            Some(idx)
        } else {
            None
        }
    }

    fn render(&mut self) {
        let w = self.win_w;
        let h = self.win_h;
        let bw = w as i32;
        let bh = h as i32;
        let sb_w = self.sidebar_px().min(bw - 1).max(0);
        let scale = self.scale_factor as f32;
        let hovered_idx = self.sidebar_item_at(self.cursor_x, self.cursor_y);

        let (Some(win), Some(surface)) = (&self.window, &mut self.surface) else {
            return;
        };
        let (Some(nw), Some(nh)) = (NonZeroU32::new(w), NonZeroU32::new(h)) else {
            return;
        };
        if self.surface_size != (w, h) {
            if surface.resize(nw, nh).is_err() {
                return;
            }
            self.surface_size = (w, h);
        }
        let Ok(mut buffer) = surface.buffer_mut() else {
            return;
        };

        let theme = self.theme;
        fill_rect(
            &mut buffer,
            bw,
            bh,
            Rect {
                x: sb_w,
                y: 0,
                w: 1,
                h: bh,
            },
            theme.bg_divider,
        );
        let canvas = Rect {
            x: sb_w + 1,
            y: 0,
            w: (bw - sb_w - 1).max(0),
            h: bh,
        };
        fill_rect(&mut buffer, bw, bh, canvas, theme.bg_canvas);

        // Sidebar list (offscreen cached so panning/zooming never redraws thumbnails or text)
        let pad = (ITEM_PADDING as f32 * scale).round() as i32;
        let item_h = (ITEM_H as f32 * scale).round() as i32;
        let gap = (ITEM_GAP as f32 * scale).round() as i32;
        let stride = item_h + gap;
        let thumb_h = (THUMB_H as f32 * scale).round() as i32;

        if !self.files.is_empty() {
            let first = ((self.scroll_y - pad as f32) / stride as f32).floor().max(0.0) as usize;
            let visible_count = (bh / stride.max(1)) as usize + 3;
            let last = (first + visible_count).min(self.files.len());
            if !self.loading {
                for idx in first..last {
                    if !self.thumbs.contains_key(&idx) && self.thumb_pending.insert(idx) {
                        if let Some(evicted) = self.thumb_queue.push_front_capped(
                            ThumbReq {
                                session: self.session,
                                index: idx,
                                path: self.files[idx].clone(),
                                bg: theme.bg_card_rgb,
                            },
                            MAX_THUMB_QUEUE,
                        ) {
                            self.thumb_pending.remove(&evicted.index);
                        }
                    }
                }
            }
        }

        if sb_w > 0 && bh > 0 {
            let key = (
                sb_w,
                bh,
                self.scroll_y.round() as i32,
                self.selected,
                hovered_idx,
                self.sidebar_gen,
            );
            let sb_len = (sb_w as usize) * (bh as usize);
            if self.sidebar_key != key || self.sidebar_buf.len() != sb_len {
                self.sidebar_buf.resize(sb_len, theme.bg_sidebar);
                self.sidebar_buf.fill(theme.bg_sidebar);
                if !self.files.is_empty() {
                    let first =
                        ((self.scroll_y - pad as f32) / stride as f32).floor().max(0.0) as usize;
                    let visible_count = (bh / stride.max(1)) as usize + 3;
                    let last = (first + visible_count).min(self.files.len());
                    for idx in first..last {
                        let y = pad + (idx as i32) * stride - self.scroll_y.round() as i32;
                        if y + item_h < 0 || y >= bh {
                            continue;
                        }
                        let card = Rect {
                            x: pad,
                            y,
                            w: (sb_w - pad * 2).max(10),
                            h: item_h,
                        };
                        let is_sel = self.selected == Some(idx);
                        let bg = if is_sel {
                            theme.bg_card_sel
                        } else if hovered_idx == Some(idx) {
                            theme.bg_card_hover
                        } else {
                            theme.bg_card
                        };
                        fill_rect(&mut self.sidebar_buf, sb_w, bh, card, bg);
                        if is_sel {
                            stroke_rect(
                                &mut self.sidebar_buf,
                                sb_w,
                                bh,
                                card,
                                theme.border_sel,
                                (1.5 * scale).round().max(1.0) as i32,
                            );
                        }
                        let inner_pad = (5.0 * scale).round() as i32;
                        let thumb_box = Rect {
                            x: card.x + inner_pad,
                            y: card.y + inner_pad,
                            w: (card.w - inner_pad * 2).max(4),
                            h: (thumb_h - inner_pad).max(4),
                        };
                        if let Some(Some(thumb)) = self.thumbs.get(&idx) {
                            let dst = fit_rect_centered_i32(thumb_box, thumb.width, thumb.height);
                            blit_scaled_fast(
                                &mut self.sidebar_buf,
                                sb_w,
                                bh,
                                thumb,
                                dst,
                                thumb_box,
                                true,
                            );
                        } else {
                            fill_rect(
                                &mut self.sidebar_buf,
                                sb_w,
                                bh,
                                thumb_box,
                                theme.bg_thumb_empty,
                            );
                        }
                        let label_rect = Rect {
                            x: card.x + inner_pad,
                            y: card.y + thumb_h + (2.0 * scale).round() as i32,
                            w: (card.w - inner_pad * 2).max(4),
                            h: (card.h - thumb_h - (4.0 * scale).round() as i32).max(8),
                        };
                        let name = self.files[idx]
                            .file_name()
                            .map(|n| n.to_string_lossy().into_owned())
                            .unwrap_or_default();
                        self.fonts.draw_text_centered(
                            &mut self.sidebar_buf,
                            sb_w,
                            bh,
                            label_rect,
                            &name,
                            11.5 * scale,
                            if is_sel { theme.text_sel } else { theme.text_normal },
                        );
                    }
                }
                self.sidebar_key = key;
            }
            let sb_u = sb_w as usize;
            let bw_u = bw as usize;
            for y in 0..bh as usize {
                let s0 = y * sb_u;
                let d0 = y * bw_u;
                buffer[d0..d0 + sb_u].copy_from_slice(&self.sidebar_buf[s0..s0 + sb_u]);
            }
        }

        // Right preview canvas
        if let Some(decoded) = &self.current_img {
            let base_img = decoded.base();
            let margin = (10.0 * scale).round() as i32;
            let fit_bounds = Rect {
                x: canvas.x + margin,
                y: canvas.y + margin,
                w: (canvas.w - margin * 2).max(1),
                h: (canvas.h - margin * 2).max(1),
            };
            let base = fit_rect_centered_f32(fit_bounds, base_img.width as f32, base_img.height as f32);
            let draw_w = (base.2 * self.zoom).max(1.0);
            let draw_h = (base.3 * self.zoom).max(1.0);
            let cx = canvas.x as f32 + canvas.w as f32 * 0.5 + self.pan_x;
            let cy = canvas.y as f32 + canvas.h as f32 * 0.5 + self.pan_y;
            let dst = Rect {
                x: (cx - draw_w * 0.5).round() as i32,
                y: (cy - draw_h * 0.5).round() as i32,
                w: draw_w.round() as i32,
                h: draw_h.round() as i32,
            };
            let mip = decoded.pick_level(dst.w, dst.h);
            let bilinear = self.zoom < 4.0;
            blit_scaled_fast(&mut buffer, bw, bh, mip, dst, canvas, bilinear);
        } else if let Some(err) = &self.load_error {
            let msg = format!("无法加载图片: {err}");
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                canvas,
                &msg,
                14.0 * scale,
                theme.text_err,
            );
        } else if self.loading {
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                canvas,
                "加载中...",
                14.0 * scale,
                theme.text_muted,
            );
        }

        win.pre_present_notify();
        let _ = buffer.present();
    }
}

impl ApplicationHandler<UserEvent> for SimvApp {
    fn resumed(&mut self, event_loop: &ActiveEventLoop) {
        if self.window.is_some() {
            return;
        }
        let attrs = Window::default_attributes()
            .with_title("simv")
            .with_inner_size(LogicalSize::new(
                self.saved_state.width,
                self.saved_state.height,
            ))
            .with_min_inner_size(LogicalSize::new(420, 300))
            .with_maximized(false)
            .with_name("simv", "simv");

        let window = Arc::new(event_loop.create_window(attrs).expect("create window"));
        self.scale_factor = window.scale_factor();
        let size = window.inner_size();
        self.win_w = size.width;
        self.win_h = size.height;

        let context = Context::new(window.clone()).expect("create softbuffer context");
        let surface = Surface::new(&context, window.clone()).expect("create softbuffer surface");

        self.window = Some(window);
        self.surface = Some(surface);
        self.update_title();
        self.ensure_selected_visible();
        self.request_redraw();
    }

    fn user_event(&mut self, _event_loop: &ActiveEventLoop, _event: UserEvent) {
        if self.poll_workers() {
            self.update_title();
            self.request_redraw();
        }
    }

    fn window_event(
        &mut self,
        event_loop: &ActiveEventLoop,
        _window_id: WindowId,
        event: WindowEvent,
    ) {
        match event {
            WindowEvent::CloseRequested => {
                save_state(&self.saved_state);
                event_loop.exit();
            }
            WindowEvent::ScaleFactorChanged { scale_factor, .. } => {
                self.scale_factor = scale_factor;
                self.request_redraw();
            }
            WindowEvent::Resized(new_size) => {
                self.win_w = new_size.width;
                self.win_h = new_size.height;
                if let Some(win) = &self.window {
                    if !win.is_maximized() && new_size.width > 0 && new_size.height > 0 {
                        let logical: LogicalSize<u32> = new_size.to_logical(self.scale_factor);
                        self.saved_state.width = logical.width;
                        self.saved_state.height = logical.height;
                    }
                }
                self.scroll_y = self.scroll_y.clamp(0.0, self.max_scroll());
                self.request_redraw();
            }
            WindowEvent::DroppedFile(path) => {
                self.open_target(path);
            }
            WindowEvent::Focused(true) => {
                let mtime = gtk_css_mtime();
                if mtime != self.theme_mtime {
                    self.theme_mtime = mtime;
                    self.theme = Theme::load_gtk();
                    self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
                    self.request_redraw();
                }
            }
            WindowEvent::CursorMoved { position, .. } => {
                let prev_hover = self.sidebar_item_at(self.cursor_x, self.cursor_y);
                self.cursor_x = position.x as f32;
                self.cursor_y = position.y as f32;

                if self.dragging_divider {
                    let logical_w = (self.cursor_x as f64 / self.scale_factor).round() as u32;
                    self.sidebar_w = logical_w.clamp(MIN_SIDEBAR_W, MAX_SIDEBAR_W);
                    self.saved_state.sidebar_w = self.sidebar_w;
                    self.request_redraw();
                    return;
                }

                if self.dragging_canvas {
                    self.pan_x += self.cursor_x - self.last_drag_x;
                    self.pan_y += self.cursor_y - self.last_drag_y;
                    self.last_drag_x = self.cursor_x;
                    self.last_drag_y = self.cursor_y;
                    self.request_redraw();
                    return;
                }

                let sb_w = self.sidebar_px() as f32;
                if let Some(win) = &self.window {
                    if (self.cursor_x - sb_w).abs() <= 4.0 * self.scale_factor as f32 {
                        win.set_cursor(CursorIcon::EwResize);
                    } else if self.cursor_x > sb_w && self.current_img.is_some() {
                        win.set_cursor(CursorIcon::Grab);
                    } else if self.sidebar_item_at(self.cursor_x, self.cursor_y).is_some() {
                        win.set_cursor(CursorIcon::Pointer);
                    } else {
                        win.set_cursor(CursorIcon::Default);
                    }
                }

                if self.sidebar_item_at(self.cursor_x, self.cursor_y) != prev_hover {
                    self.request_redraw();
                }
            }
            WindowEvent::MouseInput {
                state,
                button: MouseButton::Left,
                ..
            } => {
                let sb_w = self.sidebar_px() as f32;
                match state {
                    ElementState::Pressed => {
                        if (self.cursor_x - sb_w).abs() <= 4.0 * self.scale_factor as f32 {
                            self.dragging_divider = true;
                        } else if self.cursor_x < sb_w {
                            if let Some(idx) = self.sidebar_item_at(self.cursor_x, self.cursor_y) {
                                self.select(idx);
                            }
                        } else {
                            let now = Instant::now();
                            let is_double = self
                                .last_click_time
                                .map(|t| {
                                    now.duration_since(t) < Duration::from_millis(320)
                                        && (self.cursor_x - self.last_click_pos.0).abs() < 8.0
                                        && (self.cursor_y - self.last_click_pos.1).abs() < 8.0
                                })
                                .unwrap_or(false);
                            if is_double {
                                self.zoom = 1.0;
                                self.pan_x = 0.0;
                                self.pan_y = 0.0;
                                self.last_click_time = None;
                                self.update_title();
                                self.request_redraw();
                            } else {
                                self.last_click_time = Some(now);
                                self.last_click_pos = (self.cursor_x, self.cursor_y);
                                self.dragging_canvas = true;
                                self.last_drag_x = self.cursor_x;
                                self.last_drag_y = self.cursor_y;
                                if let Some(win) = &self.window {
                                    win.set_cursor(CursorIcon::Grabbing);
                                }
                            }
                        }
                    }
                    ElementState::Released => {
                        if self.dragging_divider {
                            save_state(&self.saved_state);
                        }
                        self.dragging_divider = false;
                        self.dragging_canvas = false;
                        if let Some(win) = &self.window {
                            if self.cursor_x > sb_w && self.current_img.is_some() {
                                win.set_cursor(CursorIcon::Grab);
                            } else {
                                win.set_cursor(CursorIcon::Default);
                            }
                        }
                    }
                }
            }
            WindowEvent::MouseWheel { delta, .. } => {
                let scroll_y = match delta {
                    MouseScrollDelta::LineDelta(_, y) => y * 48.0,
                    MouseScrollDelta::PixelDelta(pos) => pos.y as f32,
                };
                if scroll_y.abs() < 0.001 {
                    return;
                }

                let sb_w = self.sidebar_px() as f32;
                if self.cursor_x < sb_w {
                    self.scroll_y = (self.scroll_y - scroll_y).clamp(0.0, self.max_scroll());
                    self.request_redraw();
                } else if self.current_img.is_some() {
                    let factor = 1.0025_f32.powf(scroll_y).clamp(0.5, 2.0);
                    let new_zoom = (self.zoom * factor).clamp(MIN_ZOOM, MAX_ZOOM);
                    let actual_factor = new_zoom / self.zoom;

                    let canvas_x = sb_w + 1.0;
                    let canvas_w = (self.win_w as f32 - canvas_x).max(1.0);
                    let cx = canvas_x + canvas_w * 0.5;
                    let cy = self.win_h as f32 * 0.5;
                    let rel_x = self.cursor_x - cx;
                    let rel_y = self.cursor_y - cy;

                    self.pan_x = rel_x - (rel_x - self.pan_x) * actual_factor;
                    self.pan_y = rel_y - (rel_y - self.pan_y) * actual_factor;
                    self.zoom = new_zoom;
                    self.update_title();
                    self.request_redraw();
                }
            }
            WindowEvent::KeyboardInput { event, .. } if event.state == ElementState::Pressed => {
                match event.logical_key {
                    Key::Named(NamedKey::Escape) => {
                        save_state(&self.saved_state);
                        event_loop.exit();
                    }
                    Key::Character(ref s) if s.eq_ignore_ascii_case("q") => {
                        save_state(&self.saved_state);
                        event_loop.exit();
                    }
                    Key::Character(ref s) if s == "0" || s.eq_ignore_ascii_case("r") => {
                        self.zoom = 1.0;
                        self.pan_x = 0.0;
                        self.pan_y = 0.0;
                        self.update_title();
                        self.request_redraw();
                    }
                    Key::Named(NamedKey::ArrowDown | NamedKey::ArrowRight) => {
                        if !self.files.is_empty() {
                            let idx = self.selected.map(|i| (i + 1) % self.files.len()).unwrap_or(0);
                            self.select(idx);
                        }
                    }
                    Key::Character(ref s) if s.eq_ignore_ascii_case("j") => {
                        if !self.files.is_empty() {
                            let idx = self.selected.map(|i| (i + 1) % self.files.len()).unwrap_or(0);
                            self.select(idx);
                        }
                    }
                    Key::Named(NamedKey::ArrowUp | NamedKey::ArrowLeft) => {
                        if !self.files.is_empty() {
                            let len = self.files.len();
                            let idx = self
                                .selected
                                .map(|i| (i + len - 1) % len)
                                .unwrap_or(len - 1);
                            self.select(idx);
                        }
                    }
                    Key::Character(ref s) if s.eq_ignore_ascii_case("k") => {
                        if !self.files.is_empty() {
                            let len = self.files.len();
                            let idx = self
                                .selected
                                .map(|i| (i + len - 1) % len)
                                .unwrap_or(len - 1);
                            self.select(idx);
                        }
                    }
                    _ => {}
                }
            }
            WindowEvent::RedrawRequested => {
                self.poll_workers();
                self.render();
            }
            _ => {}
        }
    }
}

fn fill_rect(buf: &mut [u32], bw: i32, bh: i32, r: Rect, color: u32) {
    let x0 = r.x.max(0);
    let y0 = r.y.max(0);
    let x1 = (r.x + r.w).min(bw);
    let y1 = (r.y + r.h).min(bh);
    if x0 >= x1 || y0 >= y1 {
        return;
    }
    for y in y0..y1 {
        let start = (y * bw + x0) as usize;
        let end = (y * bw + x1) as usize;
        buf[start..end].fill(color);
    }
}

fn stroke_rect(buf: &mut [u32], bw: i32, bh: i32, r: Rect, color: u32, t: i32) {
    fill_rect(buf, bw, bh, Rect { x: r.x, y: r.y, w: r.w, h: t }, color);
    fill_rect(
        buf,
        bw,
        bh,
        Rect {
            x: r.x,
            y: r.y + r.h - t,
            w: r.w,
            h: t,
        },
        color,
    );
    fill_rect(buf, bw, bh, Rect { x: r.x, y: r.y, w: t, h: r.h }, color);
    fill_rect(
        buf,
        bw,
        bh,
        Rect {
            x: r.x + r.w - t,
            y: r.y,
            w: t,
            h: r.h,
        },
        color,
    );
}

fn fit_rect_centered_f32(bounds: Rect, cw: f32, ch: f32) -> (f32, f32, f32, f32) {
    if cw <= 0.0 || ch <= 0.0 || bounds.w <= 0 || bounds.h <= 0 {
        return (
            bounds.x as f32,
            bounds.y as f32,
            bounds.w as f32,
            bounds.h as f32,
        );
    }
    let scale = (bounds.w as f32 / cw).min(bounds.h as f32 / ch);
    let w = cw * scale;
    let h = ch * scale;
    let x = bounds.x as f32 + (bounds.w as f32 - w) * 0.5;
    let y = bounds.y as f32 + (bounds.h as f32 - h) * 0.5;
    (x, y, w, h)
}

fn fit_rect_centered_i32(bounds: Rect, cw: u32, ch: u32) -> Rect {
    let (x, y, w, h) = fit_rect_centered_f32(bounds, cw as f32, ch as f32);
    Rect {
        x: x.round() as i32,
        y: y.round() as i32,
        w: w.round().max(1.0) as i32,
        h: h.round().max(1.0) as i32,
    }
}

const RB_MASK: u32 = 0x00FF_00FF;
const G_MASK: u32 = 0x0000_FF00;

/// Blend two packed 0x00RRGGBB pixels; `w` is the weight of `b` in 0..=256.
#[inline(always)]
fn lerp_px(a: u32, b: u32, w: u32) -> u32 {
    let iw = 256 - w;
    let rb = (((a & RB_MASK) * iw + (b & RB_MASK) * w) >> 8) & RB_MASK;
    let g = (((a & G_MASK) * iw + (b & G_MASK) * w) >> 8) & G_MASK;
    rb | g
}

/// Horizontally resample one source row. `ix[n]` is the left tap, `wx[n]` the right tap's weight.
fn hscale_row(src: &[u32], ix: &[u32], wx: &[u32], out: &mut [u32]) {
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("avx2") && src.len() <= i32::MAX as usize {
        // SAFETY: AVX2 was just detected; the callee clamps every index to `src`.
        unsafe { hscale_row_avx2(src, ix, wx, out) };
        return;
    }
    hscale_row_scalar(src, ix, wx, out);
}

fn hscale_row_scalar(src: &[u32], ix: &[u32], wx: &[u32], out: &mut [u32]) {
    let last = src.len() - 1;
    for ((o, &i), &w) in out.iter_mut().zip(ix).zip(wx) {
        let i = (i as usize).min(last);
        *o = lerp_px(src[i], src[(i + 1).min(last)], w);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn hscale_row_avx2(src: &[u32], ix: &[u32], wx: &[u32], out: &mut [u32]) {
    use std::arch::x86_64::*;
    assert!(!src.is_empty() && ix.len() == out.len() && wx.len() == out.len());
    let n = out.len() / 8 * 8;
    // SAFETY: loads/stores stay below `n`, and gather indices are clamped to `src.len() - 1`.
    unsafe {
        let rb_mask = _mm256_set1_epi32(RB_MASK as i32);
        let g_mask = _mm256_set1_epi32(G_MASK as i32);
        let full = _mm256_set1_epi32(256);
        let one = _mm256_set1_epi32(1);
        let last = _mm256_set1_epi32((src.len() - 1) as i32);
        let base = src.as_ptr() as *const i32;
        for d in (0..n).step_by(8) {
            let i0 = _mm256_min_epu32(_mm256_loadu_si256(ix.as_ptr().add(d) as *const __m256i), last);
            let i1 = _mm256_min_epu32(_mm256_add_epi32(i0, one), last);
            let w = _mm256_loadu_si256(wx.as_ptr().add(d) as *const __m256i);
            let iw = _mm256_sub_epi32(full, w);
            let a = _mm256_i32gather_epi32::<4>(base, i0);
            let b = _mm256_i32gather_epi32::<4>(base, i1);
            let blend = |mask: __m256i| {
                let x = _mm256_mullo_epi32(_mm256_and_si256(a, mask), iw);
                let y = _mm256_mullo_epi32(_mm256_and_si256(b, mask), w);
                _mm256_and_si256(_mm256_srli_epi32::<8>(_mm256_add_epi32(x, y)), mask)
            };
            let px = _mm256_or_si256(blend(rb_mask), blend(g_mask));
            _mm256_storeu_si256(out.as_mut_ptr().add(d) as *mut __m256i, px);
        }
    }
    hscale_row_scalar(src, &ix[n..], &wx[n..], &mut out[n..]);
}

/// Split full-width rows across threads, but only when the region is big enough
/// (> 2 MP) to pay for spawning them; ordinary windows render on the calling thread.
fn for_each_band(
    region: &mut [u32],
    row_len: usize,
    vis_w: usize,
    y0: i32,
    draw: impl Fn(&mut [u32], i32) + Sync,
) {
    let rows = region.len() / row_len;
    let mut threads = (rows * vis_w / 1_000_000).clamp(1, 4);
    if threads > 1 {
        threads = threads.min(thread::available_parallelism().map_or(1, |n| n.get()));
    }
    if threads == 1 {
        draw(region, y0);
        return;
    }
    let per = rows.div_ceil(threads);
    let draw = &draw;
    thread::scope(|s| {
        for (ci, chunk) in region.chunks_mut(per * row_len).enumerate() {
            s.spawn(move || draw(chunk, y0 + (ci * per) as i32));
        }
    });
}

/// High-speed blitter: resamples each source row horizontally once (AVX2 when available),
/// reuses it for every output row that needs it, then blends vertically.
fn blit_scaled_fast(
    buf: &mut [u32],
    bw: i32,
    bh: i32,
    src: &PixelBuf,
    dst: Rect,
    clip: Rect,
    bilinear: bool,
) {
    if src.width == 0 || src.height == 0 || dst.w <= 0 || dst.h <= 0 {
        return;
    }
    let x0 = dst.x.max(clip.x).max(0);
    let y0 = dst.y.max(clip.y).max(0);
    let x1 = (dst.x + dst.w).min(clip.x + clip.w).min(bw);
    let y1 = (dst.y + dst.h).min(clip.y + clip.h).min(bh);
    if x0 >= x1 || y0 >= y1 {
        return;
    }

    let sw = src.width as i32;
    let sh = src.height as i32;
    let scale_x = src.width as f32 / dst.w as f32;
    let scale_y = src.height as f32 / dst.h as f32;
    let vis_w = (x1 - x0) as usize;
    let bw_usize = bw as usize;
    let x0_usize = x0 as usize;

    if !bilinear || (dst.w == sw && dst.h == sh) {
        let mut x_map = Vec::with_capacity(vis_w);
        for dx in x0..x1 {
            let sx = (((dx - dst.x) as f32 + 0.5) * scale_x) as i32;
            x_map.push(sx.clamp(0, sw - 1) as usize);
        }

        let draw_rows = |dst_slice: &mut [u32], row_start: i32| {
            for (local_y, dst_row) in dst_slice.chunks_exact_mut(bw_usize).enumerate() {
                let dy = row_start + local_y as i32;
                let sy = ((((dy - dst.y) as f32 + 0.5) * scale_y) as i32).clamp(0, sh - 1) as usize;
                let s_row = &src.pixels[sy * sw as usize..(sy + 1) * sw as usize];
                let out = &mut dst_row[x0_usize..x0_usize + vis_w];
                for (o, &sx) in out.iter_mut().zip(x_map.iter()) {
                    *o = s_row[sx];
                }
            }
        };

        let region = &mut buf[y0 as usize * bw_usize..y1 as usize * bw_usize];
        for_each_band(region, bw_usize, vis_w, y0, draw_rows);
        return;
    }

    let max_sx = sw - 1;
    let max_sy = sh - 1;
    let mut ix = Vec::with_capacity(vis_w);
    let mut wx = Vec::with_capacity(vis_w);
    for dx in x0..x1 {
        let fx = ((dx - dst.x) as f32 + 0.5) * scale_x - 0.5;
        let i = (fx.floor() as i32).clamp(0, max_sx);
        ix.push(i as u32);
        wx.push(((fx - i as f32).clamp(0.0, 1.0) * 256.0) as u32);
    }

    let draw_rows_bilinear = |dst_slice: &mut [u32], row_start: i32| {
        let sw_u = sw as usize;
        let hscale = |sy: usize, out: &mut [u32]| {
            hscale_row(&src.pixels[sy * sw_u..(sy + 1) * sw_u], &ix, &wx, out)
        };
        // The two most recent horizontally scaled source rows, and which rows they are
        let (mut top, mut bot) = (vec![0u32; vis_w], vec![0u32; vis_w]);
        let (mut top_y, mut bot_y) = (usize::MAX, usize::MAX);
        for (local_y, dst_row) in dst_slice.chunks_exact_mut(bw_usize).enumerate() {
            let dy = row_start + local_y as i32;
            let fy = ((dy - dst.y) as f32 + 0.5) * scale_y - 0.5;
            let iy = (fy.floor() as i32).clamp(0, max_sy);
            let wy = ((fy - iy as f32).clamp(0.0, 1.0) * 256.0) as u32;
            let (iy, iy1) = (iy as usize, (iy + 1).min(max_sy) as usize);

            if top_y != iy {
                if bot_y == iy {
                    std::mem::swap(&mut top, &mut bot);
                    std::mem::swap(&mut top_y, &mut bot_y);
                } else {
                    hscale(iy, &mut top);
                    top_y = iy;
                }
            }
            if bot_y != iy1 {
                hscale(iy1, &mut bot);
                bot_y = iy1;
            }
            let out = &mut dst_row[x0_usize..x0_usize + vis_w];
            for ((o, &a), &b) in out.iter_mut().zip(&top).zip(&bot) {
                *o = lerp_px(a, b, wy);
            }
        }
    };

    let region = &mut buf[y0 as usize * bw_usize..y1 as usize * bw_usize];
    for_each_band(region, bw_usize, vis_w, y0, draw_rows_bilinear);
}

/// Header-only size check. Formats we cannot probe are preloaded as usual.
fn too_big_to_preload(path: &Path) -> bool {
    image::ImageReader::open(path)
        .and_then(|r| r.with_guessed_format())
        .ok()
        .and_then(|r| r.into_dimensions().ok())
        // 4 bytes per pixel, plus a third for the mipmap chain
        .is_some_and(|(w, h)| w as u64 * h as u64 * 16 / 3 > PRELOAD_MAX_BYTES as u64)
}

fn decode_full(path: &Path, bg: (u8, u8, u8)) -> Result<DecodedImage, String> {
    if let Some(base) = decode_fast_native(path, bg, None) {
        return Ok(build_decoded_image(base));
    }
    let img = open_image_auto(path, bg, None)?;
    let base = PixelBuf::from_dynamic(img, bg);
    Ok(build_decoded_image(base))
}

fn decode_thumb(path: &Path, bg: (u8, u8, u8)) -> Option<PixelBuf> {
    if let Some(cached) = load_disk_thumb(path, bg) {
        return Some(cached);
    }
    let thumb = if let Some(small) = decode_fast_native(path, bg, Some(THUMB_MAX_DIM)) {
        small.make_thumb(rgb_t(bg))
    } else {
        let img = open_image_auto(path, bg, Some(THUMB_MAX_DIM * 2)).ok()?;
        PixelBuf::thumb_from_dynamic(img, bg)
    };
    save_disk_thumb(path, bg, &thumb);
    Some(thumb)
}

// --- Lazy dlopen native SIMD decoders (libwebp.so.7 + libturbojpeg.so.0) ---
// Zero extra static ldd dependencies and zero startup cost; falls back cleanly if absent.

const RTLD_LAZY: c_int = 1;
const RTLD_LOCAL: c_int = 0;

unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

struct WebpLib {
    get_info: unsafe extern "C" fn(*const u8, usize, *mut c_int, *mut c_int) -> c_int,
    decode_bgra_into: unsafe extern "C" fn(*const u8, usize, *mut u8, usize, c_int) -> *mut u8,
}
unsafe impl Send for WebpLib {}
unsafe impl Sync for WebpLib {}

fn webp_lib() -> Option<&'static WebpLib> {
    static LIB: OnceLock<Option<WebpLib>> = OnceLock::new();
    LIB.get_or_init(|| unsafe {
        for name in [b"libwebp.so.7\0".as_slice(), b"libwebp.so\0".as_slice()] {
            let h = dlopen(name.as_ptr() as *const c_char, RTLD_LAZY | RTLD_LOCAL);
            if !h.is_null() {
                let gi = dlsym(h, b"WebPGetInfo\0".as_ptr() as *const c_char);
                let db = dlsym(h, b"WebPDecodeBGRAInto\0".as_ptr() as *const c_char);
                if !gi.is_null() && !db.is_null() {
                    return Some(WebpLib {
                        get_info: std::mem::transmute(gi),
                        decode_bgra_into: std::mem::transmute(db),
                    });
                }
            }
        }
        None
    })
    .as_ref()
}

#[repr(C)]
#[derive(Clone, Copy)]
struct TjScalingFactor {
    num: c_int,
    denom: c_int,
}

struct TurboJpegLib {
    init_decompress: unsafe extern "C" fn() -> *mut c_void,
    destroy: unsafe extern "C" fn(*mut c_void) -> c_int,
    decompress_header3: unsafe extern "C" fn(
        *mut c_void,
        *const u8,
        c_ulong,
        *mut c_int,
        *mut c_int,
        *mut c_int,
        *mut c_int,
    ) -> c_int,
    get_scaling_factors: unsafe extern "C" fn(*mut c_int) -> *const TjScalingFactor,
    decompress2: unsafe extern "C" fn(
        *mut c_void,
        *const u8,
        c_ulong,
        *mut u8,
        c_int,
        c_int,
        c_int,
        c_int,
        c_int,
    ) -> c_int,
}
unsafe impl Send for TurboJpegLib {}
unsafe impl Sync for TurboJpegLib {}

fn turbojpeg_lib() -> Option<&'static TurboJpegLib> {
    static LIB: OnceLock<Option<TurboJpegLib>> = OnceLock::new();
    LIB.get_or_init(|| unsafe {
        for name in [
            b"libturbojpeg.so.0\0".as_slice(),
            b"libturbojpeg.so\0".as_slice(),
        ] {
            let h = dlopen(name.as_ptr() as *const c_char, RTLD_LAZY | RTLD_LOCAL);
            if !h.is_null() {
                let init = dlsym(h, b"tjInitDecompress\0".as_ptr() as *const c_char);
                let dest = dlsym(h, b"tjDestroy\0".as_ptr() as *const c_char);
                let hdr = dlsym(h, b"tjDecompressHeader3\0".as_ptr() as *const c_char);
                let sf = dlsym(h, b"tjGetScalingFactors\0".as_ptr() as *const c_char);
                let dec = dlsym(h, b"tjDecompress2\0".as_ptr() as *const c_char);
                if !init.is_null()
                    && !dest.is_null()
                    && !hdr.is_null()
                    && !sf.is_null()
                    && !dec.is_null()
                {
                    return Some(TurboJpegLib {
                        init_decompress: std::mem::transmute(init),
                        destroy: std::mem::transmute(dest),
                        decompress_header3: std::mem::transmute(hdr),
                        get_scaling_factors: std::mem::transmute(sf),
                        decompress2: std::mem::transmute(dec),
                    });
                }
            }
        }
        None
    })
    .as_ref()
}

fn decode_fast_native(path: &Path, bg: (u8, u8, u8), thumb_dim: Option<u32>) -> Option<PixelBuf> {
    // Sniff first 12 bytes to route WebP / JPEG to SIMD native decoders regardless of extension
    let mut f = File::open(path).ok()?;
    let mut head = [0u8; 12];
    let n = f.read(&mut head).ok()?;
    if n < 3 {
        return None;
    }
    let is_jpeg = head[0] == 0xFF && head[1] == 0xD8 && head[2] == 0xFF;
    let is_webp = n >= 12 && &head[0..4] == b"RIFF" && &head[8..12] == b"WEBP";
    if !is_jpeg && !is_webp {
        return None;
    }
    let data = std::fs::read(path).ok()?;
    if is_webp {
        decode_webp_native(&data, bg)
    } else {
        decode_jpeg_turbo(&data, thumb_dim)
    }
}

fn decode_webp_native(data: &[u8], bg: (u8, u8, u8)) -> Option<PixelBuf> {
    let lib = webp_lib()?;
    let mut w: c_int = 0;
    let mut h: c_int = 0;
    if unsafe { (lib.get_info)(data.as_ptr(), data.len(), &mut w, &mut h) } == 0
        || w <= 0
        || h <= 0
    {
        return None;
    }
    let (wu, hu) = (w as usize, h as usize);
    let total = wu.checked_mul(hu)?;
    if total > MAX_IMAGE_PIXELS {
        return None;
    }
    let mut pixels = vec![0u32; total];
    let out_bytes = pixels.len().checked_mul(4)?;
    let stride = (w as i32).checked_mul(4)?;
    let res = unsafe {
        (lib.decode_bgra_into)(
            data.as_ptr(),
            data.len(),
            pixels.as_mut_ptr() as *mut u8,
            out_bytes,
            stride,
        )
    };
    if res.is_null() {
        return None;
    }
    // Composite alpha in-place (on little-endian, BGRA byte layout is 0xAARRGGBB)
    let bg_px = rgb_t(bg);
    let (bgr, bgg, bgb) = (bg.0 as u32, bg.1 as u32, bg.2 as u32);
    for p in &mut pixels {
        let v = *p;
        let a = v >> 24;
        if a == 255 {
            *p = v & 0x00FF_FFFF;
        } else if a == 0 {
            *p = bg_px;
        } else {
            let inv = 255 - a;
            let r = (((v >> 16) & 0xFF) * a + bgr * inv + 127) / 255;
            let g = (((v >> 8) & 0xFF) * a + bgg * inv + 127) / 255;
            let b = ((v & 0xFF) * a + bgb * inv + 127) / 255;
            *p = (r << 16) | (g << 8) | b;
        }
    }
    Some(PixelBuf {
        width: w as u32,
        height: h as u32,
        pixels,
    })
}

fn decode_jpeg_turbo(data: &[u8], thumb_dim: Option<u32>) -> Option<PixelBuf> {
    const TJPF_BGRX: c_int = 3;
    const TJFLAG_FASTUPSAMPLE: c_int = 256;
    const TJFLAG_FASTDCT: c_int = 2048;
    struct TjGuard {
        handle: *mut c_void,
        lib: &'static TurboJpegLib,
    }
    impl Drop for TjGuard {
        fn drop(&mut self) {
            unsafe { (self.lib.destroy)(self.handle) };
        }
    }
    let lib = turbojpeg_lib()?;
    let handle = unsafe { (lib.init_decompress)() };
    if handle.is_null() {
        return None;
    }
    let _guard = TjGuard { handle, lib };
    let mut w: c_int = 0;
    let mut h: c_int = 0;
    let mut subsamp: c_int = 0;
    let mut colorspace: c_int = 0;
    let ok = unsafe {
        (lib.decompress_header3)(
            handle,
            data.as_ptr(),
            data.len() as c_ulong,
            &mut w,
            &mut h,
            &mut subsamp,
            &mut colorspace,
        )
    };
    if ok != 0 || w <= 0 || h <= 0 {
        return None;
    }
    let (mut out_w, mut out_h) = (w, h);
    if let Some(target) = thumb_dim {
        let mut num_sf: c_int = 0;
        let sfs_ptr = unsafe { (lib.get_scaling_factors)(&mut num_sf) };
        if !sfs_ptr.is_null() && num_sf > 0 {
            let sfs = unsafe { std::slice::from_raw_parts(sfs_ptr, num_sf as usize) };
            let mut best = (w, h);
            for sf in sfs {
                let sw = (w * sf.num + sf.denom - 1) / sf.denom;
                let sh = (h * sf.num + sf.denom - 1) / sf.denom;
                if (sw as u32 >= target || sh as u32 >= target) && sw * sh < best.0 * best.1 {
                    best = (sw, sh);
                }
            }
            out_w = best.0.max(1);
            out_h = best.1.max(1);
        }
    }
    let total = (out_w as usize).checked_mul(out_h as usize)?;
    if total > MAX_IMAGE_PIXELS {
        return None;
    }
    let mut pixels = vec![0u32; total];
    let flags = if thumb_dim.is_some() {
        TJFLAG_FASTDCT | TJFLAG_FASTUPSAMPLE
    } else {
        TJFLAG_FASTUPSAMPLE
    };
    let rc = unsafe {
        (lib.decompress2)(
            handle,
            data.as_ptr(),
            data.len() as c_ulong,
            pixels.as_mut_ptr() as *mut u8,
            out_w,
            out_w * 4,
            out_h,
            TJPF_BGRX,
            flags,
        )
    };
    if rc != 0 {
        return None;
    }
    Some(PixelBuf {
        width: out_w as u32,
        height: out_h as u32,
        pixels,
    })
}

// --- Lightweight disk thumbnail cache (~/.cache/simv/thumbs/) ---

fn thumb_cache_dir() -> Option<&'static PathBuf> {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| {
        let base = std::env::var_os("XDG_CACHE_HOME")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
        let dir = base.join("simv").join("thumbs");
        let _ = std::fs::create_dir_all(&dir);
        Some(dir)
    })
    .as_ref()
}

fn thumb_cache_path(path: &Path, bg: (u8, u8, u8)) -> Option<PathBuf> {
    let dir = thumb_cache_dir()?;
    let meta = std::fs::metadata(path).ok()?;
    let mtime = meta
        .modified()
        .ok()?
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    // FNV-1a 64-bit hash of path + size + mtime + theme bg
    let mut h: u64 = 0xcbf29ce484222325;
    let mut mix = |bytes: &[u8]| {
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
    };
    mix(path.as_os_str().as_encoded_bytes());
    mix(&meta.len().to_le_bytes());
    mix(&mtime.as_secs().to_le_bytes());
    mix(&mtime.subsec_nanos().to_le_bytes());
    mix(&[bg.0, bg.1, bg.2]);
    Some(dir.join(format!("{h:016x}.smvt")))
}

fn load_disk_thumb(path: &Path, bg: (u8, u8, u8)) -> Option<PixelBuf> {
    let cp = thumb_cache_path(path, bg)?;
    let bytes = std::fs::read(cp).ok()?;
    if bytes.len() < 12 || &bytes[0..4] != b"SMVT" {
        return None;
    }
    let w = u32::from_le_bytes(bytes[4..8].try_into().ok()?);
    let h = u32::from_le_bytes(bytes[8..12].try_into().ok()?);
    if w == 0 || h == 0 || w > THUMB_MAX_DIM * 2 || h > THUMB_MAX_DIM * 2 {
        return None;
    }
    let expected = 12usize.checked_add((w as usize).checked_mul(h as usize)?.checked_mul(4)?)?;
    if bytes.len() != expected {
        return None;
    }
    let mut pixels = Vec::with_capacity((w as usize) * (h as usize));
    for chunk in bytes[12..].chunks_exact(4) {
        pixels.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
    }
    Some(PixelBuf {
        width: w,
        height: h,
        pixels,
    })
}

fn save_disk_thumb(path: &Path, bg: (u8, u8, u8), thumb: &PixelBuf) {
    let Some(cp) = thumb_cache_path(path, bg) else {
        return;
    };
    if cp.exists() {
        return;
    }
    let mut out = Vec::with_capacity(12 + thumb.pixels.len() * 4);
    out.extend_from_slice(b"SMVT");
    out.extend_from_slice(&thumb.width.to_le_bytes());
    out.extend_from_slice(&thumb.height.to_le_bytes());
    for &p in &thumb.pixels {
        out.extend_from_slice(&p.to_le_bytes());
    }
    let _ = std::fs::write(cp, out);
}

/// Keep ~/.cache/simv/thumbs bounded (<= 2000 files, pruning oldest to 1500) in background.
fn prune_disk_thumbs_async() {
    thread::spawn(|| {
        let Some(dir) = thumb_cache_dir() else {
            return;
        };
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut files: Vec<(SystemTime, PathBuf)> = entries
            .filter_map(|e| {
                let p = e.ok()?.path();
                let m = p.metadata().ok()?.modified().ok()?;
                Some((m, p))
            })
            .collect();
        if files.len() <= 2000 {
            return;
        }
        files.sort_unstable_by_key(|(m, _)| *m);
        for (_, p) in files.iter().take(files.len() - 1500) {
            let _ = std::fs::remove_file(p);
        }
    });
}

/// Open an image by sniffing its magic bytes instead of trusting the file extension
/// (e.g. WebP/PNG files saved with a `.jpg` suffix).
/// Falls back lazily to `rsvg-convert` (SVG/SVGZ) or `magick` (AVIF/HEIC/JXL/RAW/PSD/etc.)
/// so startup stays zero-overhead while still supporting uncommon formats.
fn open_image_auto(
    path: &Path,
    bg: (u8, u8, u8),
    max_dim: Option<u32>,
) -> Result<image::DynamicImage, String> {
    if is_svg_file(path) {
        if let Ok(img) = decode_via_rsvg(path, max_dim.unwrap_or(2048)) {
            return Ok(img);
        }
        return decode_via_magick(path, bg, max_dim);
    }

    let primary_err = match image::ImageReader::open(path)
        .and_then(|r| r.with_guessed_format())
    {
        Ok(reader) => match reader.decode() {
            Ok(img) => return Ok(img),
            Err(e) => e.to_string(),
        },
        Err(e) => e.to_string(),
    };

    decode_via_magick(path, bg, max_dim).map_err(|fallback_err| {
        format!("{primary_err} ({fallback_err})")
    })
}

fn is_svg_file(path: &Path) -> bool {
    if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
        if ext.eq_ignore_ascii_case("svg") || ext.eq_ignore_ascii_case("svgz") {
            return true;
        }
    }
    if let Ok(mut f) = File::open(path) {
        let mut head = [0u8; 256];
        if let Ok(n) = f.read(&mut head) {
            if let Ok(s) = std::str::from_utf8(&head[..n]) {
                let t = s.trim_start();
                return t.starts_with("<svg") || (t.starts_with("<?xml") && t.contains("<svg"));
            }
        }
    }
    false
}

fn decode_via_rsvg(path: &Path, width: u32) -> Result<image::DynamicImage, String> {
    let out = Command::new("rsvg-convert")
        .arg("-f")
        .arg("png")
        .arg("-w")
        .arg(width.to_string())
        .arg("--keep-aspect-ratio")
        .arg(path)
        .output()
        .map_err(|e| format!("rsvg-convert: {e}"))?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).trim().to_string());
    }
    image::load_from_memory_with_format(&out.stdout, image::ImageFormat::Png)
        .map_err(|e| e.to_string())
}

fn decode_via_magick(
    path: &Path,
    bg: (u8, u8, u8),
    max_dim: Option<u32>,
) -> Result<image::DynamicImage, String> {
    let mut src = path.as_os_str().to_os_string();
    src.push("[0]");
    let bg_hex = format!("#{:02x}{:02x}{:02x}", bg.0, bg.1, bg.2);
    let mut cmd = Command::new("magick");
    cmd.arg(&src)
        .arg("-auto-orient")
        .arg("-background")
        .arg(&bg_hex)
        .arg("-flatten");
    if let Some(d) = max_dim {
        cmd.arg("-thumbnail").arg(format!("{d}x{d}>"));
    }
    cmd.arg("ppm:-");
    let out = cmd.output().map_err(|e| format!("magick: {e}"))?;
    if !out.status.success() {
        let msg = String::from_utf8_lossy(&out.stderr).trim().to_string();
        return Err(if msg.is_empty() {
            "magick decode failed".to_string()
        } else {
            msg
        });
    }
    image::load_from_memory_with_format(&out.stdout, image::ImageFormat::Pnm)
        .map_err(|e| e.to_string())
}

enum StartupInput {
    Target(Option<PathBuf>),
    FileList {
        dir: PathBuf,
        files: Vec<PathBuf>,
        temp_file: Option<PathBuf>,
    },
}

impl Drop for SimvApp {
    fn drop(&mut self) {
        if let Some(p) = self.stdin_temp.take() {
            let _ = std::fs::remove_file(p);
        }
    }
}

fn looks_like_binary_image(buf: &[u8]) -> bool {
    if buf.is_empty() {
        return false;
    }
    if image::guess_format(buf).is_ok() {
        return true;
    }
    // JXL codestream / container
    if buf.starts_with(&[0xFF, 0x0A])
        || buf.starts_with(&[0x00, 0x00, 0x00, 0x0C, b'J', b'X', b'L', b' '])
    {
        return true;
    }
    // AVIF / HEIF / HEIC (ISOBMFF ftyp)
    if buf.len() >= 12 && &buf[4..8] == b"ftyp" {
        return true;
    }
    // PSD / JP2
    if buf.starts_with(b"8BPS")
        || buf.starts_with(&[0x00, 0x00, 0x00, 0x0C, b'j', b'P', b' ', b' '])
    {
        return true;
    }
    // SVG text stream
    let head = &buf[..buf.len().min(256)];
    if let Ok(s) = std::str::from_utf8(head) {
        let t = s.trim_start();
        if t.starts_with("<svg") || (t.starts_with("<?xml") && t.contains("<svg")) {
            return true;
        }
    }
    false
}

fn read_stdin_input(explicit: bool) -> StartupInput {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut buf = Vec::new();
    if std::io::stdin().read_to_end(&mut buf).is_err() || buf.is_empty() {
        if !explicit {
            return StartupInput::Target(None);
        }
        return StartupInput::FileList {
            dir: cwd,
            files: Vec::new(),
            temp_file: None,
        };
    }

    if looks_like_binary_image(&buf) {
        let tmp_dir = std::env::var_os("XDG_RUNTIME_DIR")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir);
        let ext = if std::str::from_utf8(&buf[..buf.len().min(256)])
            .map(|s| s.trim_start().starts_with("<svg") || s.contains("<svg"))
            .unwrap_or(false)
        {
            "svg"
        } else {
            "img"
        };
        let tmp_path = tmp_dir.join(format!("simv-stdin-{}.{ext}", std::process::id()));
        if std::fs::write(&tmp_path, &buf).is_ok() {
            return StartupInput::FileList {
                dir: cwd,
                files: vec![tmp_path.clone()],
                temp_file: Some(tmp_path),
            };
        }
    }

    let text = String::from_utf8_lossy(&buf);
    let sep: char = if text.contains('\0') { '\0' } else { '\n' };
    let mut files = Vec::new();
    for raw_line in text.split(sep) {
        let line = raw_line.trim().trim_matches(|c| c == '"' || c == '\'');
        if line.is_empty() {
            continue;
        }
        let p = PathBuf::from(line);
        let resolved = if p.is_absolute() { p } else { cwd.join(p) };
        if resolved.is_file() {
            files.push(resolved.canonicalize().unwrap_or(resolved));
        }
    }
    let dir = files
        .first()
        .and_then(|p| p.parent().map(Path::to_path_buf))
        .unwrap_or(cwd);
    StartupInput::FileList {
        dir,
        files,
        temp_file: None,
    }
}

const HELP: &str = "\
simv - 轻量的 Wayland 原生看图工具

用法:
  simv [目录]            浏览目录中的图片（默认当前目录）
  simv <图片>            打开图片，并浏览它所在的目录
  simv <图片> <图片>...  只浏览列出的图片
  simv -                 从标准输入读取图片数据或路径列表（换行或 NUL 分隔）

选项:
  -h, --help             显示帮助
  -V, --version          显示版本
  --                     之后的参数都当作路径

按键:
  ↓ → j / ↑ ← k          下一张 / 上一张
  0 r                    重置缩放和位置
  q Esc                  退出

鼠标:
  滚轮                   缩放图片；在侧栏上滚动列表
  拖动 / 双击            移动图片 / 重置缩放和位置
  拖动分隔线             调整侧栏宽度
";

/// Handle `--help`, `--version` and `--`; anything else starting with `-` is an error.
/// A lone `-` is left alone: it means stdin.
fn handle_options(args: &mut Vec<std::ffi::OsString>) {
    use std::io::Write;
    let mut i = 0;
    while i < args.len() {
        let text = match args[i].to_str() {
            Some("--") => {
                args.remove(i);
                // Keep a file literally named "-" from being taken as stdin
                for a in args[i..].iter_mut().filter(|a| *a == "-") {
                    *a = "./-".into();
                }
                return;
            }
            Some("-h" | "--help") => HELP,
            Some("-V" | "--version") => concat!("simv ", env!("CARGO_PKG_VERSION"), "\n"),
            _ if args[i] != "-" && args[i].as_encoded_bytes().starts_with(b"-") => {
                eprintln!("simv: 未知选项 {}\n运行 simv --help 查看用法", args[i].to_string_lossy());
                std::process::exit(2);
            }
            _ => {
                i += 1;
                continue;
            }
        };
        let _ = std::io::stdout().write_all(text.as_bytes());
        std::process::exit(0);
    }
}

fn parse_startup_input() -> StartupInput {
    let mut args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    handle_options(&mut args);
    if args.is_empty() {
        let is_pipe_or_file = std::fs::metadata("/proc/self/fd/0")
            .map(|m| m.file_type().is_fifo() || m.file_type().is_file())
            .unwrap_or(false);
        if !std::io::stdin().is_terminal() && is_pipe_or_file {
            return read_stdin_input(false);
        }
        return StartupInput::Target(None);
    }
    if args.len() == 1 && args[0] == "-" {
        return read_stdin_input(true);
    }
    if args.len() == 1 {
        return StartupInput::Target(Some(PathBuf::from(&args[0])));
    }
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut files = Vec::new();
    for a in args {
        let p = PathBuf::from(a);
        let resolved = if p.is_absolute() { p } else { cwd.join(p) };
        if resolved.is_file() {
            files.push(resolved.canonicalize().unwrap_or(resolved));
        }
    }
    let dir = files
        .first()
        .and_then(|p| p.parent().map(Path::to_path_buf))
        .unwrap_or(cwd);
    StartupInput::FileList {
        dir,
        files,
        temp_file: None,
    }
}

fn resolve_target(target: Option<PathBuf>) -> (PathBuf, Option<PathBuf>) {
    let path = match target {
        Some(p) => p.canonicalize().unwrap_or(p),
        None => std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
    };
    if path.is_file() {
        let dir = path
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."));
        (dir, Some(path))
    } else {
        (path, None)
    }
}

fn is_supported_image(path: &Path) -> bool {
    path.is_file()
        && path
            .extension()
            .and_then(|e| e.to_str())
            .map(|e| SUPPORTED_EXTS.contains(&e.to_ascii_lowercase().as_str()))
            .unwrap_or(false)
}

fn scan_images(dir: &Path) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut files: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| is_supported_image(p))
        .collect();
    files.sort_by(|a, b| {
        let na = a.file_name().map(|n| n.to_string_lossy()).unwrap_or_default();
        let nb = b.file_name().map(|n| n.to_string_lossy()).unwrap_or_default();
        natural_cmp(&na, &nb)
    });
    files
}

fn natural_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    let mut ia = a.chars().peekable();
    let mut ib = b.chars().peekable();
    loop {
        match (ia.peek(), ib.peek()) {
            (None, None) => return std::cmp::Ordering::Equal,
            (None, Some(_)) => return std::cmp::Ordering::Less,
            (Some(_), None) => return std::cmp::Ordering::Greater,
            (Some(&ca), Some(&cb)) if ca.is_ascii_digit() && cb.is_ascii_digit() => {
                let mut na = String::new();
                while let Some(&c) = ia.peek() {
                    if c.is_ascii_digit() {
                        na.push(c);
                        ia.next();
                    } else {
                        break;
                    }
                }
                let mut nb = String::new();
                while let Some(&c) = ib.peek() {
                    if c.is_ascii_digit() {
                        nb.push(c);
                        ib.next();
                    } else {
                        break;
                    }
                }
                let ord = na
                    .trim_start_matches('0')
                    .len()
                    .cmp(&nb.trim_start_matches('0').len())
                    .then_with(|| na.trim_start_matches('0').cmp(nb.trim_start_matches('0')))
                    .then_with(|| na.len().cmp(&nb.len()));
                if ord != std::cmp::Ordering::Equal {
                    return ord;
                }
            }
            (Some(&ca), Some(&cb)) => {
                let ord = ca.to_ascii_lowercase().cmp(&cb.to_ascii_lowercase());
                if ord != std::cmp::Ordering::Equal {
                    return ord;
                }
                ia.next();
                ib.next();
            }
        }
    }
}

fn main() {
    let input = parse_startup_input();
    let event_loop = EventLoop::<UserEvent>::with_user_event()
        .build()
        .expect("create event loop");
    event_loop.set_control_flow(ControlFlow::Wait);
    let proxy = event_loop.create_proxy();
    let mut app = SimvApp::new(input, proxy);
    let _ = event_loop.run_app(&mut app);
}
use std::os::unix::fs::FileTypeExt;
const MAX_THUMB_QUEUE: usize = 48;
const MAX_GLYPH_CACHE: usize = 2048;
const MAX_IMAGE_PIXELS: usize = 134_217_728; // 128 MP (~512 MB), prevents OOM on malformed headers

#[cfg(test)]
mod tests {
    use super::*;

    fn noise(n: usize) -> Vec<u32> {
        let mut z = 1u32;
        (0..n)
            .map(|_| {
                z ^= z << 13;
                z ^= z >> 17;
                z ^= z << 5;
                z & 0x00FF_FFFF
            })
            .collect()
    }

    #[test]
    fn hscale_matches_scalar() {
        for (sw, dw) in [(1, 9), (7, 31), (100, 37), (333, 1000)] {
            let src = noise(sw);
            let ix: Vec<u32> = (0..dw).map(|d| (d * sw / dw) as u32).collect();
            let wx: Vec<u32> = (0..dw).map(|d| (d * 37 % 257) as u32).collect();
            let (mut a, mut b) = (vec![0; dw], vec![0; dw]);
            hscale_row(&src, &ix, &wx, &mut a);
            hscale_row_scalar(&src, &ix, &wx, &mut b);
            assert_eq!(a, b);
        }
    }

    #[test]
    fn take_if_removes_matches_and_keeps_order() {
        let q = WorkQueue::new();
        for i in 0..5 {
            q.push_back(i);
        }
        assert_eq!(q.take_if(|i| i % 2 == 1), [1, 3]);
        assert_eq!((q.pop_blocking(), q.pop_blocking(), q.pop_blocking()), (Some(0), Some(2), Some(4)));
    }
}
