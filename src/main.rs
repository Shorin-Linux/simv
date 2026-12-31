use ab_glyph::{Font, FontRef, PxScale, ScaleFont};
use image::{AnimationDecoder, ImageDecoder};
use memmap2::Mmap;
use softbuffer::{Context, Surface};
use std::cell::Cell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::ffi::{CString, OsStr, OsString, c_char, c_int, c_ulong, c_void};
use std::io::{BufRead, BufReader, IsTerminal, Read, Seek, SeekFrom, Write};
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};
use std::sync::mpsc::{self, Receiver};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use winit::application::ApplicationHandler;
use winit::dpi::LogicalSize;
use winit::event::{ElementState, MouseButton, MouseScrollDelta, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop, EventLoopProxy};
use winit::keyboard::{Key, ModifiersState, NamedKey};
use winit::platform::wayland::WindowAttributesExtWayland;
use winit::window::{CursorIcon, Fullscreen, Window, WindowId};

const SUPPORTED_EXTS: &[&str] = &[
    "png", "apng", "jpg", "jpeg", "jfif", "webp", "gif", "bmp", "tif", "tiff", "ico", "qoi", "ppm", "pgm",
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
/// Byte budget for decoded frames of a single animated image (prevents OOM on huge animations).
const MAX_ANIM_BYTES: usize = 192 << 20;
const ITEM_PADDING: i32 = 8;
/// The scroll bar can be grabbed from here to BAR_GAP, both measured from the sidebar's right edge.
const BAR_STRIP: f32 = 12.0;
const BAR_GAP: f32 = 1.0;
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
    /// Matte behind transparent thumbnails; matches the sidebar they sit on.
    bg_thumb_rgb: (u8, u8, u8),
    bg_canvas: u32,
    bg_sidebar: u32,
    bg_divider: u32,
    bg_card_hover: u32,
    bg_card_sel: u32,
    border_sel: u32,
    bg_dialog: u32,
    border_dialog: u32,
    text_dialog: (u8, u8, u8),
    text_dialog_muted: (u8, u8, u8),
    text_dialog_disabled: (u8, u8, u8),
    bg_dialog_btn: u32,
    bg_dialog_btn_hover: u32,
    bg_danger: u32,
    bg_danger_hover: u32,
    border_err: u32,
    bg_thumb_empty: u32,
    scrollbar: u32,
    scrollbar_hover: u32,
    text_normal: (u8, u8, u8),
    text_sel: (u8, u8, u8),
    text_muted: (u8, u8, u8),
    text_err: (u8, u8, u8),
}

impl Default for Theme {
    fn default() -> Self {
        Self {
            bg_canvas_rgb: (16, 16, 19),
            bg_thumb_rgb: (24, 24, 28),
            bg_canvas: rgb(16, 16, 19),
            bg_sidebar: rgb(24, 24, 28),
            bg_divider: rgb(44, 44, 52),
            bg_card_hover: rgb(36, 36, 42),
            bg_card_sel: rgb(43, 56, 78),
            border_sel: rgb(106, 162, 245),
            bg_dialog: rgb(28, 32, 36),
            border_dialog: rgb(66, 71, 78),
            text_dialog: (224, 226, 232),
            text_dialog_muted: (150, 154, 162),
            text_dialog_disabled: (96, 100, 106),
            bg_dialog_btn: rgb(48, 52, 56),
            bg_dialog_btn_hover: rgb(62, 66, 72),
            bg_danger: rgb(48, 52, 56),
            bg_danger_hover: rgb(72, 42, 46),
            border_err: rgb(255, 138, 128),
            bg_thumb_empty: rgb(33, 33, 38),
            scrollbar: rgb(73, 73, 78),
            scrollbar_hover: rgb(118, 118, 125),
            text_normal: (198, 198, 208),
            text_sel: (242, 246, 255),
            text_muted: (138, 138, 148),
            text_err: (255, 138, 128),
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
        let bg_divider_rgb = get(&["borders", "sidebar_border_color"])
            .map(|b| mix_rgb(bg_sidebar_rgb, b, 0.65))
            .unwrap_or_else(|| mix_rgb(bg_sidebar_rgb, text_normal, 0.14));
        let bg_card_hover_rgb = mix_rgb(bg_sidebar_rgb, text_normal, 0.07);
        let bg_card_sel_rgb = mix_rgb(bg_sidebar_rgb, accent, 0.22);
        let bg_thumb_empty_rgb = mix_rgb(bg_sidebar_rgb, text_normal, 0.05);
        let scrollbar_rgb = mix_rgb(bg_sidebar_rgb, text_normal, 0.28);
        let scrollbar_hover_rgb = mix_rgb(bg_sidebar_rgb, text_normal, 0.54);
        let text_muted = mix_rgb(text_normal, bg_canvas_rgb, 0.40);
        let bg_dialog_rgb = get(&[
            "dialog_bg_color",
            "popover_bg_color",
            "window_bg_color",
            "theme_bg_color",
        ])
        .unwrap_or(bg_sidebar_rgb);
        let text_dialog = get(&[
            "dialog_fg_color",
            "popover_fg_color",
            "window_fg_color",
            "theme_fg_color",
        ])
        .unwrap_or(text_sel);
        let text_dialog_muted = mix_rgb(bg_dialog_rgb, text_dialog, 0.62);
        let border_dialog_rgb = get(&["borders", "sidebar_border_color"])
            .unwrap_or_else(|| mix_rgb(bg_dialog_rgb, text_dialog, 0.18));
        let bg_dialog_btn_rgb = mix_rgb(bg_dialog_rgb, text_dialog, 0.10);
        let bg_dialog_btn_hover_rgb = mix_rgb(bg_dialog_rgb, text_dialog, 0.17);
        let dialog_luma = (bg_dialog_rgb.0 as u32 * 299
            + bg_dialog_rgb.1 as u32 * 587
            + bg_dialog_rgb.2 as u32 * 114)
            / 1000;
        let default_red = if dialog_luma < 128 { (255, 138, 128) } else { (179, 38, 30) };
        let text_err = get(&["error_color", "destructive_bg_color"]).unwrap_or(default_red);
        let bg_danger_rgb = bg_dialog_btn_rgb;
        let bg_danger_hover_rgb = mix_rgb(bg_dialog_rgb, text_err, 0.20);

        Self {
            bg_canvas_rgb,
            bg_thumb_rgb: bg_sidebar_rgb,
            bg_canvas: rgb_t(bg_canvas_rgb),
            bg_sidebar: rgb_t(bg_sidebar_rgb),
            bg_divider: rgb_t(bg_divider_rgb),
            bg_card_hover: rgb_t(bg_card_hover_rgb),
            bg_card_sel: rgb_t(bg_card_sel_rgb),
            border_sel: rgb_t(accent),
            bg_dialog: rgb_t(bg_dialog_rgb),
            border_dialog: rgb_t(border_dialog_rgb),
            text_dialog,
            text_dialog_muted,
            text_dialog_disabled: mix_rgb(bg_dialog_rgb, text_dialog, 0.34),
            bg_dialog_btn: rgb_t(bg_dialog_btn_rgb),
            bg_dialog_btn_hover: rgb_t(bg_dialog_btn_hover_rgb),
            bg_danger: rgb_t(bg_danger_rgb),
            bg_danger_hover: rgb_t(bg_danger_hover_rgb),
            border_err: rgb_t(text_err),
            bg_thumb_empty: rgb_t(bg_thumb_empty_rgb),
            scrollbar: rgb_t(scrollbar_rgb),
            scrollbar_hover: rgb_t(scrollbar_hover_rgb),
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
struct AnimFrame {
    buf: PixelBuf,
    delay: Duration,
}

struct DecodedImage {
    levels: Vec<PixelBuf>,
    /// Non-empty (len >= 2) only for animated images (GIF, animated WebP, APNG).
    frames: Vec<AnimFrame>,
}

impl DecodedImage {
    fn is_animated(&self) -> bool {
        self.frames.len() > 1
    }

    fn base(&self) -> &PixelBuf {
        if !self.frames.is_empty() {
            &self.frames[0].buf
        } else {
            &self.levels[0]
        }
    }

    fn thumb_source(&self) -> &PixelBuf {
        if !self.frames.is_empty() {
            &self.frames[0].buf
        } else {
            self.levels.last().unwrap()
        }
    }

    fn bytes(&self) -> usize {
        let lvl_bytes: usize = self.levels.iter().map(|l| l.pixels.len() * 4).sum();
        let anim_bytes: usize = self.frames.iter().map(|f| f.buf.pixels.len() * 4).sum();
        lvl_bytes + anim_bytes + self.frames.capacity() * std::mem::size_of::<AnimFrame>()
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

    fn frame_for_draw(&self, frame_idx: usize, target_w: i32, target_h: i32) -> &PixelBuf {
        if !self.frames.is_empty() {
            &self.frames[frame_idx % self.frames.len()].buf
        } else {
            self.pick_level(target_w, target_h)
        }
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
        // Avoid creating up to eight threads for every modest animation frame.
        if total >= 2_000_000 {
            let threads = thread::available_parallelism()
                .map(|n| n.get().min(total / 1_000_000).min(8))
                .unwrap_or(2);
            let chunk_px = total.div_ceil(threads);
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
    DecodedImage {
        levels,
        frames: Vec::new(),
    }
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

#[derive(Debug, Clone)]
struct DirChange {
    generation: u64,
    modified: Vec<OsString>,
    all_dirty: bool,
}

#[derive(Debug, Clone)]
enum UserEvent {
    WorkerReady,
    ClipboardDone(&'static str),
    /// The save dialog closed; `None` when it was cancelled.
    SaveChosen(Option<PathBuf>),
    SaveDone(String),
    DirChanged(DirChange),
}

/// LIFO / priority work queue so visible thumbnails and the currently selected image
/// always jump to the front ahead of stale scrolled-past items.
struct WorkQueue<T> {
    items: Mutex<VecDeque<T>>,
    closed: AtomicBool,
    cv: Condvar,
}

impl<T> WorkQueue<T> {
    fn new() -> Self {
        Self {
            items: Mutex::new(VecDeque::new()),
            closed: AtomicBool::new(false),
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

    fn close(&self) {
        let mut q = self.items.lock().unwrap();
        self.closed.store(true, Ordering::Relaxed);
        q.clear();
        self.cv.notify_all();
    }

    fn pop_blocking(&self) -> Option<T> {
        let mut q = self.items.lock().unwrap();
        loop {
            if let Some(item) = q.pop_front() {
                return Some(item);
            }
            if self.closed.load(Ordering::Relaxed) {
                return None;
            }
            q = self.cv.wait(q).unwrap();
        }
    }
}

struct SavedState {
    width: u32,
    height: u32,
    sidebar_w: u32,
    show_sidebar: bool,
}

impl Default for SavedState {
    fn default() -> Self {
        Self {
            width: DEFAULT_WIN_W,
            height: DEFAULT_WIN_H,
            sidebar_w: DEFAULT_SIDEBAR_W,
            show_sidebar: true,
        }
    }
}

fn state_file_in(xdg_var: &str, home_dir: &str) -> Option<PathBuf> {
    std::env::var_os(xdg_var)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(home_dir)))
        .map(|base| base.join("simv").join("state"))
}

fn state_file_path() -> Option<PathBuf> {
    state_file_in("XDG_CACHE_HOME", ".cache")
}

/// Where the state lived before it moved to the cache directory.
fn old_state_file_path() -> Option<PathBuf> {
    state_file_in("XDG_CONFIG_HOME", ".config")
}

fn load_state() -> SavedState {
    [state_file_path(), old_state_file_path()]
        .into_iter()
        .flatten()
        .find_map(|path| std::fs::read_to_string(path).ok())
        .map(|content| parse_state(&content))
        .unwrap_or_default()
}

fn parse_state(content: &str) -> SavedState {
    let mut state = SavedState::default();
    for line in content.lines() {
        if let Some((k, v)) = line.split_once('=') {
            if let Ok(val) = v.trim().parse::<u32>() {
                match k.trim() {
                    "width" => state.width = val.clamp(400, 7680),
                    "height" => state.height = val.clamp(300, 4320),
                    "sidebar_w" => state.sidebar_w = val.clamp(MIN_SIDEBAR_W, MAX_SIDEBAR_W),
                    "show_sidebar" => state.show_sidebar = val != 0,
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
    if std::fs::write(&path, format_state(state)).is_err() {
        return;
    }
    if let Some(old) = old_state_file_path().filter(|old| *old != path) {
        if std::fs::remove_file(&old).is_ok() {
            // Only goes away when nothing else is in it.
            let _ = old.parent().map(std::fs::remove_dir);
        }
    }
}

fn format_state(state: &SavedState) -> String {
    format!(
        "width={}\nheight={}\nsidebar_w={}\nshow_sidebar={}\n",
        state.width,
        state.height,
        state.sidebar_w,
        u32::from(state.show_sidebar)
    )
}

struct GlyphBitmap {
    width: i32,
    height: i32,
    left: i32,
    top: i32,
    advance: f32,
    alpha: Vec<u8>,
}

struct LoadedFont {
    _mmap: Mmap,
    ptr: (*const u8, usize),
    index: u32,
}

impl LoadedFont {
    fn load(path: &str, index: u32) -> Option<Self> {
        let file = File::open(path).ok()?;
        let mmap = unsafe { Mmap::map(&file).ok()? };
        let slice: &[u8] = &mmap;
        FontRef::try_from_slice_and_index(slice, index).ok()?;
        let ptr = (slice.as_ptr(), slice.len());
        Some(Self {
            _mmap: mmap,
            ptr,
            index,
        })
    }

    fn font_ref(&self) -> Option<FontRef<'_>> {
        let slice = unsafe { std::slice::from_raw_parts(self.ptr.0, self.ptr.1) };
        FontRef::try_from_slice_and_index(slice, self.index).ok()
    }
}

fn gtk_font_family() -> Option<String> {
    let base = std::env::var_os("XDG_CONFIG_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".config")))?;
    for rel in ["gtk-4.0/settings.ini", "gtk-3.0/settings.ini"] {
        let Ok(content) = std::fs::read_to_string(base.join(rel)) else {
            continue;
        };
        for line in content.lines() {
            let line = line.trim();
            let Some((k, v)) = line.split_once('=') else {
                continue;
            };
            if k.trim() == "gtk-font-name" {
                let raw = v.trim().trim_matches('"');
                // Strip trailing point size (e.g. "Adwaita Sans 11" -> "Adwaita Sans")
                let family = match raw.rsplit_once(' ') {
                    Some((head, tail)) if tail.parse::<f32>().is_ok() => head.trim(),
                    _ => raw,
                };
                if !family.is_empty() {
                    return Some(family.to_string());
                }
            }
        }
    }
    None
}

/// Convert CSS/GTK em pixel size to `ab_glyph::PxScale` (which scales `ascent - descent`).
#[inline]
fn em_to_px_scale(font: &FontRef<'_>, em_px: f32) -> PxScale {
    let upem = font.units_per_em().unwrap_or(1000.0).max(1.0);
    PxScale::from(em_px * (font.height_unscaled() / upem))
}

#[inline]
fn blend_glyph_channel(fg: u8, bg: u32, a: u32) -> u8 {
    // Gamma-2.0 linear-light blend keeps thin strokes crisp on both dark and light themes
    let f2 = (fg as u32) * (fg as u32);
    let b2 = bg * bg;
    let lin = (f2 * a + b2 * (255 - a) + 127) / 255;
    (lin as f32).sqrt().round().clamp(0.0, 255.0) as u8
}

struct FontCache {
    fonts: Vec<LoadedFont>,
    glyphs: HashMap<(usize, u16, u16), GlyphBitmap>,
    /// Whether a font with menu icons is available; None until a menu is first opened.
    icons: Option<bool>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TextAlign {
    Left,
    Center,
    Right,
}

impl FontCache {
    fn new() -> Self {
        let mut fonts = Vec::new();
        let mut seen: HashSet<(String, u32)> = HashSet::new();
        fn push_font(
            fonts: &mut Vec<LoadedFont>,
            seen: &mut HashSet<(String, u32)>,
            path: &str,
            index: u32,
        ) {
            if fonts.len() >= 4 || !seen.insert((path.to_string(), index)) {
                return;
            }
            if let Some(lf) = LoadedFont::load(path, index) {
                fonts.push(lf);
            }
        }

        // Build a system-matched fallback chain (GTK UI font -> CJK -> general Latin/symbols)
        let pattern = match gtk_font_family() {
            Some(fam) => format!("{fam}:lang=zh"),
            None => "sans-serif:lang=zh".to_string(),
        };
        if let Ok(out) = Command::new("fc-match")
            .args(["-s", "-f", "%{index}\t%{slant}\t%{weight}\t%{file}\n", &pattern])
            .output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout);
            for line in text.lines() {
                let mut parts = line.splitn(4, '\t');
                let idx = parts.next().and_then(|s| s.trim().parse::<u32>().ok());
                let slant = parts.next().and_then(|s| s.trim().parse::<i32>().ok());
                let weight = parts.next().and_then(|s| s.trim().parse::<i32>().ok());
                let path = parts.next().map(str::trim).filter(|s| !s.is_empty());
                if let (Some(idx), Some(slant), Some(weight), Some(path)) = (idx, slant, weight, path) {
                    // Keep upright regular faces only
                    if slant == 0 && (60..=120).contains(&weight) {
                        push_font(&mut fonts, &mut seen, path, idx);
                    }
                }
                if fonts.len() >= 4 {
                    break;
                }
            }
        }

        if fonts.len() < 2 {
            for (path, index) in [
                ("/usr/share/fonts/Adwaita/AdwaitaSans-Regular.ttf", 0),
                ("/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc", 2),
                ("/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc", 0),
                ("/usr/share/fonts/noto/NotoSans-Regular.ttf", 0),
                ("/usr/share/fonts/TTF/DejaVuSans.ttf", 0),
            ] {
                push_font(&mut fonts, &mut seen, path, index);
            }
        }

        Self {
            fonts,
            glyphs: HashMap::new(),
            icons: None,
        }
    }

    fn has_glyph(&self, c: char) -> bool {
        self.fonts
            .iter()
            .any(|lf| lf.font_ref().is_some_and(|f| f.glyph_id(c).0 != 0))
    }

    /// Look for an icon font only once a menu needs it, so startup does not pay for the search.
    fn ensure_icons(&mut self) {
        if self.icons.is_some() {
            return;
        }
        if !self.has_glyph(ICON_PROBE)
            && let Some(font) = find_icon_font()
        {
            self.fonts.push(font);
        }
        self.icons = Some(self.has_glyph(ICON_PROBE));
    }

    fn measure_text(&self, text: &str, px_size: f32) -> f32 {
        if self.fonts.is_empty() {
            return 0.0;
        }
        let font_refs: Vec<FontRef<'_>> = self
            .fonts
            .iter()
            .filter_map(|lf| lf.font_ref())
            .collect();
        if font_refs.is_empty() {
            return 0.0;
        }
        let scales: Vec<PxScale> = font_refs
            .iter()
            .map(|f| em_to_px_scale(f, px_size))
            .collect();
        let mut w = 0.0f32;
        let mut prev: Option<(usize, ab_glyph::GlyphId)> = None;
        for c in text.chars() {
            let (fi, gid) = font_refs
                .iter()
                .enumerate()
                .find_map(|(i, f)| {
                    let g = f.glyph_id(c);
                    (g.0 != 0).then_some((i, g))
                })
                .unwrap_or_else(|| (0, font_refs[0].glyph_id(c)));
            let sc = font_refs[fi].as_scaled(scales[fi]);
            if let Some((pfi, pgid)) = prev
                && pfi == fi
            {
                w += sc.kern(pgid, gid);
            }
            w += sc.h_advance(gid);
            prev = Some((fi, gid));
        }
        w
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
        self.draw_text_aligned(buf, buf_w, buf_h, rect, text, px_size, color, TextAlign::Center);
    }

    fn draw_text_left(
        &mut self,
        buf: &mut [u32],
        buf_w: i32,
        buf_h: i32,
        rect: Rect,
        text: &str,
        px_size: f32,
        color: (u8, u8, u8),
    ) {
        self.draw_text_aligned(buf, buf_w, buf_h, rect, text, px_size, color, TextAlign::Left);
    }

    fn draw_text_right(
        &mut self,
        buf: &mut [u32],
        buf_w: i32,
        buf_h: i32,
        rect: Rect,
        text: &str,
        px_size: f32,
        color: (u8, u8, u8),
    ) {
        self.draw_text_aligned(buf, buf_w, buf_h, rect, text, px_size, color, TextAlign::Right);
    }

    fn draw_text_aligned(
        &mut self,
        buf: &mut [u32],
        buf_w: i32,
        buf_h: i32,
        rect: Rect,
        text: &str,
        px_size: f32,
        color: (u8, u8, u8),
        align: TextAlign,
    ) {
        if self.fonts.is_empty() {
            return;
        }
        let font_refs: Vec<FontRef<'_>> = self
            .fonts
            .iter()
            .filter_map(|lf| lf.font_ref())
            .collect();
        if font_refs.is_empty() {
            return;
        }
        let scales: Vec<PxScale> = font_refs
            .iter()
            .map(|f| em_to_px_scale(f, px_size))
            .collect();
        let primary_scaled = font_refs[0].as_scaled(scales[0]);
        let ascent = primary_scaled.ascent();
        let descent = primary_scaled.descent();
        let size_key = (px_size * 10.0) as u16;

        let resolve_char = |c: char| -> (usize, ab_glyph::GlyphId) {
            for (fi, f) in font_refs.iter().enumerate() {
                let gid = f.glyph_id(c);
                if gid.0 != 0 {
                    return (fi, gid);
                }
            }
            (0, font_refs[0].glyph_id(c))
        };

        let pad_x = if align == TextAlign::Center { 6 } else { 0 };
        let max_w = (rect.w - pad_x).max(8) as f32;
        let mut chars: Vec<char> = text.chars().collect();
        let measure = |cs: &[char]| -> f32 {
            let mut w = 0.0f32;
            let mut prev: Option<(usize, ab_glyph::GlyphId)> = None;
            for &c in cs {
                let (fi, gid) = resolve_char(c);
                let sc = font_refs[fi].as_scaled(scales[fi]);
                if let Some((pfi, pgid)) = prev
                    && pfi == fi
                {
                    w += sc.kern(pgid, gid);
                }
                w += sc.h_advance(gid);
                prev = Some((fi, gid));
            }
            w
        };
        let mut total_w = measure(&chars);

        if total_w > max_w {
            let (efi, egid) = resolve_char('…');
            let ell_w = font_refs[efi].as_scaled(scales[efi]).h_advance(egid);
            let mut acc = 0.0;
            let mut keep = 0;
            let mut prev: Option<(usize, ab_glyph::GlyphId)> = None;
            for &c in &chars {
                let (fi, gid) = resolve_char(c);
                let sc = font_refs[fi].as_scaled(scales[fi]);
                let kern = match prev {
                    Some((pfi, pgid)) if pfi == fi => sc.kern(pgid, gid),
                    _ => 0.0,
                };
                let adv = sc.h_advance(gid);
                if acc + kern + adv + ell_w > max_w {
                    break;
                }
                acc += kern + adv;
                keep += 1;
                prev = Some((fi, gid));
            }
            chars.truncate(keep);
            chars.push('…');
            total_w = acc + ell_w;
        }

        let mut resolved: Vec<(usize, ab_glyph::GlyphId, f32)> = Vec::with_capacity(chars.len());
        let mut prev: Option<(usize, ab_glyph::GlyphId)> = None;
        for &c in &chars {
            let (fi, gid) = resolve_char(c);
            let sc = font_refs[fi].as_scaled(scales[fi]);
            let kern = match prev {
                Some((pfi, pgid)) if pfi == fi => sc.kern(pgid, gid),
                _ => 0.0,
            };
            prev = Some((fi, gid));
            let key = (fi, gid.0, size_key);
            if !self.glyphs.contains_key(&key) {
                if self.glyphs.len() >= MAX_GLYPH_CACHE {
                    self.glyphs.clear();
                }
                let advance = sc.h_advance(gid);
                let glyph = gid.with_scale(scales[fi]);
                let bm = if let Some(outline) = font_refs[fi].outline_glyph(glyph) {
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
                self.glyphs.insert(key, bm);
            }
            resolved.push((fi, gid, kern));
        }

        let start_x = match align {
            TextAlign::Center => rect.x as f32 + ((rect.w as f32 - total_w) * 0.5).max(3.0),
            TextAlign::Left => rect.x as f32,
            TextAlign::Right => rect.x as f32 + (rect.w as f32 - total_w).max(0.0),
        };
        let baseline_y = rect.y as f32 + (rect.h as f32 + ascent + descent) * 0.5;
        let mut cursor_x = start_x;

        let clip_x0 = rect.x.max(0);
        let clip_y0 = rect.y.max(0);
        let clip_x1 = (rect.x + rect.w).min(buf_w);
        let clip_y1 = (rect.y + rect.h).min(buf_h);

        for (fi, gid, kern) in resolved {
            cursor_x += kern;
            let Some(bm) = self.glyphs.get(&(fi, gid.0, size_key)) else {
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
                        let r = blend_glyph_channel(color.0, dr, a);
                        let g = blend_glyph_channel(color.1, dg, a);
                        let b = blend_glyph_channel(color.2, db, a);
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

impl Rect {
    fn contains(&self, px: f32, py: f32) -> bool {
        let x = px as i32;
        let y = py as i32;
        x >= self.x && x < self.x + self.w && y >= self.y && y < self.y + self.h
    }
}

#[derive(Clone)]
struct DeleteConfirm {
    index: usize,
    path: PathBuf,
    name: String,
    focus_delete: bool,
    error: Option<String>,
}

#[derive(Clone, Copy)]
struct DeleteDialogLayout {
    box_rect: Rect,
    title_rect: Rect,
    hint_rect: Rect,
    btn_cancel: Rect,
    btn_delete: Rect,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MenuAction {
    CopyImage,
    SaveAs,
    CopyPath,
    OpenSima,
    ResetView,
    ToggleSidebar,
    ToggleFullscreen,
    Trash,
}

#[derive(Clone, Copy)]
struct ContextMenu {
    x: f32,
    y: f32,
}

struct MenuRow {
    action: MenuAction,
    icon: &'static str,
    label: &'static str,
    shortcut: &'static str,
    danger: bool,
    enabled: bool,
    rect: Rect,
}

struct ContextMenuLayout {
    box_rect: Rect,
    rows: Vec<MenuRow>,
    separators: Vec<i32>,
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
    show_sidebar: bool,
    theme: Theme,
    theme_mtime: Option<SystemTime>,

    dir: PathBuf,
    initial_file: Option<PathBuf>,
    files: Vec<PathBuf>,
    selected: Option<usize>,
    session: u64,
    stdin_temp: Option<StdinTemp>,
    watch_gen: u64,
    dir_watcher: Option<DirWatcher>,

    // Full-image LRU cache (instant 0ms switch for adjacent preloaded images)
    full_cache: HashMap<usize, Result<Arc<DecodedImage>, String>>,
    full_order: VecDeque<usize>,
    full_pending: HashSet<usize>,
    current_img: Option<Arc<DecodedImage>>,
    anim_frame: usize,
    anim_next_at: Option<Instant>,
    /// A frame was requested but not drawn yet. Hidden windows never draw, so timers stop.
    anim_undrawn: bool,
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
    cursor_icon: Cell<CursorIcon>,
    dragging_canvas: bool,
    dragging_divider: bool,
    /// Where on the scroll bar's handle the pointer holds it, from the handle's top.
    dragging_bar: Option<f32>,
    last_drag_x: f32,
    last_drag_y: f32,
    last_click_time: Option<Instant>,
    last_click_pos: (f32, f32),

    // Bounded thumbnail LRU cache
    thumbs: HashMap<usize, Option<PixelBuf>>,
    thumb_order: VecDeque<usize>,
    thumb_pending: HashSet<usize>,
    sidebar_buf: Vec<u32>,
    sidebar_key: (i32, i32, i32, Option<usize>, Option<usize>, bool, u64),
    sidebar_gen: u64,

    fonts: FontCache,
    delete_confirm: Option<DeleteConfirm>,
    context_menu: Option<ContextMenu>,
    modifiers: ModifiersState,
    toast: Option<(String, Instant)>,
    proxy: EventLoopProxy<UserEvent>,
    clipboard_busy: bool,
    save_dialog: Option<(std::process::Child, PathBuf)>,
    saving: Option<thread::JoinHandle<()>>,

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
        let (dir, initial_file, files, selected, stdin_temp, watch_dir) = match input {
            StartupInput::Target(target) => {
                let (dir, initial_file) = resolve_target(target);
                let files = scan_images(&dir, initial_file.as_deref());
                let selected = initial_file
                    .as_ref()
                    .and_then(|f| files.iter().position(|p| p == f))
                    .or_else(|| if files.is_empty() { None } else { Some(0) });
                (dir, initial_file, files, selected, None, true)
            }
            StartupInput::FileList { dir, files, temp_file } => {
                let selected = if files.is_empty() { None } else { Some(0) };
                (dir, None, files, selected, temp_file, false)
            }
        };

        // 2-thread full-image decoder pool (selected image jumps to front; adjacent images preload)
        let full_queue = Arc::new(WorkQueue::<FullReq>::new());
        let (full_resp_tx, full_rx) = mpsc::sync_channel::<FullResp>(2);
        for _ in 0..2 {
            let q = full_queue.clone();
            let tx = full_resp_tx.clone();
            let p = proxy.clone();
            thread::spawn(move || {
                while let Some(req) = q.pop_blocking() {
                    let result = decode_full(&req.path, req.bg, !req.high_priority)
                        .transpose()
                        .map(|r| r.map(Arc::new));
                    if tx
                        .send(FullResp {
                            session: req.session,
                            index: req.index,
                            result,
                        })
                        .is_err()
                        || p.send_event(UserEvent::WorkerReady).is_err()
                    {
                        break;
                    }
                }
            });
        }

        // Multi-threaded thumbnail pool (LIFO so currently visible rows finish first)
        let thumb_workers = thread::available_parallelism()
            .map(|n| (n.get() / 2).clamp(2, 6))
            .unwrap_or(4);
        let thumb_queue = Arc::new(WorkQueue::<ThumbReq>::new());
        let (thumb_resp_tx, thumb_rx) = mpsc::sync_channel::<ThumbResp>(MAX_THUMB_QUEUE);
        for _ in 0..thumb_workers {
            let q = thumb_queue.clone();
            let tx = thumb_resp_tx.clone();
            let p = proxy.clone();
            thread::spawn(move || {
                while let Some(req) = q.pop_blocking() {
                    let image = decode_thumb(&req.path, req.bg);
                    if tx
                        .send(ThumbResp {
                            session: req.session,
                            index: req.index,
                            image,
                        })
                        .is_err()
                        || p.send_event(UserEvent::WorkerReady).is_err()
                    {
                        break;
                    }
                }
            });
        }
        prune_disk_thumbs_async();
        let watch_gen = 1u64;
        let dir_watcher = if watch_dir {
            let p = proxy.clone();
            DirWatcher::new(
                dir.clone(),
                initial_file.as_deref().and_then(Path::file_name).map(OsStr::to_os_string),
                watch_gen,
                move |change| p.send_event(UserEvent::DirChanged(change)).is_ok(),
            )
        } else {
            None
        };

        let mut app = Self {
            window: None,
            surface: None,
            surface_size: (0, 0),
            win_w: saved_state.width,
            win_h: saved_state.height,
            scale_factor: 1.0,
            sidebar_w: saved_state.sidebar_w,
            show_sidebar: saved_state.show_sidebar,
            saved_state,
            theme,
            theme_mtime,
            dir,
            initial_file,
            files,
            selected,
            session: 1,
            stdin_temp,
            watch_gen,
            dir_watcher,
            full_cache: HashMap::new(),
            full_order: VecDeque::new(),
            full_pending: HashSet::new(),
            current_img: None,
            anim_frame: 0,
            anim_next_at: None,
            anim_undrawn: false,
            load_error: None,
            loading: false,
            zoom: 1.0,
            pan_x: 0.0,
            pan_y: 0.0,
            scroll_y: 0.0,
            cursor_x: 0.0,
            cursor_y: 0.0,
            cursor_icon: Cell::new(CursorIcon::Default),
            dragging_canvas: false,
            dragging_divider: false,
            dragging_bar: None,
            last_drag_x: 0.0,
            last_drag_y: 0.0,
            last_click_time: None,
            last_click_pos: (0.0, 0.0),
            thumbs: HashMap::new(),
            thumb_order: VecDeque::new(),
            thumb_pending: HashSet::new(),
            sidebar_buf: Vec::new(),
            sidebar_key: (0, 0, 0, None, None, false, u64::MAX),
            sidebar_gen: 0,
            fonts: FontCache::new(),
            delete_confirm: None,
            context_menu: None,
            modifiers: ModifiersState::empty(),
            toast: None,
            proxy,
            clipboard_busy: false,
            save_dialog: None,
            saving: None,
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
        if !self.show_sidebar {
            return 0;
        }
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

    /// The strip at the sidebar's right edge where the scroll bar can be grabbed.
    fn on_scroll_bar(&self, px: f32) -> bool {
        let (sb_w, scale) = (self.sidebar_px() as f32, self.scale_factor as f32);
        self.max_scroll() > 0.0 && px >= sb_w - BAR_STRIP * scale && px < sb_w - BAR_GAP * scale
    }

    /// Where the sidebar's width can be dragged. It keeps off the scroll bar when there is one.
    fn on_divider(&self, px: f32) -> bool {
        let (sb_w, scale) = (self.sidebar_px() as f32, self.scale_factor as f32);
        let inside = if self.max_scroll() > 0.0 { BAR_GAP } else { 4.0 };
        sb_w > 0.0 && px >= sb_w - inside * scale && px <= sb_w + 4.0 * scale
    }

    fn drag_scroll_bar(&mut self, grab: f32) {
        let top = self.cursor_y - grab;
        self.scroll_y =
            scroll_at_handle(top, self.max_scroll(), self.win_h as f32, self.scale_factor as f32);
        self.request_redraw();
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
        self.delete_confirm = None;
        self.context_menu = None;
        let (dir, initial_file) = resolve_target(Some(target));
        self.dir = dir;
        self.initial_file = initial_file.clone();
        self.files = scan_images(&self.dir, initial_file.as_deref());
        self.start_or_update_watcher();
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
        self.loading = false;
        self.stdin_temp = None;
        self.reset_animation();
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

    fn start_or_update_watcher(&mut self) {
        self.watch_gen = self.watch_gen.wrapping_add(1);
        let initial_name = self
            .initial_file
            .as_deref()
            .and_then(Path::file_name)
            .map(OsStr::to_os_string);
        if let Some(watcher) = &self.dir_watcher {
            watcher.watch(self.dir.clone(), initial_name, self.watch_gen);
        } else {
            let p = self.proxy.clone();
            self.dir_watcher = DirWatcher::new(
                self.dir.clone(),
                initial_name,
                self.watch_gen,
                move |change| p.send_event(UserEvent::DirChanged(change)).is_ok(),
            );
        }
    }

    fn sync_dir(&mut self, change: DirChange) {
        if self.dir_watcher.is_none() || change.generation != self.watch_gen {
            return;
        }
        let new_files = scan_images(&self.dir, self.initial_file.as_deref());
        let new_index_by_path: HashMap<&PathBuf, usize> = new_files
            .iter()
            .enumerate()
            .map(|(i, p)| (p, i))
            .collect();

        let mut modified_new: HashSet<usize> = HashSet::new();
        if change.all_dirty {
            modified_new.extend(0..new_files.len());
        } else {
            for name in &change.modified {
                let path = self.dir.join(name);
                if let Some(&idx) = new_index_by_path.get(&path) {
                    modified_new.insert(idx);
                }
            }
        }

        let list_changed = new_files != self.files;
        if !list_changed && modified_new.is_empty() {
            return;
        }

        let old_selected = self.selected;
        let old_selected_path = old_selected.and_then(|i| self.files.get(i).cloned());
        let index_map: Vec<Option<usize>> = self
            .files
            .iter()
            .map(|p| {
                new_index_by_path
                    .get(p)
                    .copied()
                    .filter(|new_idx| !modified_new.contains(new_idx))
            })
            .collect();

        let new_selected_same = old_selected_path
            .as_ref()
            .and_then(|p| new_index_by_path.get(p).copied());

        if let Some(dlg) = &mut self.delete_confirm {
            if let Some(&new_idx) = new_index_by_path.get(&dlg.path) {
                dlg.index = new_idx;
            } else {
                self.delete_confirm = None;
            }
        }

        self.files = new_files;
        self.session = self.session.wrapping_add(1);
        self.full_queue.clear();
        self.thumb_queue.clear();
        self.full_pending.clear();
        self.thumb_pending.clear();

        remap_map_by_indices(&mut self.full_cache, &index_map);
        remap_deque_by_indices(&mut self.full_order, &index_map);
        remap_map_by_indices(&mut self.thumbs, &index_map);
        remap_deque_by_indices(&mut self.thumb_order, &index_map);
        self.sidebar_gen = self.sidebar_gen.wrapping_add(1);

        match (old_selected, new_selected_same) {
            (Some(old_idx), Some(new_idx)) => {
                self.selected = Some(new_idx);
                if new_idx != old_idx {
                    let delta = (new_idx as isize - old_idx as isize) as f32
                        * self.item_stride_px() as f32;
                    self.scroll_y = (self.scroll_y + delta).clamp(0.0, self.max_scroll());
                } else {
                    self.scroll_y = self.scroll_y.clamp(0.0, self.max_scroll());
                }
                if modified_new.contains(&new_idx) {
                    if self.current_img.is_none() {
                        self.zoom = 1.0;
                        self.pan_x = 0.0;
                        self.pan_y = 0.0;
                    }
                    self.loading = true;
                    self.load_error = None;
                    self.enqueue_full(new_idx, true);
                } else if self.loading {
                    self.enqueue_full(new_idx, true);
                } else {
                    self.preload_neighbors(new_idx);
                }
            }
            (Some(old_idx), None) => {
                self.current_img = None;
                self.reset_animation();
                if self.files.is_empty() {
                    self.selected = None;
                    self.load_error = None;
                    self.loading = false;
                    self.zoom = 1.0;
                    self.pan_x = 0.0;
                    self.pan_y = 0.0;
                    self.scroll_y = 0.0;
                } else {
                    let next_idx = old_idx.min(self.files.len() - 1);
                    self.selected = Some(next_idx);
                    self.scroll_y = self.scroll_y.clamp(0.0, self.max_scroll());
                    self.activate_image(next_idx);
                    self.ensure_selected_visible();
                }
            }
            (None, _) => {
                if !self.files.is_empty() {
                    self.selected = Some(0);
                    self.scroll_y = 0.0;
                    self.activate_image(0);
                    self.ensure_selected_visible();
                }
            }
        }

        self.update_title();
        self.sync_cursor();
        self.request_redraw();
    }

    fn select(&mut self, idx: usize) {
        if idx >= self.files.len() || self.selected == Some(idx) {
            return;
        }
        self.context_menu = None;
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
            self.reset_animation();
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
                // A skipped preload needs a redraw so the sidebar can request a thumbnail.
                changed = true;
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
                self.reset_animation();
                self.preload_neighbors(resp.index);
                changed = true;
            }
            if result.is_err() {
                changed = true;
            }
            if let Ok(img) = &result {
                if !self.thumbs.contains_key(&resp.index)
                    && !self.thumb_pending.contains(&resp.index)
                {
                    let thumb = img.thumb_source().make_thumb(rgb_t(self.theme.bg_thumb_rgb));
                    if self.stdin_temp.is_none()
                        && let Some(p) = self.files.get(resp.index)
                    {
                        save_disk_thumb(p, self.theme.bg_thumb_rgb, &thumb);
                    }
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

    fn sync_cursor(&self) {
        let Some(win) = &self.window else {
            return;
        };
        let icon = if self.delete_confirm.is_some() {
            if self
                .delete_dialog_hover(self.cursor_x, self.cursor_y)
                .is_some()
            {
                CursorIcon::Pointer
            } else {
                CursorIcon::Default
            }
        } else if self.context_menu.is_some() {
            if self
                .context_menu_hover(self.cursor_x, self.cursor_y)
                .is_some()
            {
                CursorIcon::Pointer
            } else {
                CursorIcon::Default
            }
        } else if self.dragging_bar.is_some() {
            CursorIcon::Default
        } else if self.dragging_divider {
            CursorIcon::EwResize
        } else if self.dragging_canvas {
            CursorIcon::Grabbing
        } else {
            let sb_w = self.sidebar_px() as f32;
            if self.on_scroll_bar(self.cursor_x) {
                CursorIcon::Default
            } else if self.on_divider(self.cursor_x) {
                CursorIcon::EwResize
            } else if self.cursor_x > sb_w && self.current_img.is_some() {
                CursorIcon::Grab
            } else if self.sidebar_item_at(self.cursor_x, self.cursor_y).is_some() {
                CursorIcon::Pointer
            } else {
                CursorIcon::Default
            }
        };
        // Every call re-uploads the cursor surface, so skip repeats during plain motion.
        if self.cursor_icon.replace(icon) != icon {
            win.set_cursor(icon);
        }
    }

    fn reset_animation(&mut self) {
        self.anim_frame = 0;
        self.anim_undrawn = false;
        self.anim_next_at = self.current_img.as_ref().and_then(|img| {
            if img.is_animated() {
                Some(Instant::now() + img.frames[0].delay)
            } else {
                None
            }
        });
    }

    fn show_toast(&mut self, msg: impl Into<String>) {
        self.toast = Some((msg.into(), Instant::now() + Duration::from_millis(1600)));
        self.request_redraw();
    }

    fn current_path(&self) -> Option<PathBuf> {
        self.selected.and_then(|i| self.files.get(i).cloned())
    }

    fn reset_view(&mut self) {
        self.zoom = 1.0;
        self.pan_x = 0.0;
        self.pan_y = 0.0;
        self.update_title();
        self.request_redraw();
    }

    fn toggle_sidebar(&mut self) {
        self.show_sidebar = !self.show_sidebar;
        self.saved_state.show_sidebar = self.show_sidebar;
        save_state(&self.saved_state);
        self.dragging_divider = false;
        self.dragging_bar = None;
        self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
        self.request_redraw();
    }

    fn toggle_fullscreen(&mut self) {
        if let Some(win) = &self.window {
            let next = if win.fullscreen().is_some() {
                None
            } else {
                Some(Fullscreen::Borderless(None))
            };
            win.set_fullscreen(next);
        }
    }

    fn copy_to_clipboard(
        &mut self,
        mime: &'static str,
        success: &'static str,
        write: impl FnOnce(&mut std::process::ChildStdin) -> std::io::Result<()> + Send + 'static,
    ) {
        // Key repeat must not queue more encoders holding full-resolution images.
        if self.clipboard_busy {
            return;
        }
        self.clipboard_busy = true;
        let proxy = self.proxy.clone();
        thread::spawn(move || {
            let message = match pipe_to_wl_copy(mime, write) {
                Ok(()) => success,
                Err(_) => "复制失败",
            };
            let _ = proxy.send_event(UserEvent::ClipboardDone(message));
        });
    }

    fn copy_current_image(&mut self) {
        if self.loading {
            self.show_toast("图片加载中");
            return;
        }
        let (Some(path), Some(img)) = (self.current_path(), self.current_img.clone()) else {
            return;
        };
        self.copy_to_clipboard("image/png", "已复制图片", move |out| {
            write_clipboard_png(&path, &img, out)
        });
    }

    fn save_current_as(&mut self) {
        if self.save_dialog.is_some() || self.saving.is_some() {
            return;
        }
        let Some(path) = self.current_path() else {
            return;
        };
        // Images from stdin sit in the runtime directory under a made-up name.
        let suggested = if self.stdin_temp.as_ref().is_some_and(|t| t.0 == path) {
            let dir = std::env::var_os("HOME").map(PathBuf::from).unwrap_or_default();
            dir.join("图片").with_extension(image_extension(&path).unwrap_or_default())
        } else {
            std::path::absolute(&path).unwrap_or_else(|_| path.clone())
        };
        let mut child = match spawn_save_dialog(&suggested) {
            Ok(child) => child,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                self.show_toast("另存为需要 zenity 或 kdialog");
                return;
            }
            Err(_) => {
                self.show_toast("打开保存窗口失败");
                return;
            }
        };
        let mut pipe = child.stdout.take().expect("piped stdout");
        self.save_dialog = Some((child, path));
        let proxy = self.proxy.clone();
        thread::spawn(move || {
            let mut out = Vec::new();
            let chosen = pipe.read_to_end(&mut out).is_ok().then(|| chosen_path(out)).flatten();
            let _ = proxy.send_event(UserEvent::SaveChosen(chosen));
        });
    }

    fn finish_save_dialog(&mut self, chosen: Option<PathBuf>) {
        let Some((mut child, src)) = self.save_dialog.take() else {
            return;
        };
        let accepted = child.wait().is_ok_and(|status| status.success());
        let Some(dest) = chosen.filter(|_| accepted) else {
            return;
        };
        let bg = self.theme.bg_canvas_rgb;
        let proxy = self.proxy.clone();
        self.saving = Some(thread::spawn(move || {
            let message = match save_image_as(&src, &dest, bg) {
                Ok(saved) => format!(
                    "已保存为 {}",
                    saved.file_name().unwrap_or_default().to_string_lossy()
                ),
                Err(e) => format!("保存失败：{e}"),
            };
            let _ = proxy.send_event(UserEvent::SaveDone(message));
        }));
    }

    fn copy_current_path(&mut self) {
        let Some(path) = self.current_path() else {
            return;
        };
        self.copy_to_clipboard("text/plain;charset=utf-8", "已复制文件路径", move |out| {
            out.write_all(path.to_string_lossy().as_bytes())
        });
    }

    fn open_in_sima(&mut self) {
        let Some(path) = self.current_path() else {
            return;
        };
        let Some(sima) = find_sima_binary() else {
            self.show_toast("未找到 sima");
            return;
        };
        match Command::new(sima)
            .arg(&path)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
        {
            Ok(mut child) => {
                // Dropping Child alone leaves a zombie when the editor exits.
                thread::spawn(move || {
                    let _ = child.wait();
                });
                self.show_toast("已用 sima 打开");
            }
            Err(_) => self.show_toast("启动 sima 失败"),
        }
    }

    fn context_menu_layout(&self, menu: ContextMenu) -> ContextMenuLayout {
        let scale = self.scale_factor as f32;
        let bw = self.win_w as i32;
        let bh = self.win_h as i32;
        let pad_x = (6.0 * scale).round() as i32;
        let pad_y = (6.0 * scale).round() as i32;
        let row_h = (32.0 * scale).round() as i32;
        let sep_h = (9.0 * scale).round() as i32;
        let menu_w = (232.0 * scale).round() as i32;

        let is_fullscreen = self
            .window
            .as_ref()
            .and_then(|w| w.fullscreen())
            .is_some();
        let has_file = self.selected.is_some();
        let has_img = self.current_img.is_some();
        let nf = self.fonts.icons == Some(true);
        let pick_icon = |nerd: &'static str, uni: &'static str| if nf { nerd } else { uni };

        enum Entry {
            Item(MenuAction, &'static str, &'static str, &'static str, bool, bool),
            Sep,
        }
        let entries = [
            Entry::Item(
                MenuAction::CopyImage,
                pick_icon("\u{F018F}", "⧉"),
                "复制图片",
                "y",
                false,
                has_img,
            ),
            Entry::Item(
                MenuAction::SaveAs,
                pick_icon("\u{F0193}", "⤓"),
                "另存为",
                "s",
                false,
                has_file,
            ),
            Entry::Item(
                MenuAction::CopyPath,
                pick_icon("\u{F0339}", "⎘"),
                "复制文件路径",
                "c",
                false,
                has_file,
            ),
            Entry::Item(
                MenuAction::OpenSima,
                pick_icon("\u{F03EB}", "✎"),
                "用 sima 标注",
                "e",
                false,
                has_file,
            ),
            Entry::Sep,
            Entry::Item(
                MenuAction::ResetView,
                pick_icon("\u{F0450}", "↺"),
                "复位视图",
                "r",
                false,
                has_img,
            ),
            Entry::Item(
                MenuAction::ToggleSidebar,
                pick_icon("\u{F10AA}", "◧"),
                if self.show_sidebar { "隐藏侧边栏" } else { "显示侧边栏" },
                "b",
                false,
                true,
            ),
            Entry::Item(
                MenuAction::ToggleFullscreen,
                if is_fullscreen {
                    pick_icon("\u{F0294}", "⤢")
                } else {
                    pick_icon("\u{F0293}", "⛶")
                },
                if is_fullscreen { "退出全屏" } else { "全屏" },
                "f",
                false,
                true,
            ),
            Entry::Sep,
            Entry::Item(
                MenuAction::Trash,
                pick_icon("\u{F0A7A}", "✕"),
                "移至回收站",
                "d",
                true,
                has_file,
            ),
        ];

        let content_h: i32 = entries
            .iter()
            .map(|e| match e {
                Entry::Item(..) => row_h,
                Entry::Sep => sep_h,
            })
            .sum();
        let menu_h = content_h + pad_y * 2;
        let margin = (8.0 * scale).round() as i32;
        let max_x = (bw - menu_w - margin).max(margin);
        let max_y = (bh - menu_h - margin).max(margin);
        let bx = (menu.x.round() as i32).clamp(margin, max_x);
        let by = (menu.y.round() as i32).clamp(margin, max_y);
        let box_rect = Rect {
            x: bx,
            y: by,
            w: menu_w,
            h: menu_h,
        };

        let mut rows = Vec::with_capacity(entries.len());
        let mut separators = Vec::new();
        let mut y = by + pad_y;
        for e in entries {
            match e {
                Entry::Item(action, icon, label, shortcut, danger, enabled) => {
                    rows.push(MenuRow {
                        action,
                        icon,
                        label,
                        shortcut,
                        danger,
                        enabled,
                        rect: Rect {
                            x: bx + pad_x,
                            y,
                            w: (menu_w - pad_x * 2).max(20),
                            h: row_h,
                        },
                    });
                    y += row_h;
                }
                Entry::Sep => {
                    separators.push(y + sep_h / 2);
                    y += sep_h;
                }
            }
        }
        ContextMenuLayout {
            box_rect,
            rows,
            separators,
        }
    }

    fn context_menu_hover(&self, px: f32, py: f32) -> Option<MenuAction> {
        let menu = self.context_menu?;
        let layout = self.context_menu_layout(menu);
        layout
            .rows
            .iter()
            .find(|r| r.enabled && r.rect.contains(px, py))
            .map(|r| r.action)
    }

    fn run_menu_action(&mut self, action: MenuAction) {
        self.context_menu = None;
        match action {
            MenuAction::CopyImage => self.copy_current_image(),
            MenuAction::SaveAs => self.save_current_as(),
            MenuAction::CopyPath => self.copy_current_path(),
            MenuAction::OpenSima => self.open_in_sima(),
            MenuAction::ResetView => self.reset_view(),
            MenuAction::ToggleSidebar => self.toggle_sidebar(),
            MenuAction::ToggleFullscreen => self.toggle_fullscreen(),
            MenuAction::Trash => self.prompt_delete(),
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

    fn delete_dialog_layout(&self) -> DeleteDialogLayout {
        let bw = self.win_w as i32;
        let bh = self.win_h as i32;
        let scale = self.scale_factor as f32;
        let pad = (22.0 * scale).round() as i32;
        let title_h = (28.0 * scale).round() as i32;
        let hint_h = (22.0 * scale).round() as i32;
        let btn_h = (36.0 * scale).round() as i32;
        let gap_1 = (10.0 * scale).round() as i32;
        let gap_2 = (20.0 * scale).round() as i32;

        let desired_h = pad + title_h + gap_1 + hint_h + gap_2 + btn_h + pad;
        let min_w = (260.0 * scale).round() as i32;
        let min_h = (130.0 * scale).round() as i32;
        let min_inner_w = (40.0 * scale).round() as i32;
        let min_cancel_w = (56.0 * scale).round() as i32;
        let box_w = (440.0 * scale).round() as i32;
        let box_w = box_w.min((bw - pad * 2).max(min_w)).max(min_w.min(bw));
        let box_h = desired_h.min((bh - pad * 2).max(min_h)).max(min_h.min(bh));
        let bx = (bw - box_w) / 2;
        let by = (bh - box_h) / 2;
        let box_rect = Rect {
            x: bx,
            y: by,
            w: box_w,
            h: box_h,
        };

        let inner_w = (box_w - pad * 2).max(min_inner_w);
        let btn_gap = (10.0 * scale).round() as i32;
        let del_w = (116.0 * scale).round().min((inner_w as f32) * 0.55) as i32;
        let cancel_w = (82.0 * scale)
            .round()
            .min((inner_w - del_w - btn_gap).max(min_cancel_w) as f32)
            as i32;

        let title_rect = Rect {
            x: bx + pad,
            y: by + pad,
            w: inner_w,
            h: title_h,
        };
        let hint_rect = Rect {
            x: bx + pad,
            y: title_rect.y + title_rect.h + gap_1,
            w: inner_w,
            h: hint_h,
        };
        let btn_y = by + box_h - pad - btn_h;
        let btn_delete = Rect {
            x: bx + box_w - pad - del_w,
            y: btn_y,
            w: del_w,
            h: btn_h,
        };
        let btn_cancel = Rect {
            x: btn_delete.x - btn_gap - cancel_w,
            y: btn_y,
            w: cancel_w,
            h: btn_h,
        };

        DeleteDialogLayout {
            box_rect,
            title_rect,
            hint_rect,
            btn_cancel,
            btn_delete,
        }
    }

    fn delete_dialog_hover(&self, px: f32, py: f32) -> Option<bool> {
        let layout = self.delete_dialog_layout();
        if layout.btn_cancel.contains(px, py) {
            Some(false)
        } else if layout.btn_delete.contains(px, py) {
            Some(true)
        } else {
            None
        }
    }

    fn prompt_delete(&mut self) {
        self.context_menu = None;
        let Some(idx) = self.selected else {
            return;
        };
        let Some(path) = self.files.get(idx).cloned() else {
            return;
        };
        if self.stdin_temp.as_ref().is_some_and(|t| t.0 == path) {
            self.context_menu = None;
            self.sync_cursor();
            self.show_toast("标准输入临时图片无法移至回收站");
            return;
        }
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| path.display().to_string());
        self.context_menu = None;
        self.dragging_canvas = false;
        self.dragging_divider = false;
        self.dragging_bar = None;
        self.delete_confirm = Some(DeleteConfirm {
            index: idx,
            path,
            name,
            focus_delete: true,
            error: None,
        });
        self.sync_cursor();
        self.request_redraw();
    }

    fn confirm_delete(&mut self) {
        let Some(dlg) = self.delete_confirm.clone() else {
            return;
        };
        if let Err(err) = move_to_trash(&dlg.path) {
            if let Some(active) = &mut self.delete_confirm {
                active.error = Some(format!("删除失败: {err}"));
            }
            self.request_redraw();
            return;
        }

        self.delete_confirm = None;
        let remove_idx = if self.files.get(dlg.index) == Some(&dlg.path) {
            Some(dlg.index)
        } else {
            self.files.iter().position(|p| p == &dlg.path)
        };
        let Some(idx) = remove_idx else {
            self.sync_cursor();
            self.request_redraw();
            return;
        };

        self.files.remove(idx);
        if self.initial_file.as_ref() == Some(&dlg.path) {
            self.initial_file = None;
        }
        self.session = self.session.wrapping_add(1);
        self.full_queue.clear();
        self.thumb_queue.clear();
        self.full_pending.clear();
        self.thumb_pending.clear();

        remap_map_after_remove(&mut self.full_cache, idx);
        remap_deque_after_remove(&mut self.full_order, idx);
        remap_map_after_remove(&mut self.thumbs, idx);
        remap_deque_after_remove(&mut self.thumb_order, idx);
        self.sidebar_gen = self.sidebar_gen.wrapping_add(1);

        // Never keep displaying a removed image while its replacement loads.
        self.current_img = None;
        self.reset_animation();
        if self.files.is_empty() {
            self.selected = None;
            self.load_error = None;
            self.loading = false;
            self.zoom = 1.0;
            self.pan_x = 0.0;
            self.pan_y = 0.0;
            self.scroll_y = 0.0;
        } else {
            let next_idx = idx.min(self.files.len() - 1);
            self.selected = Some(next_idx);
            self.scroll_y = self.scroll_y.clamp(0.0, self.max_scroll());
            self.activate_image(next_idx);
            self.ensure_selected_visible();
        }
        self.update_title();
        self.sync_cursor();
        self.request_redraw();
    }

    fn render(&mut self) {
        let w = self.win_w;
        let h = self.win_h;
        let bw = w as i32;
        let bh = h as i32;
        let sb_w = self.sidebar_px().min(bw - 1).max(0);
        let scale = self.scale_factor as f32;
        let on_bar = self.dragging_bar.is_some() || self.on_scroll_bar(self.cursor_x);
        let hovered_idx = self
            .sidebar_item_at(self.cursor_x, self.cursor_y)
            .filter(|_| !on_bar);
        let delete_dialog = self.delete_confirm.clone().map(|dlg| {
            let layout = self.delete_dialog_layout();
            let hovered = self.delete_dialog_hover(self.cursor_x, self.cursor_y);
            (dlg, layout, hovered)
        });
        let context_menu = self.context_menu.map(|menu| {
            let layout = self.context_menu_layout(menu);
            let hovered = layout
                .rows
                .iter()
                .find(|r| r.enabled && r.rect.contains(self.cursor_x, self.cursor_y))
                .map(|r| r.action);
            (layout, hovered)
        });
        let toast_text = self
            .toast
            .as_ref()
            .filter(|(_, exp)| Instant::now() < *exp)
            .map(|(msg, _)| msg.clone());

        let max_scroll = self.max_scroll();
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
        if sb_w > 0 {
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
        }
        let canvas = if sb_w > 0 {
            Rect {
                x: sb_w + 1,
                y: 0,
                w: (bw - sb_w - 1).max(0),
                h: bh,
            }
        } else {
            Rect {
                x: 0,
                y: 0,
                w: bw,
                h: bh,
            }
        };
        fill_rect(&mut buffer, bw, bh, canvas, theme.bg_canvas);

        // Sidebar list (offscreen cached so panning/zooming never redraws thumbnails or text)
        let pad = (ITEM_PADDING as f32 * scale).round() as i32;
        let item_h = (ITEM_H as f32 * scale).round() as i32;
        let gap = (ITEM_GAP as f32 * scale).round() as i32;
        let stride = item_h + gap;
        let thumb_h = (THUMB_H as f32 * scale).round() as i32;

        if sb_w > 0 && !self.files.is_empty() {
            let first = ((self.scroll_y - pad as f32) / stride as f32).floor().max(0.0) as usize;
            let visible_count = (bh / stride.max(1)) as usize + 3;
            let last = (first + visible_count).min(self.files.len());
            if !self.loading {
                for idx in first..last {
                    // The full decoder already supplies a thumbnail for this index.
                    if self.stdin_temp.is_none()
                        && !self.full_pending.contains(&idx)
                        && !self.thumbs.contains_key(&idx)
                        && self.thumb_pending.insert(idx)
                    {
                        if let Some(evicted) = self.thumb_queue.push_front_capped(
                            ThumbReq {
                                session: self.session,
                                index: idx,
                                path: self.files[idx].clone(),
                                bg: theme.bg_thumb_rgb,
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
                on_bar,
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
                            theme.bg_sidebar
                        };
                        if bg != theme.bg_sidebar {
                            fill_rounded_rect(&mut self.sidebar_buf, sb_w, bh, card, 10.0 * scale, bg);
                        }
                        let inner_pad = (6.0 * scale).round() as i32;
                        let thumb_box = Rect {
                            x: card.x + inner_pad,
                            y: card.y + inner_pad,
                            w: (card.w - inner_pad * 2).max(4),
                            h: (thumb_h - inner_pad).max(4),
                        };
                        if let Some(Some(thumb)) = self.thumbs.get(&idx) {
                            // Thumbnails below the cache size are the whole image: do not blow icons up.
                            let small = thumb.width.max(thumb.height) < THUMB_MAX_DIM;
                            let dst = fit_rect_centered_i32(thumb_box, thumb.width, thumb.height, !small);
                            blit_scaled_fast(
                                &mut self.sidebar_buf,
                                sb_w,
                                bh,
                                thumb,
                                dst,
                                thumb_box,
                                true,
                            );
                            round_corners(&mut self.sidebar_buf, sb_w, bh, dst, 5.0 * scale, bg);
                        } else {
                            fill_rounded_rect(
                                &mut self.sidebar_buf,
                                sb_w,
                                bh,
                                thumb_box,
                                5.0 * scale,
                                theme.bg_thumb_empty,
                            );
                            if self.thumbs.contains_key(&idx) {
                                self.fonts.draw_text_centered(
                                    &mut self.sidebar_buf,
                                    sb_w,
                                    bh,
                                    thumb_box,
                                    "无法预览",
                                    11.5 * scale,
                                    theme.text_muted,
                                );
                            }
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
                            if is_sel { theme.text_sel } else { theme.text_muted },
                        );
                    }
                }
                if max_scroll > 0.0 {
                    let (top, len) = scroll_handle(self.scroll_y, max_scroll, bh as f32, scale);
                    let bar = Rect {
                        x: sb_w - (5.0 * scale).round() as i32,
                        y: top.round() as i32,
                        w: (3.0 * scale).round().max(2.0) as i32,
                        h: len.round() as i32,
                    };
                    let color = if on_bar { theme.scrollbar_hover } else { theme.scrollbar };
                    fill_rounded_rect(&mut self.sidebar_buf, sb_w, bh, bar, 2.0 * scale, color);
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
            let base = fit_rect_centered_f32(
                fit_bounds,
                base_img.width as f32,
                base_img.height as f32,
                false,
            );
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
            let mip = decoded.frame_for_draw(self.anim_frame, dst.w, dst.h);
            let bilinear = self.zoom < 4.0;
            blit_scaled_fast(&mut buffer, bw, bh, mip, dst, canvas, bilinear);
        } else if let Some(err) = &self.load_error {
            // Decoders append fallback details in parentheses; the first reason is enough here.
            let reason = err.lines().next().unwrap_or_default();
            let reason = reason.split(" (").next().unwrap_or(reason);
            let w = ((520.0 * scale) as i32).min(canvas.w - (32.0 * scale) as i32).max(1);
            let line_h = (26.0 * scale).round() as i32;
            let mut line = Rect {
                x: canvas.x + (canvas.w - w) / 2,
                y: canvas.y + canvas.h / 2 - line_h,
                w,
                h: line_h,
            };
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                line,
                "无法打开这张图片",
                15.0 * scale,
                theme.text_normal,
            );
            line.y += line_h;
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                line,
                reason,
                12.5 * scale,
                theme.text_muted,
            );
        } else if self.loading {
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                canvas,
                "加载中…",
                14.0 * scale,
                theme.text_muted,
            );
        } else if self.files.is_empty() {
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                canvas,
                "目录中没有图片",
                14.0 * scale,
                theme.text_muted,
            );
        }

        if let Some((dlg, layout, hovered)) = delete_dialog {
            darken_buf(&mut buffer, 118);
            let card_r = 16.0 * scale;
            let btn_r = 10.0 * scale;
            let shadow_spread = 22.0 * scale;

            draw_rounded_shadow(&mut buffer, bw, bh, layout.box_rect, card_r, shadow_spread, 0.36);
            fill_rounded_rect(&mut buffer, bw, bh, layout.box_rect, card_r, theme.bg_dialog);
            stroke_rounded_rect(&mut buffer, bw, bh, layout.box_rect, card_r, 1.0 * scale, theme.border_dialog);

            let short_name = truncate_middle(&dlg.name, 22);
            let title = format!("将“{short_name}”移至回收站？");
            self.fonts.draw_text_left(
                &mut buffer,
                bw,
                bh,
                layout.title_rect,
                &title,
                15.5 * scale,
                theme.text_dialog,
            );

            let (hint_text, hint_color) = match &dlg.error {
                Some(err) => (err.as_str(), theme.text_err),
                None => ("可以在回收站中恢复。", theme.text_dialog_muted),
            };
            self.fonts.draw_text_left(
                &mut buffer,
                bw,
                bh,
                layout.hint_rect,
                hint_text,
                13.5 * scale,
                hint_color,
            );

            let cancel_focused = !dlg.focus_delete;
            let cancel_hover = hovered == Some(false);
            let cancel_bg = if cancel_hover || cancel_focused {
                theme.bg_dialog_btn_hover
            } else {
                theme.bg_dialog_btn
            };
            fill_rounded_rect(&mut buffer, bw, bh, layout.btn_cancel, btn_r, cancel_bg);
            if cancel_focused {
                stroke_rounded_rect(
                    &mut buffer,
                    bw,
                    bh,
                    layout.btn_cancel,
                    btn_r,
                    1.5 * scale,
                    theme.border_sel,
                );
            }
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                layout.btn_cancel,
                "取消",
                13.5 * scale,
                theme.text_dialog,
            );

            let delete_focused = dlg.focus_delete;
            let delete_hover = hovered == Some(true);
            let delete_bg = if delete_hover || delete_focused {
                theme.bg_danger_hover
            } else {
                theme.bg_danger
            };
            fill_rounded_rect(&mut buffer, bw, bh, layout.btn_delete, btn_r, delete_bg);
            if delete_focused {
                stroke_rounded_rect(
                    &mut buffer,
                    bw,
                    bh,
                    layout.btn_delete,
                    btn_r,
                    1.5 * scale,
                    theme.border_err,
                );
            }
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                layout.btn_delete,
                "移至回收站",
                13.5 * scale,
                theme.text_err,
            );
        }

        if let Some((layout, hovered)) = context_menu {
            let menu_r = 11.0 * scale;
            let row_r = 7.0 * scale;
            draw_rounded_shadow(
                &mut buffer,
                bw,
                bh,
                layout.box_rect,
                menu_r,
                16.0 * scale,
                0.32,
            );
            fill_rounded_rect(&mut buffer, bw, bh, layout.box_rect, menu_r, theme.bg_dialog);
            stroke_rounded_rect(
                &mut buffer,
                bw,
                bh,
                layout.box_rect,
                menu_r,
                1.0 * scale,
                theme.border_dialog,
            );
            for sep_y in layout.separators {
                fill_rect(
                    &mut buffer,
                    bw,
                    bh,
                    Rect {
                        x: layout.box_rect.x + (10.0 * scale).round() as i32,
                        y: sep_y,
                        w: (layout.box_rect.w - (20.0 * scale).round() as i32).max(1),
                        h: 1,
                    },
                    theme.border_dialog,
                );
            }
            let text_pad = (10.0 * scale).round() as i32;
            let icon_w = (18.0 * scale).round() as i32;
            let icon_gap = (8.0 * scale).round() as i32;
            for row in &layout.rows {
                let is_hover = row.enabled && hovered == Some(row.action);
                if is_hover {
                    let bg = if row.danger {
                        theme.bg_danger_hover
                    } else {
                        theme.bg_dialog_btn_hover
                    };
                    fill_rounded_rect(&mut buffer, bw, bh, row.rect, row_r, bg);
                }
                let icon_rect = Rect {
                    x: row.rect.x + text_pad,
                    y: row.rect.y,
                    w: icon_w,
                    h: row.rect.h,
                };
                let label_rect = Rect {
                    x: row.rect.x + text_pad + icon_w + icon_gap,
                    y: row.rect.y,
                    w: (row.rect.w - text_pad * 2 - icon_w - icon_gap).max(10),
                    h: row.rect.h,
                };
                let label_color = if !row.enabled {
                    theme.text_dialog_disabled
                } else if row.danger {
                    theme.text_err
                } else {
                    theme.text_dialog
                };
                let icon_color = if !row.enabled {
                    theme.text_dialog_disabled
                } else if row.danger {
                    theme.text_err
                } else if is_hover {
                    theme.text_dialog
                } else {
                    theme.text_dialog_muted
                };
                self.fonts.draw_text_centered(
                    &mut buffer,
                    bw,
                    bh,
                    icon_rect,
                    row.icon,
                    14.5 * scale,
                    icon_color,
                );
                self.fonts.draw_text_left(
                    &mut buffer,
                    bw,
                    bh,
                    label_rect,
                    row.label,
                    13.5 * scale,
                    label_color,
                );
                if !row.shortcut.is_empty() {
                    self.fonts.draw_text_right(
                        &mut buffer,
                        bw,
                        bh,
                        label_rect,
                        row.shortcut,
                        12.0 * scale,
                        if row.enabled { theme.text_dialog_muted } else { theme.text_dialog_disabled },
                    );
                }
            }
        }

        if let Some(msg) = toast_text {
            let toast_h = (34.0 * scale).round() as i32;
            let text_w = self.fonts.measure_text(&msg, 13.5 * scale);
            let desired_w = (text_w + 34.0 * scale).ceil() as i32;
            let min_toast_w = (96.0 * scale).round() as i32;
            let toast_margin = (24.0 * scale).round() as i32;
            let max_toast_w = (canvas.w - toast_margin)
                .max(min_toast_w)
                .min(canvas.w.max(1));
            let toast_w = desired_w.clamp(min_toast_w.min(max_toast_w), max_toast_w);
            let toast_rect = Rect {
                x: canvas.x + (canvas.w - toast_w) / 2,
                y: (bh - toast_h - (22.0 * scale).round() as i32).max(8),
                w: toast_w,
                h: toast_h,
            };
            let r = toast_h as f32 * 0.5;
            draw_rounded_shadow(&mut buffer, bw, bh, toast_rect, r, 12.0 * scale, 0.28);
            fill_rounded_rect(&mut buffer, bw, bh, toast_rect, r, theme.bg_dialog);
            stroke_rounded_rect(
                &mut buffer,
                bw,
                bh,
                toast_rect,
                r,
                1.0 * scale,
                theme.border_dialog,
            );
            self.fonts.draw_text_centered(
                &mut buffer,
                bw,
                bh,
                toast_rect,
                &msg,
                13.5 * scale,
                theme.text_dialog,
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

    fn user_event(&mut self, _event_loop: &ActiveEventLoop, event: UserEvent) {
        match event {
            UserEvent::WorkerReady => {
                if self.poll_workers() {
                    self.request_redraw();
                }
            }
            UserEvent::ClipboardDone(message) => {
                self.clipboard_busy = false;
                self.show_toast(message);
            }
            UserEvent::SaveChosen(chosen) => self.finish_save_dialog(chosen),
            UserEvent::SaveDone(message) => {
                self.saving = None;
                self.show_toast(message);
            }
            UserEvent::DirChanged(change) => self.sync_dir(change),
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
                self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
                self.scroll_y = self.scroll_y.clamp(0.0, self.max_scroll());
                self.request_redraw();
            }
            WindowEvent::Resized(new_size) => {
                self.win_w = new_size.width;
                self.win_h = new_size.height;
                self.context_menu = None;
                if let Some(win) = &self.window {
                    if !win.is_maximized()
                        && win.fullscreen().is_none()
                        && new_size.width > 0
                        && new_size.height > 0
                    {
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
            WindowEvent::ModifiersChanged(mods) => {
                self.modifiers = mods.state();
            }
            WindowEvent::Focused(false) => {
                self.modifiers = ModifiersState::empty();
                if self.context_menu.take().is_some() {
                    self.sync_cursor();
                    self.request_redraw();
                }
            }
            WindowEvent::Focused(true) => {
                let mtime = gtk_css_mtime();
                if mtime != self.theme_mtime {
                    self.theme_mtime = mtime;
                    let old_canvas = self.theme.bg_canvas_rgb;
                    let old_card = self.theme.bg_thumb_rgb;
                    self.theme = Theme::load_gtk();
                    if self.theme.bg_canvas_rgb != old_canvas
                        || self.theme.bg_thumb_rgb != old_card
                    {
                        self.session = self.session.wrapping_add(1);
                        self.full_queue.clear();
                        self.thumb_queue.clear();
                        self.full_cache.clear();
                        self.full_order.clear();
                        self.full_pending.clear();
                        self.thumbs.clear();
                        self.thumb_order.clear();
                        self.thumb_pending.clear();
                        if let Some(idx) = self.selected {
                            self.activate_image(idx);
                        }
                    }
                    self.sidebar_gen = self.sidebar_gen.wrapping_add(1);
                    self.request_redraw();
                }
            }
            WindowEvent::CursorLeft { .. } => {
                // Nothing stays lit once the pointer is elsewhere.
                let lit = if self.delete_confirm.is_some() {
                    self.delete_dialog_hover(self.cursor_x, self.cursor_y).is_some()
                } else if self.context_menu.is_some() {
                    self.context_menu_hover(self.cursor_x, self.cursor_y).is_some()
                } else {
                    self.sidebar_item_at(self.cursor_x, self.cursor_y).is_some()
                        || self.on_scroll_bar(self.cursor_x)
                };
                (self.cursor_x, self.cursor_y) = (-1.0, -1.0);
                if lit {
                    self.request_redraw();
                }
            }
            WindowEvent::CursorMoved { position, .. } => {
                if self.delete_confirm.is_some() {
                    let prev_hover = self.delete_dialog_hover(self.cursor_x, self.cursor_y);
                    self.cursor_x = position.x as f32;
                    self.cursor_y = position.y as f32;
                    let cur_hover = self.delete_dialog_hover(self.cursor_x, self.cursor_y);
                    self.sync_cursor();
                    if cur_hover != prev_hover {
                        self.request_redraw();
                    }
                    return;
                }
                if self.context_menu.is_some() {
                    let prev_hover = self.context_menu_hover(self.cursor_x, self.cursor_y);
                    self.cursor_x = position.x as f32;
                    self.cursor_y = position.y as f32;
                    let cur_hover = self.context_menu_hover(self.cursor_x, self.cursor_y);
                    self.sync_cursor();
                    if cur_hover != prev_hover {
                        self.request_redraw();
                    }
                    return;
                }
                let prev_hover = self.sidebar_item_at(self.cursor_x, self.cursor_y);
                let prev_on_bar = self.on_scroll_bar(self.cursor_x);
                self.cursor_x = position.x as f32;
                self.cursor_y = position.y as f32;

                if let Some(grab) = self.dragging_bar {
                    self.drag_scroll_bar(grab);
                    return;
                }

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

                self.sync_cursor();
                if self.sidebar_item_at(self.cursor_x, self.cursor_y) != prev_hover
                    || self.on_scroll_bar(self.cursor_x) != prev_on_bar
                {
                    self.request_redraw();
                }
            }
            WindowEvent::MouseInput {
                state: ElementState::Pressed,
                button: MouseButton::Right,
                ..
            } => {
                if self.delete_confirm.is_some() {
                    return;
                }
                if let Some(idx) = self.sidebar_item_at(self.cursor_x, self.cursor_y) {
                    self.select(idx);
                }
                self.dragging_bar = None;
                self.fonts.ensure_icons();
                self.context_menu = Some(ContextMenu {
                    x: self.cursor_x,
                    y: self.cursor_y,
                });
                self.sync_cursor();
                self.request_redraw();
            }
            WindowEvent::MouseInput {
                state,
                button: MouseButton::Left,
                ..
            } => {
                if self.delete_confirm.is_some() {
                    if state == ElementState::Pressed {
                        let layout = self.delete_dialog_layout();
                        if layout.btn_delete.contains(self.cursor_x, self.cursor_y) {
                            self.confirm_delete();
                        } else if layout.btn_cancel.contains(self.cursor_x, self.cursor_y)
                            || !layout.box_rect.contains(self.cursor_x, self.cursor_y)
                        {
                            self.delete_confirm = None;
                            self.sync_cursor();
                            self.request_redraw();
                        }
                    }
                    return;
                }
                if self.context_menu.is_some() {
                    if state == ElementState::Pressed {
                        if let Some(action) = self.context_menu_hover(self.cursor_x, self.cursor_y) {
                            self.run_menu_action(action);
                        } else {
                            self.context_menu = None;
                            self.sync_cursor();
                            self.request_redraw();
                        }
                    }
                    return;
                }
                let sb_w = self.sidebar_px() as f32;
                match state {
                    ElementState::Pressed => {
                        if self.on_scroll_bar(self.cursor_x) {
                            let (top, len) = scroll_handle(
                                self.scroll_y,
                                self.max_scroll(),
                                self.win_h as f32,
                                self.scale_factor as f32,
                            );
                            // Beside the handle, its middle comes to the pointer.
                            let on = self.cursor_y - top;
                            let grab = if (0.0..=len).contains(&on) { on } else { len / 2.0 };
                            self.dragging_bar = Some(grab);
                            self.drag_scroll_bar(grab);
                        } else if self.on_divider(self.cursor_x) {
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
                                self.sync_cursor();
                            }
                        }
                    }
                    ElementState::Released => {
                        if self.dragging_divider {
                            save_state(&self.saved_state);
                        }
                        self.dragging_divider = false;
                        self.dragging_canvas = false;
                        if self.dragging_bar.take().is_some() {
                            self.request_redraw();
                        }
                        self.sync_cursor();
                    }
                }
            }
            WindowEvent::MouseWheel { delta, .. } => {
                if self.delete_confirm.is_some() {
                    return;
                }
                if self.context_menu.take().is_some() {
                    self.request_redraw();
                }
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
                if self.delete_confirm.is_some() {
                    if event.repeat {
                        return;
                    }
                    match event.logical_key {
                        Key::Named(NamedKey::Escape) => {
                            self.delete_confirm = None;
                            self.sync_cursor();
                            self.request_redraw();
                        }
                        Key::Character(ref s)
                            if s.eq_ignore_ascii_case("n") || s.eq_ignore_ascii_case("q") =>
                        {
                            self.delete_confirm = None;
                            self.sync_cursor();
                            self.request_redraw();
                        }
                        Key::Named(
                            NamedKey::ArrowLeft | NamedKey::ArrowRight | NamedKey::Tab,
                        ) => {
                            if let Some(dlg) = &mut self.delete_confirm {
                                dlg.focus_delete = !dlg.focus_delete;
                            }
                            self.request_redraw();
                        }
                        Key::Character(ref s)
                            if s.eq_ignore_ascii_case("h") || s.eq_ignore_ascii_case("l") =>
                        {
                            if let Some(dlg) = &mut self.delete_confirm {
                                dlg.focus_delete = !dlg.focus_delete;
                            }
                            self.request_redraw();
                        }
                        Key::Character(ref s) if s.eq_ignore_ascii_case("y") => {
                            self.confirm_delete();
                        }
                        Key::Named(NamedKey::Enter | NamedKey::Space) => {
                            let do_delete = self
                                .delete_confirm
                                .as_ref()
                                .map(|d| d.focus_delete)
                                .unwrap_or(false);
                            if do_delete {
                                self.confirm_delete();
                            } else {
                                self.delete_confirm = None;
                                self.sync_cursor();
                                self.request_redraw();
                            }
                        }
                        _ => {}
                    }
                    return;
                }
                let no_mods = !self.modifiers.control_key()
                    && !self.modifiers.alt_key()
                    && !self.modifiers.super_key();
                // A held key should browse, not launch editors or clipboard helpers 25 times a second.
                let browses = match &event.logical_key {
                    Key::Named(
                        NamedKey::ArrowUp
                        | NamedKey::ArrowDown
                        | NamedKey::ArrowLeft
                        | NamedKey::ArrowRight,
                    ) => true,
                    Key::Character(s) => {
                        s.eq_ignore_ascii_case("j") || s.eq_ignore_ascii_case("k")
                    }
                    _ => false,
                };
                if event.repeat && !browses {
                    return;
                }
                match event.logical_key {
                    Key::Named(NamedKey::Escape) => {
                        if self.context_menu.take().is_some() {
                            self.sync_cursor();
                            self.request_redraw();
                            return;
                        }
                        save_state(&self.saved_state);
                        event_loop.exit();
                    }
                    Key::Character(ref s) if s.eq_ignore_ascii_case("q") => {
                        save_state(&self.saved_state);
                        event_loop.exit();
                    }
                    Key::Character(ref s)
                        if self.modifiers.control_key() && s.eq_ignore_ascii_case("c") =>
                    {
                        self.context_menu = None;
                        self.copy_current_image();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("y") => {
                        self.context_menu = None;
                        self.copy_current_image();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("s") => {
                        self.context_menu = None;
                        self.save_current_as();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("c") => {
                        self.context_menu = None;
                        self.copy_current_path();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("e") => {
                        self.context_menu = None;
                        self.open_in_sima();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("b") => {
                        self.context_menu = None;
                        self.toggle_sidebar();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("f") => {
                        self.context_menu = None;
                        self.toggle_fullscreen();
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("r") => {
                        self.context_menu = None;
                        self.reset_view();
                    }
                    Key::Named(NamedKey::ArrowDown | NamedKey::ArrowRight) => {
                        self.context_menu = None;
                        if !self.files.is_empty() {
                            let idx = self.selected.map(|i| (i + 1) % self.files.len()).unwrap_or(0);
                            self.select(idx);
                        }
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("j") => {
                        self.context_menu = None;
                        if !self.files.is_empty() {
                            let idx = self.selected.map(|i| (i + 1) % self.files.len()).unwrap_or(0);
                            self.select(idx);
                        }
                    }
                    Key::Named(NamedKey::ArrowUp | NamedKey::ArrowLeft) => {
                        self.context_menu = None;
                        if !self.files.is_empty() {
                            let len = self.files.len();
                            let idx = self
                                .selected
                                .map(|i| (i + len - 1) % len)
                                .unwrap_or(len - 1);
                            self.select(idx);
                        }
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("k") => {
                        self.context_menu = None;
                        if !self.files.is_empty() {
                            let len = self.files.len();
                            let idx = self
                                .selected
                                .map(|i| (i + len - 1) % len)
                                .unwrap_or(len - 1);
                            self.select(idx);
                        }
                    }
                    Key::Character(ref s) if no_mods && s.eq_ignore_ascii_case("d") => {
                        self.prompt_delete();
                    }
                    Key::Named(NamedKey::Delete) => {
                        self.prompt_delete();
                    }
                    _ => {}
                }
            }
            WindowEvent::RedrawRequested => {
                self.anim_undrawn = false;
                self.poll_workers();
                self.render();
            }
            _ => {}
        }
    }

    fn about_to_wait(&mut self, event_loop: &ActiveEventLoop) {
        let now = Instant::now();
        let mut wake_at: Option<Instant> = None;
        let mut need_redraw = false;

        if let Some((_, exp)) = self.toast {
            if now >= exp {
                self.toast = None;
                need_redraw = true;
            } else {
                wake_at = Some(exp);
            }
        }

        if let Some(img) = self
            .current_img
            .as_ref()
            .filter(|i| !self.loading && i.is_animated())
        {
            let mut next_at = self
                .anim_next_at
                .unwrap_or_else(|| now + img.frames[0].delay);
            if !self.anim_undrawn && now >= next_at {
                self.anim_undrawn = true;
                let mut steps = 0;
                while now >= next_at && steps < img.frames.len() {
                    self.anim_frame = (self.anim_frame + 1) % img.frames.len();
                    next_at += img.frames[self.anim_frame].delay;
                    need_redraw = true;
                    steps += 1;
                }
                if now >= next_at {
                    next_at = now + img.frames[self.anim_frame].delay;
                }
            }
            self.anim_next_at = Some(next_at);
            if !self.anim_undrawn {
                wake_at = Some(wake_at.map_or(next_at, |w| w.min(next_at)));
            }
        } else {
            self.anim_next_at = None;
        }

        if need_redraw {
            self.request_redraw();
        }
        if let Some(t) = wake_at {
            event_loop.set_control_flow(ControlFlow::WaitUntil(t));
        } else {
            event_loop.set_control_flow(ControlFlow::Wait);
        }
    }
}

fn write_clipboard_png(
    path: &Path,
    decoded: &DecodedImage,
    out: &mut impl Write,
) -> std::io::Result<()> {
    // Preserve the original PNG (including transparency) without buffering a second copy.
    if let Ok(file) = File::open(path) {
        let mut input = BufReader::new(file);
        if input.fill_buf()?.starts_with(b"\x89PNG\r\n\x1a\n") && !has_png_actl_chunk(&mut input) {
            input.rewind()?;
            std::io::copy(&mut input, out)?;
            return Ok(());
        }
    }
    let buf = decoded.base();
    let mut rgb_bytes = Vec::with_capacity(buf.pixels.len() * 3);
    for &px in &buf.pixels {
        rgb_bytes.push(((px >> 16) & 0xFF) as u8);
        rgb_bytes.push(((px >> 8) & 0xFF) as u8);
        rgb_bytes.push((px & 0xFF) as u8);
    }
    let enc = image::codecs::png::PngEncoder::new(out);
    image::ImageEncoder::write_image(
        enc,
        &rgb_bytes,
        buf.width,
        buf.height,
        image::ExtendedColorType::Rgb8,
    )
    .map_err(std::io::Error::other)
}

fn pipe_to_wl_copy(
    mime: &str,
    write: impl FnOnce(&mut std::process::ChildStdin) -> std::io::Result<()>,
) -> std::io::Result<()> {
    let mut child = Command::new("wl-copy")
        .arg("--type")
        .arg(mime)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    // Close the pipe and reap wl-copy even on a broken pipe or encoding error.
    let written = write(child.stdin.as_mut().expect("piped stdin"));
    let status = child.wait()?;
    written?;
    if !status.success() {
        return Err(std::io::Error::other(status.to_string()));
    }
    Ok(())
}

fn is_executable_file(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    std::fs::metadata(path)
        .map(|m| m.is_file() && (m.permissions().mode() & 0o111) != 0)
        .unwrap_or(false)
}

fn find_sima_binary() -> Option<PathBuf> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let cand = dir.join("sima");
            if is_executable_file(&cand) {
                return Some(cand);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let cand = PathBuf::from(home).join(".local/bin/sima");
        if is_executable_file(&cand) {
            return Some(cand);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let cand = dir.join("sima");
            if is_executable_file(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

const ICON_PROBE: char = '\u{F018F}';

fn find_icon_font() -> Option<LoadedFont> {
    let pattern = format!(":charset={:x}", ICON_PROBE as u32);
    let out = Command::new("fc-match")
        .args(["-f", "%{index}\t%{file}", &pattern])
        .output()
        .ok()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let (index, path) = text.split_once('\t')?;
    // fc-match always answers, even when no font covers the character.
    LoadedFont::load(path, index.parse().ok()?)
        .filter(|lf| lf.font_ref().is_some_and(|f| f.glyph_id(ICON_PROBE).0 != 0))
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

fn darken_buf(buf: &mut [u32], weight: u32) {
    for px in buf.iter_mut() {
        *px = lerp_px(*px, 0, weight);
    }
}

fn truncate_middle(s: &str, max_chars: usize) -> String {
    let chars: Vec<char> = s.chars().collect();
    if chars.len() <= max_chars || max_chars < 5 {
        return s.to_string();
    }
    let keep = max_chars - 1;
    let head = keep.div_ceil(2);
    let tail = keep - head;
    let mut out: String = chars[..head].iter().collect();
    out.push('…');
    out.extend(&chars[chars.len() - tail..]);
    out
}

fn rounded_rect_sdf(px: f32, py: f32, r: Rect, radius: f32) -> f32 {
    let cx = r.x as f32 + r.w as f32 * 0.5;
    let cy = r.y as f32 + r.h as f32 * 0.5;
    let hx = r.w as f32 * 0.5 - radius;
    let hy = r.h as f32 * 0.5 - radius;
    let qx = (px - cx).abs() - hx;
    let qy = (py - cy).abs() - hy;
    let ox = qx.max(0.0);
    let oy = qy.max(0.0);
    (ox * ox + oy * oy).sqrt() + qx.max(qy).min(0.0) - radius
}

fn blend_px(dst: u32, src: u32, alpha: f32) -> u32 {
    let w = (alpha.clamp(0.0, 1.0) * 256.0).round() as u32;
    if w == 0 {
        dst
    } else if w >= 256 {
        src
    } else {
        lerp_px(dst, src, w)
    }
}

fn fill_rounded_rect(buf: &mut [u32], bw: i32, bh: i32, r: Rect, radius: f32, color: u32) {
    let rad = radius.min(r.w as f32 * 0.5).min(r.h as f32 * 0.5).max(0.0);
    let x0 = r.x.max(0);
    let y0 = r.y.max(0);
    let x1 = (r.x + r.w).min(bw);
    let y1 = (r.y + r.h).min(bh);
    if x0 >= x1 || y0 >= y1 {
        return;
    }
    let cr = rad.ceil() as i32 + 1;
    for y in y0..y1 {
        let in_corner_y = y < r.y + cr || y >= r.y + r.h - cr;
        let row_off = (y * bw) as usize;
        if !in_corner_y {
            buf[row_off + x0 as usize..row_off + x1 as usize].fill(color);
            continue;
        }
        let py = y as f32 + 0.5;
        for x in x0..x1 {
            if x >= r.x + cr && x < r.x + r.w - cr {
                buf[row_off + x as usize] = color;
                continue;
            }
            let d = rounded_rect_sdf(x as f32 + 0.5, py, r, rad);
            let a = (0.5 - d).clamp(0.0, 1.0);
            if a > 0.0 {
                buf[row_off + x as usize] = blend_px(buf[row_off + x as usize], color, a);
            }
        }
    }
}

/// Paint everything outside the rounded shape back to `bg`, touching only the corners.
fn round_corners(buf: &mut [u32], bw: i32, bh: i32, r: Rect, radius: f32, bg: u32) {
    let rad = radius.min(r.w as f32 * 0.5).min(r.h as f32 * 0.5).max(0.0);
    let cr = rad.ceil() as i32;
    for y in (r.y..r.y + cr).chain(r.y + r.h - cr..r.y + r.h) {
        for x in (r.x..r.x + cr).chain(r.x + r.w - cr..r.x + r.w) {
            if x < 0 || y < 0 || x >= bw || y >= bh {
                continue;
            }
            let d = rounded_rect_sdf(x as f32 + 0.5, y as f32 + 0.5, r, rad);
            let px = &mut buf[(y * bw + x) as usize];
            *px = blend_px(*px, bg, (d + 0.5).clamp(0.0, 1.0));
        }
    }
}

fn stroke_rounded_rect(
    buf: &mut [u32],
    bw: i32,
    bh: i32,
    r: Rect,
    radius: f32,
    thickness: f32,
    color: u32,
) {
    let rad = radius.min(r.w as f32 * 0.5).min(r.h as f32 * 0.5).max(0.0);
    let t = thickness.max(1.0);
    let pad = t.ceil() as i32 + 1;
    let x0 = (r.x - pad).max(0);
    let y0 = (r.y - pad).max(0);
    let x1 = (r.x + r.w + pad).min(bw);
    let y1 = (r.y + r.h + pad).min(bh);
    if x0 >= x1 || y0 >= y1 {
        return;
    }
    let inner_x0 = r.x + rad.ceil() as i32 + pad;
    let inner_x1 = r.x + r.w - rad.ceil() as i32 - pad;
    let inner_y0 = r.y + rad.ceil() as i32 + pad;
    let inner_y1 = r.y + r.h - rad.ceil() as i32 - pad;
    for y in y0..y1 {
        let py = y as f32 + 0.5;
        let row_off = (y * bw) as usize;
        for x in x0..x1 {
            if y >= inner_y0 && y < inner_y1 && x >= inner_x0 && x < inner_x1 {
                continue;
            }
            let d = rounded_rect_sdf(x as f32 + 0.5, py, r, rad);
            let outer = (0.5 - d).clamp(0.0, 1.0);
            let inner = (0.5 - (d + t)).clamp(0.0, 1.0);
            let a = (outer - inner).clamp(0.0, 1.0);
            if a > 0.0 {
                buf[row_off + x as usize] = blend_px(buf[row_off + x as usize], color, a);
            }
        }
    }
}

fn draw_rounded_shadow(
    buf: &mut [u32],
    bw: i32,
    bh: i32,
    r: Rect,
    radius: f32,
    spread: f32,
    max_alpha: f32,
) {
    let sp = spread.max(1.0);
    let pad = sp.ceil() as i32;
    let y_off = (sp * 0.25).round() as i32;
    let sr = Rect {
        x: r.x,
        y: r.y + y_off,
        w: r.w,
        h: r.h,
    };
    let rad = radius.min(sr.w as f32 * 0.5).min(sr.h as f32 * 0.5).max(0.0);
    let x0 = (sr.x - pad).max(0);
    let y0 = (sr.y - pad).max(0);
    let x1 = (sr.x + sr.w + pad).min(bw);
    let y1 = (sr.y + sr.h + pad).min(bh);
    if x0 >= x1 || y0 >= y1 {
        return;
    }
    for y in y0..y1 {
        let py = y as f32 + 0.5;
        let row_off = (y * bw) as usize;
        for x in x0..x1 {
            // Skip interior of the card itself (will be painted over immediately)
            if x >= r.x + 2 && x < r.x + r.w - 2 && y >= r.y + 2 && y < r.y + r.h - 2 {
                continue;
            }
            let d = rounded_rect_sdf(x as f32 + 0.5, py, sr, rad);
            if d >= sp {
                continue;
            }
            let t = (1.0 - (d.max(0.0) / sp)).clamp(0.0, 1.0);
            let a = t * t * max_alpha;
            if a > 0.002 {
                buf[row_off + x as usize] = blend_px(buf[row_off + x as usize], 0, a);
            }
        }
    }
}

fn remap_map_after_remove<V>(map: &mut HashMap<usize, V>, removed: usize) {
    let old = std::mem::take(map);
    for (k, v) in old {
        if k < removed {
            map.insert(k, v);
        } else if k > removed {
            map.insert(k - 1, v);
        }
    }
}

fn remap_deque_after_remove(deque: &mut VecDeque<usize>, removed: usize) {
    let old = std::mem::take(deque);
    for k in old {
        if k < removed {
            deque.push_back(k);
        } else if k > removed {
            deque.push_back(k - 1);
        }
    }
}

fn remap_map_by_indices<V>(map: &mut HashMap<usize, V>, index_map: &[Option<usize>]) {
    let old = std::mem::take(map);
    for (k, v) in old {
        if let Some(Some(new_k)) = index_map.get(k) {
            map.insert(*new_k, v);
        }
    }
}

fn remap_deque_by_indices(deque: &mut VecDeque<usize>, index_map: &[Option<usize>]) {
    let old = std::mem::take(deque);
    for k in old {
        if let Some(Some(new_k)) = index_map.get(k) {
            deque.push_back(*new_k);
        }
    }
}

const DIR_WATCH_DEBOUNCE: Duration = Duration::from_millis(80);
const DIR_WATCH_MAX_DELAY: Duration = Duration::from_millis(250);

const IN_CLOEXEC: c_int = 0o2000000;
const IN_NONBLOCK: c_int = 0o4000;
const EFD_CLOEXEC: c_int = 0o2000000;
const EFD_NONBLOCK: c_int = 0o4000;
const POLLIN: i16 = 0x0001;

const IN_CLOSE_WRITE: u32 = 0x0000_0008;
const IN_MOVED_FROM: u32 = 0x0000_0040;
const IN_MOVED_TO: u32 = 0x0000_0080;
const IN_CREATE: u32 = 0x0000_0100;
const IN_DELETE: u32 = 0x0000_0200;
const IN_DELETE_SELF: u32 = 0x0000_0400;
const IN_MOVE_SELF: u32 = 0x0000_0800;
const IN_Q_OVERFLOW: u32 = 0x0000_4000;
const IN_IGNORED: u32 = 0x0000_8000;
const IN_ONLYDIR: u32 = 0x0100_0000;
const IN_ISDIR: u32 = 0x4000_0000;
const DIR_WATCH_MASK: u32 = IN_CLOSE_WRITE
    | IN_MOVED_TO
    | IN_MOVED_FROM
    | IN_CREATE
    | IN_DELETE
    | IN_DELETE_SELF
    | IN_MOVE_SELF
    | IN_ONLYDIR;

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: i16,
    revents: i16,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct InotifyEvent {
    wd: c_int,
    mask: u32,
    cookie: u32,
    len: u32,
}

unsafe extern "C" {
    fn inotify_init1(flags: c_int) -> c_int;
    fn inotify_add_watch(fd: c_int, pathname: *const c_char, mask: u32) -> c_int;
    fn inotify_rm_watch(fd: c_int, wd: c_int) -> c_int;
    fn eventfd(initval: u32, flags: c_int) -> c_int;
    fn poll(fds: *mut PollFd, nfds: c_ulong, timeout: c_int) -> c_int;
    fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
    fn close(fd: c_int) -> c_int;
}

enum WatcherCmd {
    Watch {
        dir: PathBuf,
        initial_name: Option<OsString>,
        generation: u64,
    },
    Stop,
}

struct PendingDirChange {
    first_at: Instant,
    last_at: Instant,
    modified: HashSet<OsString>,
    all_dirty: bool,
}

struct DirWatcher {
    cmd: Arc<Mutex<Option<WatcherCmd>>>,
    wake_fd: c_int,
    thread: Option<thread::JoinHandle<()>>,
}

fn is_watchable_name(name: &OsStr, initial_name: Option<&OsStr>) -> bool {
    use std::os::unix::ffi::OsStrExt;
    if name.as_bytes().starts_with(b".simv-") {
        return false;
    }
    is_supported_image(Path::new(name)) || initial_name == Some(name)
}

fn add_dir_watch(inotify_fd: c_int, dir: &Path) -> c_int {
    use std::os::unix::ffi::OsStrExt;
    let Ok(cpath) = CString::new(dir.as_os_str().as_bytes()) else {
        return -1;
    };
    unsafe { inotify_add_watch(inotify_fd, cpath.as_ptr(), DIR_WATCH_MASK) }
}

fn drain_fd(fd: c_int) {
    let mut buf = [0u8; 4096];
    loop {
        let n = unsafe { read(fd, buf.as_mut_ptr() as *mut c_void, buf.len()) };
        if n <= 0 {
            if n < 0 && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            break;
        }
    }
}

fn signal_eventfd(fd: c_int) {
    let val: u64 = 1;
    let _ = unsafe { write(fd, &val as *const u64 as *const c_void, std::mem::size_of::<u64>()) };
}

impl DirWatcher {
    fn new<F>(
        dir: PathBuf,
        initial_name: Option<OsString>,
        generation: u64,
        mut on_change: F,
    ) -> Option<Self>
    where
        F: FnMut(DirChange) -> bool + Send + 'static,
    {
        let wake_fd = unsafe { eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK) };
        if wake_fd < 0 {
            return None;
        }
        let inotify_fd = unsafe { inotify_init1(IN_CLOEXEC | IN_NONBLOCK) };
        if inotify_fd < 0 {
            unsafe { close(wake_fd) };
            return None;
        }
        let cmd = Arc::new(Mutex::new(None::<WatcherCmd>));
        let cmd_thread = cmd.clone();
        let mut wd = add_dir_watch(inotify_fd, &dir);
        let thread = thread::spawn(move || {
            use std::os::unix::ffi::OsStrExt;
            let mut cur_gen = generation;
            let mut cur_initial = initial_name;
            let mut pending: Option<PendingDirChange> = None;
            let mut buf = [0u32; 1024];
            let hdr_size = std::mem::size_of::<InotifyEvent>();

            loop {
                let timeout_ms = if let Some(p) = &pending {
                    let deadline = (p.last_at + DIR_WATCH_DEBOUNCE)
                        .min(p.first_at + DIR_WATCH_MAX_DELAY);
                    let now = Instant::now();
                    if now >= deadline {
                        let p = pending.take().unwrap();
                        let change = DirChange {
                            generation: cur_gen,
                            modified: p.modified.into_iter().collect(),
                            all_dirty: p.all_dirty,
                        };
                        if !on_change(change) {
                            break;
                        }
                        continue;
                    }
                    deadline
                        .saturating_duration_since(now)
                        .as_millis()
                        .clamp(1, i32::MAX as u128) as c_int
                } else {
                    -1
                };

                let mut fds = [
                    PollFd { fd: wake_fd, events: POLLIN, revents: 0 },
                    PollFd { fd: inotify_fd, events: POLLIN, revents: 0 },
                ];
                let rc = unsafe { poll(fds.as_mut_ptr(), 2, timeout_ms) };
                if rc < 0 {
                    if std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted {
                        continue;
                    }
                    break;
                }

                if fds[0].revents & POLLIN != 0 {
                    drain_fd(wake_fd);
                    let next_cmd = cmd_thread.lock().unwrap().take();
                    match next_cmd {
                        Some(WatcherCmd::Stop) => break,
                        Some(WatcherCmd::Watch { dir, initial_name, generation }) => {
                            if wd >= 0 {
                                unsafe { inotify_rm_watch(inotify_fd, wd) };
                            }
                            drain_fd(inotify_fd);
                            pending = None;
                            cur_gen = generation;
                            cur_initial = initial_name;
                            wd = add_dir_watch(inotify_fd, &dir);
                            continue;
                        }
                        None => {}
                    }
                }

                if fds[1].revents & POLLIN != 0 {
                    let now = Instant::now();
                    loop {
                        let n = unsafe {
                            read(
                                inotify_fd,
                                buf.as_mut_ptr() as *mut c_void,
                                std::mem::size_of_val(&buf),
                            )
                        };
                        if n < 0 {
                            let kind = std::io::Error::last_os_error().kind();
                            if kind == std::io::ErrorKind::Interrupted {
                                continue;
                            }
                            break;
                        }
                        if n == 0 {
                            break;
                        }
                        let bytes = unsafe {
                            std::slice::from_raw_parts(buf.as_ptr() as *const u8, n as usize)
                        };
                        let mut off = 0usize;
                        while off + hdr_size <= bytes.len() {
                            let ev = unsafe {
                                std::ptr::read_unaligned(
                                    bytes.as_ptr().add(off) as *const InotifyEvent
                                )
                            };
                            let ev_size = hdr_size.saturating_add(ev.len as usize);
                            if ev_size > bytes.len() - off {
                                break;
                            }
                            let name = if ev.len > 0 {
                                let raw = &bytes[off + hdr_size..off + ev_size];
                                let end = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
                                (end > 0).then(|| OsStr::from_bytes(&raw[..end]))
                            } else {
                                None
                            };
                            off += ev_size;

                            if ev.mask & IN_Q_OVERFLOW != 0 {
                                let p = pending.get_or_insert_with(|| PendingDirChange {
                                    first_at: now,
                                    last_at: now,
                                    modified: HashSet::new(),
                                    all_dirty: false,
                                });
                                p.last_at = now;
                                p.all_dirty = true;
                                continue;
                            }
                            if wd < 0 || ev.wd != wd {
                                continue;
                            }
                            if ev.mask & (IN_DELETE_SELF | IN_MOVE_SELF) != 0 {
                                if ev.mask & IN_MOVE_SELF != 0 {
                                    unsafe { inotify_rm_watch(inotify_fd, wd) };
                                }
                                wd = -1;
                                let p = pending.get_or_insert_with(|| PendingDirChange {
                                    first_at: now,
                                    last_at: now,
                                    modified: HashSet::new(),
                                    all_dirty: false,
                                });
                                p.last_at = now;
                                p.all_dirty = true;
                                continue;
                            }
                            if ev.mask & IN_IGNORED != 0 {
                                wd = -1;
                                continue;
                            }
                            if ev.mask & IN_ISDIR != 0 {
                                continue;
                            }
                            if let Some(name) = name
                                && is_watchable_name(name, cur_initial.as_deref())
                            {
                                let p = pending.get_or_insert_with(|| PendingDirChange {
                                    first_at: now,
                                    last_at: now,
                                    modified: HashSet::new(),
                                    all_dirty: false,
                                });
                                p.last_at = now;
                                if ev.mask & (IN_CLOSE_WRITE | IN_MOVED_TO) != 0 {
                                    p.modified.insert(name.to_os_string());
                                }
                            }
                        }
                    }
                }
            }

            unsafe { close(inotify_fd) };
        });
        Some(Self {
            cmd,
            wake_fd,
            thread: Some(thread),
        })
    }

    fn watch(&self, dir: PathBuf, initial_name: Option<OsString>, generation: u64) {
        *self.cmd.lock().unwrap() = Some(WatcherCmd::Watch {
            dir,
            initial_name,
            generation,
        });
        signal_eventfd(self.wake_fd);
    }
}

impl Drop for DirWatcher {
    fn drop(&mut self) {
        *self.cmd.lock().unwrap() = Some(WatcherCmd::Stop);
        signal_eventfd(self.wake_fd);
        if let Some(handle) = self.thread.take() {
            let _ = handle.join();
        }
        unsafe { close(self.wake_fd) };
    }
}

fn xdg_trash_dir() -> Option<PathBuf> {
    std::env::var_os("XDG_DATA_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".local").join("share")))
        .map(|d| d.join("Trash"))
}

fn trash_encode_path(path: &Path) -> String {
    use std::os::unix::ffi::OsStrExt;
    let mut out = String::new();
    for &b in path.as_os_str().as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{:02X}", b));
        }
    }
    out
}

fn format_trash_timestamp(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hh = rem / 3600;
    let mm = (rem % 3600) / 60;
    let ss = rem % 60;
    // Howard Hinnant's civil-from-days algorithm (UTC)
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}-{m:02}-{d:02}T{hh:02}:{mm:02}:{ss:02}")
}

#[repr(C)]
struct LibcTm {
    tm_sec: i32,
    tm_min: i32,
    tm_hour: i32,
    tm_mday: i32,
    tm_mon: i32,
    tm_year: i32,
    tm_wday: i32,
    tm_yday: i32,
    tm_isdst: i32,
    tm_gmtoff: isize,
    tm_zone: *const u8,
}

#[cfg(target_env = "gnu")]
const M_MMAP_THRESHOLD: c_int = -3;
#[cfg(target_env = "gnu")]
unsafe extern "C" {
    fn mallopt(param: c_int, value: c_int) -> c_int;
}

unsafe extern "C" {
    fn localtime_r(timep: *const i64, result: *mut LibcTm) -> *mut LibcTm;
}

fn format_local_trash_timestamp(secs: u64) -> String {
    let Ok(time_t) = i64::try_from(secs) else {
        return format_trash_timestamp(secs);
    };
    let mut tm = LibcTm {
        tm_sec: 0,
        tm_min: 0,
        tm_hour: 0,
        tm_mday: 0,
        tm_mon: 0,
        tm_year: 0,
        tm_wday: 0,
        tm_yday: 0,
        tm_isdst: 0,
        tm_gmtoff: 0,
        tm_zone: std::ptr::null(),
    };
    let ptr = unsafe { localtime_r(&time_t, &mut tm) };
    if ptr.is_null() {
        return format_trash_timestamp(secs);
    }
    let y = tm.tm_year + 1900;
    let m = tm.tm_mon + 1;
    let d = tm.tm_mday;
    let hh = tm.tm_hour;
    let mm = tm.tm_min;
    let ss = tm.tm_sec;
    format!("{y:04}-{m:02}-{d:02}T{hh:02}:{mm:02}:{ss:02}")
}

fn move_to_trash(path: &Path) -> std::io::Result<()> {
    let trash_dir = xdg_trash_dir().ok_or_else(|| {
        std::io::Error::new(std::io::ErrorKind::NotFound, "无法确定回收站目录")
    })?;
    move_to_trash_in(path, &trash_dir)
}

fn move_to_trash_in(path: &Path, trash_dir: &Path) -> std::io::Result<()> {
    let files_dir = trash_dir.join("files");
    let info_dir = trash_dir.join("info");
    std::fs::create_dir_all(&files_dir)?;
    std::fs::create_dir_all(&info_dir)?;

    let abs_path = std::path::absolute(path)?;
    let kind = std::fs::symlink_metadata(&abs_path)?.file_type();
    if !kind.is_file() && !kind.is_symlink() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "只能移除图片文件或链接",
        ));
    }
    let orig_name = abs_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("image");
    let stem = Path::new(orig_name)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(orig_name);
    let ext = Path::new(orig_name).extension().and_then(|e| e.to_str());

    let mut suffix = 0u32;
    let (dst_file, info_path, mut info_file) = loop {
        let candidate = if suffix == 0 {
            orig_name.to_string()
        } else if let Some(e) = ext {
            format!("{stem}_{suffix}.{e}")
        } else {
            format!("{orig_name}_{suffix}")
        };
        let dst_file = files_dir.join(&candidate);
        let info_path = info_dir.join(format!("{candidate}.trashinfo"));
        if dst_file.symlink_metadata().is_ok() {
            suffix += 1;
            continue;
        }
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&info_path)
        {
            Ok(f) => break (dst_file, info_path, f),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                suffix += 1;
            }
            Err(e) => return Err(e),
        }
    };

    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let info_body = format!(
        "[Trash Info]\nPath={}\nDeletionDate={}\n",
        trash_encode_path(&abs_path),
        format_local_trash_timestamp(now),
    );
    if let Err(e) = info_file.write_all(info_body.as_bytes()) {
        let _ = std::fs::remove_file(&info_path);
        return Err(e);
    }
    drop(info_file);

    if let Err(e) = std::fs::rename(&abs_path, &dst_file) {
        if e.raw_os_error() == Some(18) {
            // Cross-device link (EXDEV): fall back to copy + remove
            let copied = if kind.is_symlink() {
                // Copy the link itself across filesystems, never the target bytes.
                std::fs::read_link(&abs_path)
                    .and_then(|target| std::os::unix::fs::symlink(target, &dst_file))
            } else {
                std::fs::copy(&abs_path, &dst_file).map(|_| ())
            };
            if let Err(copy_err) = copied {
                if !kind.is_symlink() {
                    let _ = std::fs::remove_file(&dst_file);
                }
                let _ = std::fs::remove_file(&info_path);
                return Err(copy_err);
            }
            if let Err(rm_err) = std::fs::remove_file(&abs_path) {
                let _ = std::fs::remove_file(&dst_file);
                let _ = std::fs::remove_file(&info_path);
                return Err(rm_err);
            }
        } else {
            let _ = std::fs::remove_file(&info_path);
            return Err(e);
        }
    }
    Ok(())
}

fn fit_rect_centered_f32(
    bounds: Rect,
    cw: f32,
    ch: f32,
    allow_upscale: bool,
) -> (f32, f32, f32, f32) {
    if cw <= 0.0 || ch <= 0.0 || bounds.w <= 0 || bounds.h <= 0 {
        return (
            bounds.x as f32,
            bounds.y as f32,
            bounds.w as f32,
            bounds.h as f32,
        );
    }
    let mut scale = (bounds.w as f32 / cw).min(bounds.h as f32 / ch);
    if !allow_upscale {
        scale = scale.min(1.0);
    }
    let w = cw * scale;
    let h = ch * scale;
    let x = bounds.x as f32 + (bounds.w as f32 - w) * 0.5;
    let y = bounds.y as f32 + (bounds.h as f32 - h) * 0.5;
    (x, y, w, h)
}

fn fit_rect_centered_i32(bounds: Rect, cw: u32, ch: u32, allow_upscale: bool) -> Rect {
    let (x, y, w, h) = fit_rect_centered_f32(bounds, cw as f32, ch as f32, allow_upscale);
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

/// A skipped preload returns None. Probing and decoding share one open file.
fn decode_full(
    path: &Path,
    bg: (u8, u8, u8),
    preload: bool,
) -> Result<Option<DecodedImage>, String> {
    let mut reader = BufReader::new(File::open(path).map_err(|e| e.to_string())?);
    if let Some(kind) = animation_kind(&mut reader) {
        // A single frame fitting the cache says little about the entire animation.
        if preload {
            return Ok(None);
        }
        return decode_animated(&mut reader, kind, bg).map(Some);
    }
    if preload {
        let dimensions = image::ImageReader::new(&mut reader)
            .with_guessed_format()
            .ok()
            .and_then(|r| r.into_dimensions().ok());
        // Four bytes per pixel plus a third for the mipmap chain.
        if dimensions
            .is_some_and(|(w, h)| u64::from(w) * u64::from(h) > PRELOAD_MAX_BYTES as u64 * 3 / 16)
        {
            return Ok(None);
        }
        reader.rewind().map_err(|e| e.to_string())?;
    }
    let base = if let Some(base) = decode_fast_native(&mut reader, bg, None) {
        base
    } else {
        let img = open_image_auto(path, reader, bg, None)?;
        PixelBuf::from_dynamic(img, bg)
    };
    Ok(Some(build_decoded_image(base)))
}

/// Returns true if the WebP header has a VP8X chunk with the Animation flag (bit 1) set.
fn is_animated_webp_header(head: &[u8]) -> bool {
    head.len() >= 21
        && &head[0..4] == b"RIFF"
        && &head[8..12] == b"WEBP"
        && &head[12..16] == b"VP8X"
        && (head[20] & 0x02) != 0
}

#[derive(Debug, PartialEq, Eq)]
enum AnimationKind {
    Gif,
    WebP,
    Apng,
}

fn animation_kind(reader: &mut BufReader<File>) -> Option<AnimationKind> {
    let head = reader.fill_buf().ok()?;
    if head.starts_with(b"GIF87a") || head.starts_with(b"GIF89a") {
        return Some(AnimationKind::Gif);
    }
    if is_animated_webp_header(head) {
        return Some(AnimationKind::WebP);
    }
    if !head.starts_with(b"\x89PNG\r\n\x1a\n") {
        return None;
    }
    let animated = has_png_actl_chunk(reader);
    reader.rewind().ok()?;
    animated.then_some(AnimationKind::Apng)
}

fn has_png_actl_chunk(f: &mut BufReader<File>) -> bool {
    if f.seek(SeekFrom::Start(8)).is_err() {
        return false;
    }
    let mut hdr = [0u8; 8];
    for _ in 0..64 {
        if f.read_exact(&mut hdr).is_err() {
            return false;
        }
        let len = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]) as i64;
        let kind = &hdr[4..8];
        if kind == b"acTL" {
            return true;
        }
        if kind == b"IDAT" || kind == b"IEND" {
            return false;
        }
        if f.seek_relative(len + 4).is_err() {
            return false;
        }
    }
    false
}

fn normalize_frame_delay(delay: image::Delay, is_gif: bool) -> Duration {
    let (num, den) = delay.numer_denom_ms();
    let ms = if den == 0 {
        100
    } else {
        (num as u64 + den as u64 / 2) / den as u64
    };
    let clamped = if is_gif {
        // Standard browser/viewer behavior: GIF delays <= 10ms default to 100ms
        if ms <= 10 { 100 } else { ms }
    } else if ms == 0 {
        100
    } else {
        ms.max(16)
    };
    Duration::from_millis(clamped)
}

fn collect_anim_frames(
    frames_iter: image::Frames<'_>,
    bg: (u8, u8, u8),
    is_gif: bool,
) -> Result<DecodedImage, String> {
    let mut frames = Vec::new();
    let mut total_bytes: usize = 0;
    for frame_res in frames_iter {
        let frame = match frame_res {
            Ok(f) => f,
            Err(e) => {
                if !frames.is_empty() {
                    break;
                }
                return Err(e.to_string());
            }
        };
        let delay = normalize_frame_delay(frame.delay(), is_gif);
        let rgba = frame.into_buffer();
        let (w, h) = rgba.dimensions();
        let px_count = (w as usize).saturating_mul(h as usize);
        if px_count == 0 || px_count > MAX_IMAGE_PIXELS {
            if frames.is_empty() {
                return Err("动图尺寸异常".to_string());
            }
            break;
        }
        let frame_bytes = px_count
            .saturating_mul(4)
            .saturating_add(std::mem::size_of::<AnimFrame>());
        if !frames.is_empty() && total_bytes.saturating_add(frame_bytes) > MAX_ANIM_BYTES {
            break;
        }
        total_bytes = total_bytes.saturating_add(frame_bytes);
        let buf = PixelBuf::from_rgba8_raw(w, h, rgba.as_raw(), bg);
        frames.push(AnimFrame { buf, delay });
        // All animation decoders yield frames on the same logical canvas.
        if total_bytes.saturating_add(frame_bytes) > MAX_ANIM_BYTES {
            break;
        }
    }
    if frames.is_empty() {
        return Err("动图不包含有效帧".to_string());
    }
    if frames.len() == 1 {
        return Ok(build_decoded_image(frames.pop().unwrap().buf));
    }
    Ok(DecodedImage {
        levels: Vec::new(),
        frames,
    })
}

fn decode_animated(
    reader: &mut BufReader<File>,
    kind: AnimationKind,
    bg: (u8, u8, u8),
) -> Result<DecodedImage, String> {
    // Check before the frame iterator allocates its full RGBA canvas.
    fn checked<T: ImageDecoder>(decoder: image::ImageResult<T>) -> Result<T, String> {
        let decoder = decoder.map_err(|e| e.to_string())?;
        let (w, h) = decoder.dimensions();
        let pixels = u64::from(w) * u64::from(h);
        if pixels == 0 || pixels > MAX_IMAGE_PIXELS as u64 {
            return Err("动图尺寸异常".to_string());
        }
        Ok(decoder)
    }
    let frames = match kind {
        AnimationKind::Gif => checked(image::codecs::gif::GifDecoder::new(reader))?.into_frames(),
        AnimationKind::WebP => {
            checked(image::codecs::webp::WebPDecoder::new(reader))?.into_frames()
        }
        AnimationKind::Apng => checked(image::codecs::png::PngDecoder::new(reader))?
            .apng()
            .map_err(|e| e.to_string())?
            .into_frames(),
    };
    collect_anim_frames(frames, bg, kind == AnimationKind::Gif)
}

fn decode_thumb(path: &Path, bg: (u8, u8, u8)) -> Option<PixelBuf> {
    if let Some(cached) = load_disk_thumb(path, bg) {
        return Some(cached);
    }
    let mut reader = BufReader::new(File::open(path).ok()?);
    let thumb = if let Some(small) = decode_fast_native(&mut reader, bg, Some(THUMB_MAX_DIM)) {
        small.make_thumb(rgb_t(bg))
    } else {
        let img = open_image_auto(path, reader, bg, Some(THUMB_MAX_DIM * 2)).ok()?;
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
    fn dlclose(handle: *mut c_void) -> c_int;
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
                dlclose(h);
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
                dlclose(h);
            }
        }
        None
    })
    .as_ref()
}

fn decode_fast_native(
    reader: &mut BufReader<File>,
    bg: (u8, u8, u8),
    thumb_dim: Option<u32>,
) -> Option<PixelBuf> {
    let head = reader.fill_buf().ok()?;
    let n = head.len();
    if n < 3 {
        return None;
    }
    let is_jpeg = head[0] == 0xFF && head[1] == 0xD8 && head[2] == 0xFF;
    let is_webp = n >= 12 && &head[0..4] == b"RIFF" && &head[8..12] == b"WEBP";
    if !is_jpeg && !is_webp {
        return None;
    }
    if is_webp {
        if is_animated_webp_header(head) {
            return None;
        }
        webp_lib()?;
    } else {
        turbojpeg_lib()?;
    }
    let mut data = Vec::new();
    let decoded = reader.read_to_end(&mut data).ok().and_then(|_| {
        if is_webp {
            decode_webp_native(&data, bg)
        } else {
            decode_jpeg_turbo(&data, thumb_dim)
        }
    });
    if decoded.is_none() {
        reader.rewind().ok()?;
    }
    decoded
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
    let file = File::open(cp).ok()?;
    let max_bytes = 12 + u64::from(THUMB_MAX_DIM * 2).pow(2) * 4;
    let mut bytes = Vec::new();
    file.take(max_bytes + 1).read_to_end(&mut bytes).ok()?;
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
    // A truncated entry (crash, full disk) must be replaced, or it misses on every launch.
    let size = 12 + thumb.pixels.len() * 4;
    if std::fs::metadata(&cp).is_ok_and(|m| m.len() == size as u64) {
        return;
    }
    let mut out = Vec::with_capacity(size);
    out.extend_from_slice(b"SMVT");
    out.extend_from_slice(&thumb.width.to_le_bytes());
    out.extend_from_slice(&thumb.height.to_le_bytes());
    for &p in &thumb.pixels {
        out.extend_from_slice(&p.to_le_bytes());
    }
    let _ = std::fs::write(cp, out);
}

fn is_thumb_entry(name: &std::ffi::OsStr) -> bool {
    name.to_str()
        .and_then(|s| s.strip_suffix(".smvt"))
        .is_some_and(|s| s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit()))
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
        // Most launches only need a directory listing. Stat the cache files
        // for sorting only if the count actually exceeds the limit.
        let paths: Vec<_> = entries
            .flatten()
            .filter(|e| is_thumb_entry(&e.file_name()))
            .map(|e| e.path())
            .collect();
        if paths.len() <= 2000 {
            return;
        }
        let mut files: Vec<_> = paths
            .into_iter()
            .filter_map(|p| {
                let meta = p.symlink_metadata().ok()?;
                if !meta.is_file() {
                    return None;
                }
                Some((meta.modified().ok()?, p))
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
    mut input: BufReader<File>,
    bg: (u8, u8, u8),
    max_dim: Option<u32>,
) -> Result<image::DynamicImage, String> {
    if is_svg_file(path, input.fill_buf().unwrap_or_default()) {
        if let Ok(img) = decode_via_rsvg(path, max_dim.unwrap_or(2048)) {
            return Ok(img);
        }
        return decode_via_magick(path, bg, max_dim);
    }

    let mut reader = image::ImageReader::new(&mut input);
    if let Ok(format) = image::ImageFormat::from_path(path) {
        reader.set_format(format);
    }
    let primary_err = match reader.with_guessed_format() {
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

fn spawn_save_dialog(suggested: &Path) -> std::io::Result<std::process::Child> {
    let spawn = |cmd: &mut Command| {
        cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn()
    };
    let mut filename = std::ffi::OsString::from("--filename=");
    filename.push(suggested);
    spawn(
        Command::new("zenity")
            .args(["--file-selection", "--save", "--title=另存为"])
            .arg(filename),
    )
    .or_else(|e| match e.kind() {
        std::io::ErrorKind::NotFound => spawn(
            Command::new("kdialog")
                .args(["--title", "另存为", "--getsavefilename"])
                .arg(suggested),
        ),
        _ => Err(e),
    })
}

/// The dialog prints the chosen path followed by a newline.
fn chosen_path(mut out: Vec<u8>) -> Option<PathBuf> {
    use std::os::unix::ffi::OsStringExt;
    if out.last() == Some(&b'\n') {
        out.pop();
    }
    (!out.is_empty()).then(|| std::ffi::OsString::from_vec(out).into())
}

fn lower_extension(path: &Path) -> Option<String> {
    let ext = path.extension()?.to_str()?.to_ascii_lowercase();
    Some(match ext.as_str() {
        "jpeg" | "jpe" | "jfif" => "jpg".to_owned(),
        "tif" => "tiff".to_owned(),
        _ => ext,
    })
}

/// Extension for what the file really contains, or the one in its name for formats we can't sniff.
fn image_extension(path: &Path) -> Option<String> {
    let mut head = Vec::new();
    File::open(path).ok()?.take(64).read_to_end(&mut head).ok()?;
    let named = lower_extension(path);
    match image::guess_format(&head) {
        // Netpbm files have several extensions for one format.
        Ok(image::ImageFormat::Pnm) => named.or_else(|| Some("pnm".to_owned())),
        Ok(format) => format.extensions_str().first().map(|ext| (*ext).to_owned()),
        Err(_) => named,
    }
}

/// Copy `src` to `dest`, converting only when the extension asks for another format.
fn save_image_as(src: &Path, dest: &Path, bg: (u8, u8, u8)) -> Result<PathBuf, String> {
    use std::os::unix::fs::MetadataExt;
    let src_ext = image_extension(src);
    let mut dest = dest.to_path_buf();
    if dest.extension().is_none()
        && let Some(ext) = &src_ext
    {
        dest.set_extension(ext);
        // The dialog only asked about overwriting the name without the extension.
        if dest.symlink_metadata().is_ok() {
            let name = dest.file_name().unwrap_or_default().to_string_lossy();
            return Err(format!("{name} 已存在"));
        }
    }
    // Write through a link instead of replacing it.
    let target = dest.canonicalize().unwrap_or_else(|_| dest.clone());
    let src_meta = std::fs::metadata(src).map_err(|e| e.to_string())?;
    if std::fs::metadata(&target)
        .is_ok_and(|m| (m.dev(), m.ino()) == (src_meta.dev(), src_meta.ino()))
    {
        return Err("不能覆盖原图".to_owned());
    }

    let dest_ext = lower_extension(&dest);
    let format = match dest_ext.as_deref() {
        ext if ext == src_ext.as_deref() => None,
        Some("png") => Some(image::ImageFormat::Png),
        Some("jpg") => Some(image::ImageFormat::Jpeg),
        Some("webp") => Some(image::ImageFormat::WebP),
        Some("bmp") => Some(image::ImageFormat::Bmp),
        Some(ext) => return Err(format!("不支持转换为 {ext} 格式")),
        None => None,
    };

    let mut tmp_name = std::ffi::OsString::from(format!(".simv-{}-", std::process::id()));
    tmp_name.push(target.file_name().ok_or("文件名无效")?);
    let tmp = target.with_file_name(tmp_name);
    let written = match format {
        None => std::fs::copy(src, &tmp).map(drop).map_err(|e| e.to_string()),
        Some(format) => convert_image(src, &tmp, format, bg),
    };
    written
        .and_then(|()| std::fs::rename(&tmp, &target).map_err(|e| e.to_string()))
        .inspect_err(|_| {
            let _ = std::fs::remove_file(&tmp);
        })?;
    Ok(dest)
}

/// Decode with the EXIF rotation applied, since the converted file won't carry the tag.
/// `None` for formats that need an external decoder.
fn decode_upright(path: &Path) -> Option<image::DynamicImage> {
    let reader = image::ImageReader::open(path).ok()?.with_guessed_format().ok()?;
    let mut decoder = reader.into_decoder().ok()?;
    let orientation = decoder.orientation().unwrap_or(image::metadata::Orientation::NoTransforms);
    let mut img = image::DynamicImage::from_decoder(decoder).ok()?;
    img.apply_orientation(orientation);
    Some(img)
}

fn convert_image(
    src: &Path,
    dest: &Path,
    format: image::ImageFormat,
    bg: (u8, u8, u8),
) -> Result<(), String> {
    let img = match decode_upright(src) {
        Some(img) => img,
        None => {
            let input = BufReader::new(File::open(src).map_err(|e| e.to_string())?);
            open_image_auto(src, input, bg, None)?
        }
    };
    let mut out = std::io::BufWriter::new(File::create(dest).map_err(|e| e.to_string())?);
    if format == image::ImageFormat::Jpeg {
        // JPEG has no transparency; put see-through pixels on white.
        let mut rgba = img.to_rgba8();
        for px in rgba.pixels_mut() {
            let a = u32::from(px[3]);
            for c in 0..3 {
                px[c] = ((u32::from(px[c]) * a + 255 * (255 - a) + 127) / 255) as u8;
            }
        }
        let rgb = image::DynamicImage::ImageRgba8(rgba).to_rgb8();
        image::codecs::jpeg::JpegEncoder::new_with_quality(&mut out, 95)
            .encode_image(&rgb)
            .map_err(|e| e.to_string())?;
    } else {
        // The WebP and BMP encoders only take 8-bit pixels.
        let img = if format == image::ImageFormat::Png {
            img
        } else if img.color().has_alpha() {
            img.to_rgba8().into()
        } else {
            img.to_rgb8().into()
        };
        img.write_to(&mut out, format).map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}

fn is_svg_file(path: &Path, head: &[u8]) -> bool {
    if let Some(ext) = path.extension().and_then(|e| e.to_str())
        && (ext.eq_ignore_ascii_case("svg") || ext.eq_ignore_ascii_case("svgz"))
    {
        return true;
    }
    let head = &head[..head.len().min(256)];
    std::str::from_utf8(head).is_ok_and(|s| {
        let t = s.trim_start();
        t.starts_with("<svg") || (t.starts_with("<?xml") && t.contains("<svg"))
    })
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
        temp_file: Option<StdinTemp>,
    },
}

impl Drop for SimvApp {
    fn drop(&mut self) {
        self.dir_watcher = None;
        if let Some((mut child, _)) = self.save_dialog.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
        // Quitting right after choosing a file must not cut the write short.
        if let Some(saving) = self.saving.take() {
            let _ = saving.join();
        }
        self.full_queue.close();
        self.thumb_queue.close();
    }
}

// Own the path before any write or window setup can fail.
struct StdinTemp(PathBuf);

impl Drop for StdinTemp {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Drop does not run when Ctrl+C or a session shutdown kills the process.
fn remove_on_signal(path: &Path) {
    use std::os::unix::ffi::OsStrExt;
    static TEMP: AtomicPtr<c_char> = AtomicPtr::new(std::ptr::null_mut());
    unsafe extern "C" {
        fn signal(sig: c_int, handler: usize) -> usize;
        fn raise(sig: c_int) -> c_int;
        fn unlink(path: *const c_char) -> c_int;
    }
    // Only async-signal-safe calls here; then die from the same signal as before.
    extern "C" fn on_signal(sig: c_int) {
        unsafe {
            unlink(TEMP.load(Ordering::Acquire));
            signal(sig, 0);
            raise(sig);
        }
    }
    let Ok(path) = CString::new(path.as_os_str().as_bytes()) else {
        return;
    };
    TEMP.store(path.into_raw(), Ordering::Release);
    // SIGHUP, SIGINT, SIGTERM
    for sig in [1, 2, 15] {
        unsafe { signal(sig, on_signal as extern "C" fn(c_int) as usize) };
    }
}

fn spool_image(dir: &Path, head: &[u8], mut rest: impl Read) -> std::io::Result<StdinTemp> {
    use std::os::unix::fs::OpenOptionsExt;
    let ext = if is_svg_file(Path::new(""), head) {
        "svg"
    } else {
        "img"
    };
    let path = dir.join(format!("simv-stdin-{}.{ext}", std::process::id()));
    let mut file = File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&path)?;
    let temp = StdinTemp(path);
    file.write_all(head)?;
    std::io::copy(&mut rest, &mut file)?;
    Ok(temp)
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
    is_svg_file(Path::new(""), buf)
}

fn read_stdin_input(explicit: bool) -> StartupInput {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut buf = Vec::new();
    let mut input = std::io::stdin().lock();
    if input.by_ref().take(256).read_to_end(&mut buf).is_err() || buf.is_empty() {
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
        return match spool_image(&tmp_dir, &buf, input) {
            Ok(temp) => {
                remove_on_signal(&temp.0);
                StartupInput::FileList {
                    dir: cwd,
                    files: vec![temp.0.clone()],
                    temp_file: Some(temp),
                }
            }
            Err(e) => {
                eprintln!("simv: failed to store stdin image: {e}");
                StartupInput::FileList {
                    dir: cwd,
                    files: Vec::new(),
                    temp_file: None,
                }
            }
        };
    }
    if let Err(e) = input.read_to_end(&mut buf) {
        eprintln!("simv: failed to read stdin paths: {e}");
        return StartupInput::FileList {
            dir: cwd,
            files: Vec::new(),
            temp_file: None,
        };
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
            files.push(image_path(resolved));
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
  y / Ctrl+C             复制当前图片到剪贴板
  s                      另存为
  c                      复制当前文件路径
  e                      用 sima 打开标注
  r                      重置缩放和位置
  b                      隐藏 / 显示侧边栏
  f                      切换全屏
  d Delete               将当前图片移至回收站（需确认）
  q Esc                  退出

鼠标:
  右键                   打开快捷菜单
  滚轮                   缩放图片；在侧栏上滚动列表
  拖动 / 双击            移动图片 / 重置缩放和位置
  拖动滚动条             快速滚动侧栏
  拖动分隔线             调整侧栏宽度
";

/// The top and length of the sidebar's scroll bar handle.
fn scroll_handle(scroll: f32, max_scroll: f32, view: f32, scale: f32) -> (f32, f32) {
    let inset = 3.0 * scale;
    let track = (view - inset * 2.0).max(0.0);
    let len = (track * view / (view + max_scroll)).max(24.0 * scale).min(track);
    let at = if max_scroll > 0.0 { scroll / max_scroll } else { 0.0 };
    (inset + (track - len) * at, len)
}

/// The scroll position that puts the top of the handle at `top`.
fn scroll_at_handle(top: f32, max_scroll: f32, view: f32, scale: f32) -> f32 {
    let (start, len) = scroll_handle(0.0, max_scroll, view, scale);
    let room = view - start * 2.0 - len;
    if room <= 0.0 {
        return 0.0;
    }
    ((top - start) / room).clamp(0.0, 1.0) * max_scroll
}

/// Handle `--help`, `--version` and `--`; anything else starting with `-` is an error.
/// A lone `-` is left alone: it means stdin.
fn handle_options(args: &mut Vec<std::ffi::OsString>) {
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
            files.push(image_path(resolved));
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

/// Resolve the directory but keep the selected entry, even when it is a symlink.
fn image_path(path: PathBuf) -> PathBuf {
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name())
        && let Ok(dir) = parent.canonicalize()
    {
        return dir.join(name);
    }
    std::path::absolute(&path).unwrap_or(path)
}

fn resolve_target(target: Option<PathBuf>) -> (PathBuf, Option<PathBuf>) {
    match target {
        Some(p) if p.is_file() => {
            let path = image_path(p);
            let dir = path.parent().unwrap_or(Path::new(".")).to_path_buf();
            (dir, Some(path))
        }
        Some(p) => (p.canonicalize().unwrap_or(p), None),
        None => (
            std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            None,
        ),
    }
}

fn is_supported_image(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| SUPPORTED_EXTS.iter().any(|ext| e.eq_ignore_ascii_case(ext)))
}

fn scan_images(dir: &Path, initial: Option<&Path>) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut files: Vec<PathBuf> = entries
        .flatten()
        .filter_map(|entry| {
            let path = entry.path();
            if !is_supported_image(&path) && Some(path.as_path()) != initial {
                return None;
            }
            let kind = entry.file_type().ok()?;
            (kind.is_file() || (kind.is_symlink() && path.is_file())).then_some(path)
        })
        .collect();
    files.sort_by(|a, b| {
        let na = a.file_name().map(|n| n.to_string_lossy()).unwrap_or_default();
        let nb = b.file_name().map(|n| n.to_string_lossy()).unwrap_or_default();
        natural_cmp(&na, &nb)
    });
    files
}

fn natural_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    let (mut a, mut b) = (a, b);
    while let (Some(ca), Some(cb)) = (a.chars().next(), b.chars().next()) {
        if ca.is_ascii_digit() && cb.is_ascii_digit() {
            let na = &a[..a.bytes().take_while(u8::is_ascii_digit).count()];
            let nb = &b[..b.bytes().take_while(u8::is_ascii_digit).count()];
            a = &a[na.len()..];
            b = &b[nb.len()..];
            let (va, vb) = (na.trim_start_matches('0'), nb.trim_start_matches('0'));
            let ord = va
                .len()
                .cmp(&vb.len())
                .then_with(|| va.cmp(vb))
                .then_with(|| na.len().cmp(&nb.len()));
            if !ord.is_eq() {
                return ord;
            }
        } else {
            let ord = ca.to_ascii_lowercase().cmp(&cb.to_ascii_lowercase());
            if !ord.is_eq() {
                return ord;
            }
            a = &a[ca.len_utf8()..];
            b = &b[cb.len_utf8()..];
        }
    }
    a.len().cmp(&b.len())
}

fn main() -> std::process::ExitCode {
    // glibc raises its mmap threshold as pixel buffers are freed, and then keeps them in the heap.
    // A fixed one gives each decoded image back to the system as soon as it is dropped.
    #[cfg(target_env = "gnu")]
    unsafe {
        mallopt(M_MMAP_THRESHOLD, 1 << 20);
    }
    let input = parse_startup_input();
    let event_loop = match EventLoop::<UserEvent>::with_user_event().build() {
        Ok(event_loop) => event_loop,
        Err(e) => {
            eprintln!("simv: 无法创建 Wayland 事件循环: {e}");
            return std::process::ExitCode::FAILURE;
        }
    };
    event_loop.set_control_flow(ControlFlow::Wait);
    let proxy = event_loop.create_proxy();
    let mut app = SimvApp::new(input, proxy);
    match event_loop.run_app(&mut app) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("simv: Wayland 事件循环失败: {e}");
            std::process::ExitCode::FAILURE
        }
    }
}
use std::os::unix::fs::FileTypeExt;
const MAX_THUMB_QUEUE: usize = 48;
const MAX_GLYPH_CACHE: usize = 2048;
const MAX_IMAGE_PIXELS: usize = 134_217_728; // 128 MP (~512 MB), prevents OOM on malformed headers

#[cfg(test)]
mod tests {
    use super::*;

    fn test_dir(label: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("simv-{label}-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        dir.canonicalize().unwrap()
    }

    #[test]
    fn save_as_copies_converts_and_never_touches_the_source() {
        let dir = test_dir("save-as");
        let src = dir.join("a.png");
        let px = image::RgbaImage::from_pixel(3, 2, image::Rgba([200, 10, 20, 0]));
        px.save(&src).unwrap();
        let original = std::fs::read(&src).unwrap();
        let save = |name: &str| save_image_as(&src, &dir.join(name), (0, 0, 0));

        assert_eq!(std::fs::read(save("b.PNG").unwrap()).unwrap(), original);
        assert_eq!(save("bare").unwrap(), dir.join("bare.png"));
        assert!(save("bare").is_err(), "must not silently overwrite bare.png");
        for (name, format) in [
            ("c.jpeg", image::ImageFormat::Jpeg),
            ("c.webp", image::ImageFormat::WebP),
            ("c.bmp", image::ImageFormat::Bmp),
        ] {
            let bytes = std::fs::read(save(name).unwrap()).unwrap();
            assert_eq!(image::guess_format(&bytes).unwrap(), format);
            let img = image::load_from_memory(&bytes).unwrap();
            assert_eq!((img.width(), img.height()), (3, 2));
            if format == image::ImageFormat::Jpeg {
                assert!(img.to_rgb8().pixels().all(|p| p.0.iter().all(|c| *c > 250)));
            } else {
                assert_eq!(img.to_rgba8().get_pixel(0, 0)[3], 0);
            }
        }

        std::os::unix::fs::symlink(&src, dir.join("link.png")).unwrap();
        std::fs::hard_link(&src, dir.join("hard.png")).unwrap();
        for name in ["a.png", "link.png", "hard.png"] {
            assert!(save(name).is_err());
        }
        assert!(save("c.avif").is_err());
        assert!(save("missing/c.png").is_err());
        assert_eq!(std::fs::read(&src).unwrap(), original);
        // A mislabelled file is converted to what the new name promises.
        let wrong = dir.join("really-webp.png");
        std::fs::copy(dir.join("c.webp"), &wrong).unwrap();
        let fixed = save_image_as(&wrong, &dir.join("fixed.png"), (0, 0, 0)).unwrap();
        assert!(std::fs::read(fixed).unwrap().starts_with(b"\x89PNG"));
        // Rotation stored in EXIF is baked in, as the converted file has no such tag.
        let photo = dir.join("photo.jpg");
        let mut jpeg = image::codecs::jpeg::JpegEncoder::new(File::create(&photo).unwrap());
        let exif = b"II*\0\x08\0\0\0\x01\0\x12\x01\x03\0\x01\0\0\0\x06\0\0\0\0\0\0\0";
        image::ImageEncoder::set_exif_metadata(&mut jpeg, exif.to_vec()).unwrap();
        jpeg.encode_image(&image::RgbImage::new(3, 2)).unwrap();
        let upright = save_image_as(&photo, &dir.join("photo.png"), (0, 0, 0)).unwrap();
        assert_eq!(image::image_dimensions(upright).unwrap(), (2, 3));
        assert!(!std::fs::read_dir(&dir).unwrap().flatten().any(|e| {
            e.file_name().to_string_lossy().starts_with(".simv-")
        }));
        std::fs::remove_dir_all(dir).unwrap();

        assert_eq!(chosen_path(b"/tmp/a b.png\n".to_vec()), Some("/tmp/a b.png".into()));
        assert_eq!(chosen_path(b"\n".to_vec()), None);
    }

    #[test]
    fn scroll_bar_handle_and_position_agree() {
        for scale in [1.0, 1.5, 2.0] {
            for max in [10.0, 900.0, 5_000_000.0] {
                for part in [0.0, 0.3, 1.0] {
                    let (top, len) = scroll_handle(max * part, max, 800.0, scale);
                    assert!(top >= 0.0 && top + len <= 800.0);
                    let back = scroll_at_handle(top, max, 800.0, scale);
                    assert!((back - max * part).abs() <= max * 0.001);
                }
                assert_eq!(scroll_at_handle(-50.0, max, 800.0, scale), 0.0);
                assert_eq!(scroll_at_handle(5000.0, max, 800.0, scale), max);
            }
        }
        // A window too low for a handle that moves.
        assert_eq!(scroll_at_handle(5.0, 900.0, 20.0, 1.0), 0.0);
    }

    #[test]
    fn sidebar_visibility_survives_a_restart() {
        let mut state = SavedState::default();
        assert!(state.show_sidebar);
        state.show_sidebar = false;
        assert!(!parse_state(&format_state(&state)).show_sidebar);
        // State files written before this setting existed keep the sidebar open.
        assert!(parse_state("width=1217\nheight=936\nsidebar_w=238\n").show_sidebar);
    }

    #[test]
    fn animation_waits_for_selection_but_static_png_preloads() {
        let dir = test_dir("animation");
        let path = dir.join("animation.gif");
        {
            let mut gif = image::codecs::gif::GifEncoder::new(File::create(&path).unwrap());
            for v in [0, 255] {
                let image = image::RgbaImage::from_pixel(2, 2, image::Rgba([v, 0, 0, 255]));
                gif.encode_frame(image::Frame::new(image)).unwrap();
            }
        }
        let bg = (0, 0, 0);
        assert!(decode_full(&path, bg, true).unwrap().is_none());
        let img = decode_full(&path, bg, false).unwrap().unwrap();
        assert_eq!(img.frames.len(), 2);
        let png = dir.join("static.png");
        image::RgbaImage::new(2, 3).save(&png).unwrap();
        let still = decode_full(&png, bg, true).unwrap().unwrap();
        assert_eq!((still.base().width, still.base().height), (2, 3));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn clipboard_streams_static_png_and_encodes_other_images() {
        let dir = test_dir("clipboard");
        let png = dir.join("alpha.png");
        image::RgbaImage::from_pixel(3, 2, image::Rgba([5, 6, 7, 80]))
            .save(&png)
            .unwrap();
        let decoded = decode_full(&png, (0, 0, 0), false).unwrap().unwrap();
        let mut bytes = Vec::new();
        write_clipboard_png(&png, &decoded, &mut bytes).unwrap();
        assert_eq!(bytes, std::fs::read(&png).unwrap());
        std::fs::remove_file(&png).unwrap();
        bytes.clear();
        write_clipboard_png(&png, &decoded, &mut bytes).unwrap();
        let rgb = image::load_from_memory(&bytes).unwrap().to_rgb8();
        assert_eq!(rgb.dimensions(), (3, 2));
        assert_eq!(rgb.get_pixel(0, 0).0, [2, 2, 2]);
        std::fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn trash_preserves_link_target_and_existing_dangling_link() {
        use std::os::unix::fs::symlink;
        let dir = test_dir("link");
        let original = dir.join("original.png");
        let link = dir.join("alias");
        std::fs::write(&original, b"original").unwrap();
        symlink("original.png", &link).unwrap();
        let (parent, selected) = resolve_target(Some(link.clone()));
        assert_eq!(selected.as_ref(), Some(&link));
        assert!(scan_images(&parent, selected.as_deref()).contains(&link));
        let trash = dir.join("trash");
        std::fs::create_dir_all(trash.join("files")).unwrap();
        symlink("missing", trash.join("files/alias")).unwrap();
        move_to_trash_in(&link, &trash).unwrap();
        assert!(link.symlink_metadata().is_err());
        assert_eq!(std::fs::read(&original).unwrap(), b"original");
        assert_eq!(
            trash.join("files/alias").read_link().unwrap(),
            Path::new("missing")
        );
        assert_eq!(
            trash.join("files/alias_1").read_link().unwrap(),
            Path::new("original.png")
        );
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn stdin_spool_is_private_exclusive_and_cleaned_on_read_failure() {
        use std::os::unix::fs::PermissionsExt;
        struct Failed;
        impl Read for Failed {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("read failed"))
            }
        }
        let dir = test_dir("stdin");
        let temp = spool_image(&dir, b"head", &b"tail"[..]).unwrap();
        assert!(spool_image(&dir, b"other", std::io::empty()).is_err());
        assert_eq!(std::fs::read(&temp.0).unwrap(), b"headtail");
        assert_eq!(temp.0.metadata().unwrap().permissions().mode() & 0o077, 0);
        drop(temp);
        assert!(spool_image(&dir, b"head", Failed).is_err());
        std::fs::remove_dir(dir).unwrap();
    }

    #[test]
    fn close_discards_queued_work_and_releases_waiters() {
        let q = WorkQueue::new();
        q.push_back(1);
        q.close();
        assert_eq!(q.pop_blocking(), None);
        let empty = WorkQueue::<u32>::new();
        thread::scope(|s| {
            let waiter = s.spawn(|| empty.pop_blocking());
            empty.close();
            assert_eq!(waiter.join().unwrap(), None);
        });
    }

    #[test]
    fn corners_round_without_touching_edges() {
        let mut buf = vec![1u32; 400];
        let r = Rect { x: 0, y: 0, w: 20, h: 20 };
        round_corners(&mut buf, 20, 20, r, 6.0, 0);
        assert_eq!((buf[0], buf[19], buf[380], buf[399]), (0, 0, 0, 0));
        assert_eq!((buf[10], buf[200], buf[210]), (1, 1, 1));
        // Clipped rectangles must stay in bounds.
        round_corners(&mut buf, 20, 20, Rect { x: -4, y: 15, w: 30, h: 12 }, 6.0, 0);
    }

    #[test]
    fn prune_only_recognizes_thumbnail_names() {
        assert!(is_thumb_entry("1234abcd5678ef01.smvt".as_ref()));
        for name in ["notes.txt", "test.smvt", "1234abcd5678ef0z.smvt"] {
            assert!(!is_thumb_entry(name.as_ref()));
        }
    }

    #[test]
    fn natural_order_handles_unicode_zeroes_and_long_numbers() {
        assert!(natural_cmp("图2.png", "图002.png").is_lt());
        assert!(natural_cmp("IMG09", "img10").is_lt());
        assert!(natural_cmp("图0", "图00").is_lt());
        assert!(natural_cmp("X123456789012345678901", "x99").is_gt());
    }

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

    #[test]
    fn remap_indices_after_remove_shifts_tail() {
        let mut map = HashMap::from([(0, "a"), (1, "b"), (2, "c"), (4, "e")]);
        remap_map_after_remove(&mut map, 1);
        assert_eq!(map.get(&0), Some(&"a"));
        assert_eq!(map.get(&1), Some(&"c"));
        assert_eq!(map.get(&3), Some(&"e"));
        assert_eq!(map.len(), 3);

        let mut order = VecDeque::from([0, 2, 1, 4]);
        remap_deque_after_remove(&mut order, 1);
        assert_eq!(order, VecDeque::from([0, 1, 3]));
    }

    #[test]
    fn fit_rect_no_upscale_keeps_small_images_native_size() {
        let bounds = Rect { x: 0, y: 0, w: 1000, h: 800 };
        let (x, y, w, h) = fit_rect_centered_f32(bounds, 128.0, 64.0, false);
        assert_eq!((w, h), (128.0, 64.0));
        assert_eq!((x, y), (436.0, 368.0));

        // Large image still downscales to fit
        let (_, _, lw, lh) = fit_rect_centered_f32(bounds, 2000.0, 1000.0, false);
        assert_eq!((lw, lh), (1000.0, 500.0));

        // Thumbnails still upscale when allow_upscale = true
        let (_, _, tw, th) = fit_rect_centered_f32(bounds, 100.0, 100.0, true);
        assert_eq!((tw, th), (800.0, 800.0));
    }

    #[test]
    fn animated_webp_header_detection() {
        let mut anim = *b"RIFF\x00\x00\x00\x00WEBPVP8X\x0a\x00\x00\x00\x02\x00\x00\x00";
        assert!(is_animated_webp_header(&anim));
        anim[20] = 0x10; // alpha only, no animation bit
        assert!(!is_animated_webp_header(&anim));
        let static_vp8 = b"RIFF\x00\x00\x00\x00WEBPVP8 \x0a\x00\x00\x00\x02\x00\x00\x00";
        assert!(!is_animated_webp_header(static_vp8));
    }

    #[test]
    fn normalize_delay_clamping() {
        assert_eq!(
            normalize_frame_delay(image::Delay::from_numer_denom_ms(0, 1), true),
            Duration::from_millis(100)
        );
        assert_eq!(
            normalize_frame_delay(image::Delay::from_numer_denom_ms(10, 1), true),
            Duration::from_millis(100)
        );
        assert_eq!(
            normalize_frame_delay(image::Delay::from_numer_denom_ms(50, 1), true),
            Duration::from_millis(50)
        );
        assert_eq!(
            normalize_frame_delay(image::Delay::from_numer_denom_ms(10, 1), false),
            Duration::from_millis(16)
        );
        assert_eq!(
            normalize_frame_delay(image::Delay::from_numer_denom_ms(33, 1), false),
            Duration::from_millis(33)
        );
    }

    #[test]
    fn trash_helpers_encode_and_format() {
        assert_eq!(
            trash_encode_path(Path::new("/home/shorin/my pic.png")),
            "/home/shorin/my%20pic.png"
        );
        assert_eq!(format_trash_timestamp(0), "1970-01-01T00:00:00");
    }

    #[test]
    fn remap_by_indices_moves_unchanged_and_drops_removed_or_modified() {
        let mut map = HashMap::from([(0, "a"), (1, "b"), (2, "c"), (3, "d")]);
        // 0 -> 1 (shifted by insert at 0), 1 -> None (modified), 2 -> 3, 3 -> None (removed)
        let index_map = [Some(1), None, Some(3), None];
        remap_map_by_indices(&mut map, &index_map);
        assert_eq!(map.get(&1), Some(&"a"));
        assert_eq!(map.get(&3), Some(&"c"));
        assert_eq!(map.len(), 2);

        let mut order = VecDeque::from([3, 0, 1, 2]);
        remap_deque_by_indices(&mut order, &index_map);
        assert_eq!(order, VecDeque::from([1, 3]));
    }

    #[test]
    fn watchable_name_filters_temp_and_non_images() {
        assert!(is_watchable_name(OsStr::new("photo.png"), None));
        assert!(is_watchable_name(OsStr::new("PHOTO.WEBP"), None));
        assert!(!is_watchable_name(OsStr::new("notes.txt"), None));
        assert!(!is_watchable_name(OsStr::new(".simv-123-0"), None));
        assert!(!is_watchable_name(OsStr::new(".simv-123-0.png"), None));
        assert!(is_watchable_name(OsStr::new("alias"), Some(OsStr::new("alias"))));
        assert!(!is_watchable_name(OsStr::new("other"), Some(OsStr::new("alias"))));
    }

    #[test]
    fn dir_watcher_detects_create_rename_modify_delete_and_ignores_non_images() {
        let dir = test_dir("watcher");
        let (tx, rx) = mpsc::channel::<DirChange>();
        let watcher = DirWatcher::new(dir.clone(), None, 1, move |c| tx.send(c).is_ok()).unwrap();

        // Non-image files must not trigger events.
        std::fs::write(dir.join("notes.txt"), b"hello").unwrap();
        std::fs::write(dir.join(".simv-999-0.png"), b"tmp").unwrap();
        assert!(rx.recv_timeout(Duration::from_millis(200)).is_err());

        // Creating a PNG triggers a debounced event with modified containing the file.
        let p1 = dir.join("a.png");
        std::fs::write(&p1, b"v1").unwrap();
        let ev = rx.recv_timeout(Duration::from_secs(2)).expect("expected create event");
        assert_eq!(ev.generation, 1);
        assert!(!ev.all_dirty);
        assert!(ev.modified.contains(&OsString::from("a.png")));

        // Atomic rename from non-image temp into .jpg triggers IN_MOVED_TO.
        let tmp = dir.join("download.part");
        let p2 = dir.join("b.jpg");
        std::fs::write(&tmp, b"jpg").unwrap();
        std::fs::rename(&tmp, &p2).unwrap();
        let ev = rx.recv_timeout(Duration::from_secs(2)).expect("expected rename event");
        assert!(ev.modified.contains(&OsString::from("b.jpg")));

        // Overwriting an existing PNG triggers IN_CLOSE_WRITE with modified.
        std::fs::write(&p1, b"v2").unwrap();
        let ev = rx.recv_timeout(Duration::from_secs(2)).expect("expected modify event");
        assert!(ev.modified.contains(&OsString::from("a.png")));

        // Deleting a PNG triggers an event.
        std::fs::remove_file(&p2).unwrap();
        let ev = rx.recv_timeout(Duration::from_secs(2)).expect("expected delete event");
        assert_eq!(ev.generation, 1);

        // Switching watched directory updates generation and watches the new directory.
        let dir2 = test_dir("watcher2");
        watcher.watch(dir2.clone(), None, 2);
        // Give watcher thread a brief moment to apply Watch command.
        thread::sleep(Duration::from_millis(30));
        std::fs::write(dir2.join("c.webp"), b"webp").unwrap();
        let ev = rx.recv_timeout(Duration::from_secs(2)).expect("expected dir2 event");
        assert_eq!(ev.generation, 2);
        assert!(ev.modified.contains(&OsString::from("c.webp")));

        // Deleting the watched directory emits an event without panicking or spinning.
        std::fs::remove_dir_all(&dir2).unwrap();
        let ev = rx.recv_timeout(Duration::from_secs(2)).expect("expected delete_self event");
        assert_eq!(ev.generation, 2);
        assert!(ev.all_dirty);

        drop(watcher);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
