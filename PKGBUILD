# Maintainer: shorin
pkgname=simv
pkgver=0.2.1
pkgrel=2
pkgdesc="Ultra-lightweight, Wayland-native image viewer"
arch=('x86_64')
license=('MIT')
depends=('wayland' 'libxkbcommon')
optdepends=('libjpeg-turbo: fast JPEG decoding'
            'libwebp: fast WebP decoding'
            'librsvg: SVG support'
            'zenity: choose where to save an image'
            'kdialog: choose where to save an image, instead of zenity'
            'imagemagick: TIFF, TGA, DDS, HDR, EXR, farbfeld, AVIF, HEIC, JXL, RAW and PSD support')
makedepends=('cargo')
options=('!lto' '!debug')

build() {
    cd "$startdir"
    export CARGO_TARGET_DIR="$startdir/target"
    cargo build --release --locked
}

package() {
    cd "$startdir"
    install -Dm755 "target/release/$pkgname" "$pkgdir/usr/bin/$pkgname"
    install -Dm644 "$pkgname.desktop" "$pkgdir/usr/share/applications/$pkgname.desktop"
    install -Dm644 "$pkgname.png" "$pkgdir/usr/share/icons/hicolor/512x512/apps/$pkgname.png"
}
