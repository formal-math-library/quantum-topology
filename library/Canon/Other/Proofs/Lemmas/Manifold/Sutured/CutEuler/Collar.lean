import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# Collars adapted to a cut

Coordinates near the edge of a sutured piece in which a sheet and the sutures are straight: a
collar along the height, in which the value of the sheet map is constant near the rim and the
suture function is constant near the sutures; a window about the rim in the edge, along the
imaginary part of the sheet map; a band about the sutures in the edge, along the suture function;
and a band about the sheet in the open piece.

## Main definitions

* `Canon.Sutured.CutCollar`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A collar of the edge, a window about the rim, a band about the sutures and one about the
sheet, straight for the height, the sheet map and the suture function, with bounded speeds. -/
structure CutCollar (P : Piece N) (φ : N → ℂ) where
  /-- The height reached by the collar. -/
  depth : ℝ
  depth_pos : 0 < depth
  /-- The imaginary part reached by the window. -/
  width : ℝ
  width_pos : 0 < width
  width_lt_one : width < 1
  /-- The suture function reached by the band. -/
  margin : ℝ
  margin_pos : 0 < margin
  margin_le_one : margin ≤ 1
  /-- The collar. -/
  collar : P.edge × Ioo (-1 : ℝ) 1 → N
  isOpenEmbedding_collar : IsOpenEmbedding collar
  collar_zero : ∀ x, collar (x, ⟨0, by norm_num⟩) = x.1
  height_collar : ∀ x t, P.height (collar (x, t)) = depth * t
  mem_range_collar : ∀ z, 0 ≤ P.height z → P.height z < depth → z ∈ range collar
  /-- The window. -/
  window : P.rim φ × Ioo (-1 : ℝ) 1 → P.edge
  isOpenEmbedding_window : IsOpenEmbedding window
  window_zero : ∀ l, (window (l, ⟨0, by norm_num⟩)).1 = l.1
  im_window : ∀ l s, (φ (window (l, s)).1).im = width * s
  re_window_pos : ∀ l s, 0 < (φ (window (l, s)).1).re
  mem_range_window : ∀ x : P.edge, |(φ x.1).im| < width → 0 < (φ x.1).re → x ∈ range window
  apply_collar : ∀ l s (t : Ioo (-1 : ℝ) 1), 0 ≤ t.1 →
    φ (collar (window (l, s), t)) = φ (window (l, s)).1
  gauge_collar : ∀ x (t : Ioo (-1 : ℝ) 1), x ∉ range window → 0 ≤ t.1 →
    width ^ 2 / 2 ≤ Piece.cutGauge φ (collar (x, t))
  /-- The band. -/
  band : P.sutures × Ioo (-1 : ℝ) 1 → P.edge
  isOpenEmbedding_band : IsOpenEmbedding band
  band_zero : ∀ a, (band (a, ⟨0, by norm_num⟩)).1 = a.1
  sign_band : ∀ a s, P.sign (band (a, s)).1 = margin * s
  mem_range_band : ∀ x : P.edge, |P.sign x.1| < margin → x ∈ range band
  apply_band : ∀ a s, (|(φ a.1).im| < width ∧ 0 < (φ a.1).re ∨ band (a, s) ∈ range window) →
    φ (band (a, s)).1 = φ a.1
  sign_collar_eq : ∀ x t, |P.sign x.1| < margin → P.sign (collar (x, t)) = P.sign x.1
  margin_le_sign_collar : ∀ x t, margin ≤ P.sign x.1 → margin / 2 ≤ P.sign (collar (x, t))
  sign_collar_le : ∀ x t, P.sign x.1 ≤ -margin → P.sign (collar (x, t)) ≤ -(margin / 2)
  sign_window_eq : ∀ l s, |P.sign l.1| < margin → P.sign (window (l, s)).1 = P.sign l.1
  margin_le_sign_window : ∀ l s, margin ≤ P.sign l.1 → margin / 2 ≤ P.sign (window (l, s)).1
  sign_window_le : ∀ l s, P.sign l.1 ≤ -margin → P.sign (window (l, s)).1 ≤ -(margin / 2)
  /-- The band of the sheet in the open piece. -/
  sheetBand : {l // l ∈ P.sheet φ ∧ 0 < P.height l} × Ioo (-1 : ℝ) 1 → N
  isOpenEmbedding_sheetBand : IsOpenEmbedding sheetBand
  sheetBand_zero : ∀ l, sheetBand (l, ⟨0, by norm_num⟩) = l.1
  im_sheetBand : ∀ l s, (φ (sheetBand (l, s))).im = width * s
  re_sheetBand_pos : ∀ l s, 0 < (φ (sheetBand (l, s))).re
  mem_range_sheetBand :
    ∀ z, 0 < P.height z → |(φ z).im| < width → 0 < (φ z).re → z ∈ range sheetBand
  height_sheetBand_eq : ∀ l s, P.height l.1 < depth → P.height (sheetBand (l, s)) = P.height l.1
  depth_le_height_sheetBand :
    ∀ l s, depth ≤ P.height l.1 → depth / 2 ≤ P.height (sheetBand (l, s))
  exists_speed : ∀ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∃ C : ℝ,
    (∀ x t t', |f (collar (x, t)) - f (collar (x, t'))| ≤ C * |(t : ℝ) - t'|) ∧
    (∀ l s s' t, |f (collar (window (l, s), t)) - f (collar (window (l, s'), t))| ≤
      C * |(s : ℝ) - s'|) ∧
    (∀ a s s' t, |f (collar (band (a, s), t)) - f (collar (band (a, s'), t))| ≤
      C * |(s : ℝ) - s'|) ∧
    ∀ l s s', |f (sheetBand (l, s)) - f (sheetBand (l, s'))| ≤ C * |(s : ℝ) - s'|

end Canon.Sutured

end
