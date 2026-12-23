import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapFunction

/-!
# Thin gaps

A gap is thin when its height and width are so small that, in a collar adapted to the sheet, the
zeros of its suture function are graphs: over the sheet above half the height, over the sutures
near them, and over the rim away from them. This file has the bounds and what holds at such zeros
below the height.

## Main definitions

* `Canon.Sutured.CutCollar.Bounds.IsGapThin`

## Main results

* `Canon.Sutured.CutCollar.Bounds.exists_isGapThin`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- Along a line of the window followed by one of the collar a small suture function is constant
and a large one stays large, with its sign. -/
theorem sign_line (l : P.rim φ) (s t : Ioo (-1 : ℝ) 1) :
    (|P.sign l.1| < C.margin ∧ P.sign (C.collar (C.window (l, s), t)) = P.sign l.1) ∨
      (C.margin ≤ P.sign l.1 ∧ C.margin / 2 ≤ P.sign (C.collar (C.window (l, s), t))) ∨
      (P.sign l.1 ≤ -C.margin ∧ P.sign (C.collar (C.window (l, s), t)) ≤ -(C.margin / 2)) := by
  rcases lt_or_ge |P.sign l.1| C.margin with h | h
  · exact .inl ⟨h, C.sign_collar_window_eq s t h⟩
  rcases le_abs'.1 h with h' | h'
  · exact .inr (.inr ⟨h', C.sign_le_neg_half_margin s t h'⟩)
  · exact .inr (.inl ⟨h', C.half_margin_le_sign s t h'⟩)

/-- So comparisons of its size with a small level can be made on the rim. -/
theorem lt_abs_sign_line_iff {v : ℝ} (hv : v < C.margin / 2) (l : P.rim φ)
    (s t : Ioo (-1 : ℝ) 1) :
    v < |P.sign (C.collar (C.window (l, s), t))| ↔ v < |P.sign l.1| := by
  have hm := C.margin_pos
  rcases C.sign_line l s t with ⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · exact iff_of_true (lt_of_lt_of_le (hv.trans_le h2) (le_abs_self _))
      (lt_of_lt_of_le (by linarith) (le_abs_self _))
  · exact iff_of_true (lt_of_lt_of_le (by linarith) (neg_le_abs _))
      (lt_of_lt_of_le (by linarith) (neg_le_abs _))

/-- The same for comparisons that allow equality. -/
theorem le_abs_sign_line_iff {v : ℝ} (hv : v ≤ C.margin / 2) (l : P.rim φ)
    (s t : Ioo (-1 : ℝ) 1) :
    v ≤ |P.sign (C.collar (C.window (l, s), t))| ↔ v ≤ |P.sign l.1| := by
  have hm := C.margin_pos
  rcases C.sign_line l s t with ⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · exact iff_of_true ((hv.trans h2).trans (le_abs_self _))
      ((by linarith : v ≤ P.sign l.1).trans (le_abs_self _))
  · exact iff_of_true ((by linarith : v ≤ -P.sign _).trans (neg_le_abs _))
      ((by linarith : v ≤ -P.sign l.1).trans (neg_le_abs _))

/-- The sign is that on the rim. -/
theorem pos_sign_line_iff (l : P.rim φ) (s t : Ioo (-1 : ℝ) 1) :
    0 < P.sign (C.collar (C.window (l, s), t)) ↔ 0 < P.sign l.1 := by
  have hm := C.margin_pos
  rcases C.sign_line l s t with ⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]
  · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (by linarith)

namespace Bounds

variable {C} (B : C.Bounds)

/-- A height and a width so small that the estimates for the gap hold; `L` bounds the speed of the
suture function along the band of the sheet. -/
structure IsGapThin (L c δ : ℝ) : Prop extends B.IsThin c δ where
  one_le : 1 ≤ L
  sign_sheetBand : ∀ l s s', |P.sign (C.sheetBand (l, s)) - P.sign (C.sheetBand (l, s'))| ≤
    L * |(s : ℝ) - s'|
  height_le_half : c ≤ 1 / 2
  height_margin : 32 * B.speed * c ≤ C.margin * C.depth * C.width
  width_band : 288 * B.bound ^ 2 * δ ≤ c ^ 4
  width_slope :
    8 * (3 * L + 36 * B.bound ^ 2 + 12 * B.speed * B.bound) * δ < c ^ 3 * C.width
  width_window : 32 * δ < C.margin * C.width ^ 4
  width_lines : 192 * B.speed * δ < C.margin * C.width ^ 6
  width_depth : 8 * δ * (3 * B.speed + 4 * C.depth) ≤ C.depth * C.width ^ 4
  width_graph : 16 * B.speed * δ * (16 * C.depth + 1) ≤ C.margin * C.width ^ 8 * C.depth
  width_rim : 64 * B.bound ^ 2 * B.speed ^ 2 * δ ≤ c ^ 3 * C.width ^ 2

/-- For a small height every small width is thin for the gap. -/
theorem exists_isGapThin :
    ∃ L c δ₀, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, B.IsGapThin L c δ := by
  have hd := C.depth_pos
  have hw := C.width_pos
  have hm := C.margin_pos
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  have hM : 0 < B.bound := zero_lt_one.trans_le B.one_le_bound
  obtain ⟨L₀, hL⟩ := C.exists_speed _ P.contMDiff_sign
  obtain ⟨c₀, hc₀, hthin⟩ := B.exists_isThin
  set L := max 1 L₀
  have hL0 : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  set c := min (min c₀ (1 / 2)) (C.margin * C.depth * C.width / (32 * B.speed)) with hcdef
  have hc : 0 < c := lt_min (lt_min hc₀ one_half_pos) (by positivity)
  obtain ⟨δ₁, hδ₁, hthin⟩ := hthin c ⟨hc, (min_le_left _ _).trans (min_le_left _ _)⟩
  set Z := 8 * (3 * L + 36 * B.bound ^ 2 + 12 * B.speed * B.bound) with hZ
  have hZ0 : 0 < Z := by positivity
  set δ₀ := min (min (min δ₁ (c ^ 4 / (288 * B.bound ^ 2)))
      (min (c ^ 3 * C.width / (2 * Z)) (C.margin * C.width ^ 4 / 64)))
    (min (min (C.margin * C.width ^ 6 / (384 * B.speed))
        (C.depth * C.width ^ 4 / (8 * (3 * B.speed + 4 * C.depth))))
      (min (C.margin * C.width ^ 8 * C.depth / (16 * B.speed * (16 * C.depth + 1)))
        (c ^ 3 * C.width ^ 2 / (64 * B.bound ^ 2 * B.speed ^ 2))))
  refine ⟨L, c, δ₀, by positivity, fun δ hδ => ?_⟩
  have h := hδ.2
  simp only [δ₀, le_min_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h
  rw [le_div_iff₀ (by positivity)] at h2 h3 h5 h6 h7 h8
  have hwm : 0 < C.margin * C.width ^ 4 := by positivity
  refine ⟨hthin δ ⟨hδ.1, h1⟩, le_max_left _ _, fun l s s' => (hL.2.2.2 l s s').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)),
    (min_le_left _ _).trans (min_le_right _ _), ?_, by linarith, ?_, by linarith, ?_, by linarith,
    by linarith, by linarith⟩
  · have := min_le_right (min c₀ (1 / 2)) (C.margin * C.depth * C.width / (32 * B.speed))
    rw [← hcdef, le_div_iff₀ (by positivity)] at this
    linarith
  · rw [← hZ]
    linarith [mul_pos (pow_pos hc 3) hw]
  · linarith [mul_pos hm (pow_pos hw 6)]

namespace IsGapThin

variable {B} {L c δ : ℝ} (hB : B.IsGapThin L c δ)
include hB

/-- Below the height the weight is nearly the sum of the gauge and the width. -/
theorem weight_mem_Icc {z : N} (hz : 0 ≤ P.height z) (hh : P.height z ≤ c) :
    cutGauge φ z + δ - cutGauge φ z * P.height z ∈
      Icc ((cutGauge φ z + δ) / 2) (cutGauge φ z + δ) := by
  have hd : 0 ≤ cutGauge φ z := Complex.normSq_nonneg _
  have h := hB.height_le_half
  constructor <;> nlinarith [hB.width_pos]

/-- At a zero the sizes of the two terms agree. -/
theorem abs_sign_mul_weight_eq {z : N} (hz : z ∈ P.gapSurface φ δ) :
    |P.sign z| * (cutGauge φ z + δ - cutGauge φ z * P.height z) =
      P.height z * |(φ z).im| := by
  rw [← abs_of_pos (gapWeight_pos hB.width_pos hz.2.1), ← abs_mul,
    sub_eq_zero.1 hz.2.2, abs_mul, abs_of_nonneg hz.1]

/-- Off the window a zero below the height is very low and has a very small suture function. -/
theorem outside_bounds (hφ : P.IsSheet φ) {x : P.edge} (hx : x ∉ range C.window)
    {t : Ioo (-1 : ℝ) 1} (hz : C.collar (x, t) ∈ P.gapSurface φ δ) (ht : C.depth * t ≤ c) :
    C.depth * t ≤ 2 * δ / C.width ^ 2 ∧
      |P.sign (C.collar (x, t))| ≤ 8 * δ / C.width ^ 4 := by
  have hw := C.width_pos
  set z := C.collar (x, t)
  have hh : P.height z = C.depth * t := C.height_collar x t
  have ht0 : 0 ≤ t.1 := nonneg_of_mul_nonneg_right (hh ▸ hz.1) C.depth_pos
  have hd := C.gauge_collar x t hx ht0
  have hA := (hB.weight_mem_Icc hz.1 (hh ▸ ht)).1
  have hle := hz.2.1
  rw [hh] at hle
  have h1 : C.depth * t ≤ 2 * δ / C.width ^ 2 := by
    rw [le_div_iff₀ (pow_pos hw 2)]
    nlinarith [mul_le_mul_of_nonneg_right hd (mul_nonneg C.depth_pos.le ht0)]
  refine ⟨h1, ?_⟩
  have hi : |(φ z).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (hφ.norm_eq_one z hz.1).le
  have h2 : |P.sign z| * (C.width ^ 2 / 4) ≤ 2 * δ / C.width ^ 2 := by
    refine le_trans ?_ h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      ((hB.abs_sign_mul_weight_eq hz).trans_le ?_)
    · linarith [hB.width_pos]
    · rw [hh]
      exact mul_le_of_le_one_right (mul_nonneg C.depth_pos.le ht0) hi
  rw [le_div_iff₀ (pow_pos hw 2)] at h2
  rw [le_div_iff₀ (pow_pos hw 4)]
  linarith

/-- So a zero below the height with suture function of size at least a quarter of the margin lies
over the window. -/
theorem mem_range_window (hφ : P.IsSheet φ) {x : P.edge} {t : Ioo (-1 : ℝ) 1}
    (hz : C.collar (x, t) ∈ P.gapSurface φ δ) (ht : C.depth * t ≤ c)
    (hs : C.margin / 4 ≤ |P.sign (C.collar (x, t))|) : x ∈ range C.window := by
  by_contra hx
  have h := hs.trans (hB.outside_bounds hφ hx hz ht).2
  rw [le_div_iff₀ (pow_pos C.width_pos 4)] at h
  linarith [hB.width_window]

end IsGapThin

end Bounds

end Canon.Sutured.CutCollar

end
