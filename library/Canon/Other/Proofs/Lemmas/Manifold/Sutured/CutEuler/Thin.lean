import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# Thin cuts

For a collar adapted to a sheet there are bounds on the speeds of the three functions of a cut,
and for each small height every small width is thin: below the height the cut is a graph over the
edge on which its suture function crosses zero once along each line of the window and of the band.

## Main definitions

* `Canon.Sutured.CutCollar.Bounds`, `Canon.Sutured.CutCollar.Bounds.IsThin`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The edge lies on the unit circle. -/
theorem norm_eq_one (hφ : P.IsSheet φ) (x : P.edge) : ‖φ x.1‖ = 1 :=
  hφ.norm_eq_one _ (le_of_eq (Eq.symm x.2))

/-- At a non-negative level the collar is in the piece. -/
theorem height_nonneg (x : P.edge) {t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    0 ≤ P.height (C.collar (x, t)) := by
  rw [C.height_collar]
  exact mul_nonneg C.depth_pos.le ht

/-- The window is where the imaginary part is small and the real part positive. -/
theorem mem_range_window_iff (x : P.edge) :
    x ∈ range C.window ↔ |(φ x.1).im| < C.width ∧ 0 < (φ x.1).re := by
  refine ⟨?_, fun h => C.mem_range_window x h.1 h.2⟩
  rintro ⟨⟨l, s⟩, rfl⟩
  refine ⟨?_, C.re_window_pos l s⟩
  rw [C.im_window, abs_mul, abs_of_pos C.width_pos]
  exact mul_lt_of_lt_one_right C.width_pos (abs_lt.2 ⟨s.2.1, s.2.2⟩)

/-- On the window the sheet map is constant along the collar. -/
theorem apply_collar_of_mem {x : P.edge} (hx : x ∈ range C.window) {t : Ioo (-1 : ℝ) 1}
    (ht : 0 ≤ t.1) : φ (C.collar (x, t)) = φ x.1 := by
  obtain ⟨⟨l, s⟩, rfl⟩ := hx
  exact C.apply_collar l s t ht

/-- Off the window the gauge of the edge is bounded below. -/
theorem le_cutGauge_edge {x : P.edge} (hx : x ∉ range C.window) :
    C.width ^ 2 / 2 ≤ cutGauge φ x.1 := by
  have := C.gauge_collar x ⟨0, by norm_num⟩ hx le_rfl
  rwa [C.collar_zero] at this

/-- Bounds on the speeds of the three functions of a cut along the lines of the collar, and on the
suture function on the piece. -/
structure Bounds where
  /-- The speed. -/
  speed : ℝ
  one_le_speed : 1 ≤ speed
  /-- The bound on the suture function. -/
  bound : ℝ
  one_le_bound : 1 ≤ bound
  abs_sign_le : ∀ z, 0 ≤ P.height z → |P.sign z| ≤ bound
  gauge_collar : ∀ x t t', |cutGauge φ (C.collar (x, t)) - cutGauge φ (C.collar (x, t'))| ≤
    speed * |(t : ℝ) - t'|
  im_collar : ∀ x t t', |(φ (C.collar (x, t))).im - (φ (C.collar (x, t'))).im| ≤
    speed * |(t : ℝ) - t'|
  sign_collar : ∀ x t t', |P.sign (C.collar (x, t)) - P.sign (C.collar (x, t'))| ≤
    speed * |(t : ℝ) - t'|
  sign_window : ∀ l s s' t, |P.sign (C.collar (C.window (l, s), t)) -
    P.sign (C.collar (C.window (l, s'), t))| ≤ speed * |(s : ℝ) - s'|
  gauge_band : ∀ a s s' t, |cutGauge φ (C.collar (C.band (a, s), t)) -
    cutGauge φ (C.collar (C.band (a, s'), t))| ≤ speed * |(s : ℝ) - s'|
  im_band : ∀ a s s' t, |(φ (C.collar (C.band (a, s), t))).im -
    (φ (C.collar (C.band (a, s'), t))).im| ≤ speed * |(s : ℝ) - s'|
  height_sheetBand : ∀ l s s', |P.height (C.sheetBand (l, s)) - P.height (C.sheetBand (l, s'))| ≤
    speed * |(s : ℝ) - s'|

/-- The bounds exist. -/
theorem nonempty_bounds (hφ : P.IsSheet φ) : Nonempty C.Bounds := by
  obtain ⟨Cd, hd⟩ := C.exists_speed _ (contMDiff_cutGauge hφ.contMDiff)
  obtain ⟨Cu, hu⟩ := C.exists_speed (fun z => (φ z).im)
    (Complex.imCLM.contMDiff.comp hφ.contMDiff)
  obtain ⟨Cs, hs⟩ := C.exists_speed _ P.contMDiff_sign
  obtain ⟨Ch, hh⟩ := C.exists_speed _ P.isCompactSide.contMDiff
  obtain ⟨M, hM⟩ := P.isCompact_side.exists_bound_of_continuousOn P.continuous_sign.continuousOn
  set K := max (max 1 Cd) (max (max Cu Cs) Ch)
  have h : ∀ {c a b : ℝ}, c ≤ K → a ≤ c * |b| → a ≤ K * |b| := fun hc ha =>
    ha.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  exact ⟨{
    speed := K
    one_le_speed := le_trans (le_max_left _ _) (le_max_left _ _)
    bound := max 1 M
    one_le_bound := le_max_left _ _
    abs_sign_le := fun z hz => (hM z hz).trans (le_max_right _ _)
    gauge_collar := fun x t t' => h (by simp [K]) (hd.1 x t t')
    im_collar := fun x t t' => h (by simp [K]) (hu.1 x t t')
    sign_collar := fun x t t' => h (by simp [K]) (hs.1 x t t')
    sign_window := fun l s s' t => h (by simp [K]) (hs.2.1 l s s' t)
    gauge_band := fun a s s' t => h (by simp [K]) (hd.2.2.1 a s s' t)
    im_band := fun a s s' t => h (by simp [K]) (hu.2.2.1 a s s' t)
    height_sheetBand := fun l s s' => h (by simp [K]) (hh.2.2.2 l s s') }⟩

namespace Bounds

variable {C} (B : C.Bounds)

/-- A height and a width so small that the estimates for the cut hold. -/
structure IsThin (c ε : ℝ) : Prop where
  width_pos : 0 < ε
  height_pos : 0 < c
  height_lt_depth : 2 * c ≤ C.depth
  height_speed : 8 * B.speed * c ≤ C.depth * C.width ^ 2
  width_height : 256 * ε ≤ c * C.width ^ 2
  width_margin : 256 * ε ≤ C.margin * C.width ^ 3
  width_margin_four : 16 * ε ≤ C.margin * C.width ^ 4
  width_margin_six : 100 * B.speed * ε ≤ C.margin * C.width ^ 6
  width_cube : 1024 * B.bound ^ 2 * ε < c ^ 3
  width_deep : ∀ v, 0 ≤ v → v ^ 3 ≤ 8 * ε / C.margin →
    v ≤ 1 / 2 ∧ 4 * B.speed * v * (8 / (C.margin * C.width) + 2 / C.depth) ≤ 1
  width_sheet : 64 * B.speed ^ 2 * ε ≤ c ^ 3 * C.width ^ 2

/-- For each small height every small width is thin. -/
theorem exists_isThin :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, B.IsThin c ε := by
  have hd := C.depth_pos
  have hw := C.width_pos
  have hm := C.margin_pos
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  have hM : 0 < B.bound := zero_lt_one.trans_le B.one_le_bound
  refine ⟨min (C.depth / 2) (C.depth * C.width ^ 2 / (8 * B.speed)),
    lt_min (half_pos hd) (by positivity), fun c ⟨hc0, hcle⟩ => ?_⟩
  set A := 4 * B.speed * (8 / (C.margin * C.width) + 2 / C.depth)
  have hA : 0 < A := by positivity
  set η := min (1 / 2) (1 / A)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  set ε₀ := min (min (min (c * C.width ^ 2 / 256) (C.margin * C.width ^ 3 / 256))
    (min (C.margin * C.width ^ 4 / 16) (C.margin * C.width ^ 6 / (100 * B.speed))))
    (min (min (c ^ 3 / (2048 * B.bound ^ 2)) (η ^ 3 * C.margin / 8))
      (c ^ 3 * C.width ^ 2 / (64 * B.speed ^ 2)))
  refine ⟨ε₀, by positivity, fun ε hε => ?_⟩
  have h := hε.2
  simp only [ε₀, le_min_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  refine ⟨hε.1, hc0, ?_, ?_, by linarith, by linarith, by linarith, ?_, ?_, fun v hv hv3 => ?_, ?_⟩
  · linarith [hcle.trans (min_le_left _ _)]
  · have := hcle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  · rw [le_div_iff₀ (by positivity)] at h4
    linarith
  · rw [le_div_iff₀ (by positivity)] at h5
    nlinarith [hε.1, pow_pos hM 2]
  · have hvη : v ≤ η := by
      refine le_of_pow_le_pow_left₀ three_ne_zero hη.le (hv3.trans ?_)
      rw [div_le_iff₀ hm]
      linarith
    refine ⟨hvη.trans (min_le_left _ _), ?_⟩
    have : v * A ≤ 1 := (le_div_iff₀ hA).1 (hvη.trans (min_le_right _ _))
    linarith [show 4 * B.speed * v * (8 / (C.margin * C.width) + 2 / C.depth) = v * A by
      simp only [A]; ring]
  · rw [le_div_iff₀ (by positivity)] at h7
    linarith

end Bounds

end Canon.Sutured.CutCollar

end
