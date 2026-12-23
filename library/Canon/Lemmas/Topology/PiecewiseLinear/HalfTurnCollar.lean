/-
Coordinates along the band of the half-turn triangle.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.HalfTurnTriangle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Coordinates along the band of the half-turn triangle

A point of four-space has a position `base` in the plane of the triangle and two coordinates
`across` it.  On each half `0 ≤ σ * re` of the plane the band is the real axis of the coordinate
`sideCoord σ` across it, which is `across` times the exponential of `sideRatio σ`.  The triangle
and one of the two wings of the band are the zero set of `wingBelow σ` or `wingAbove σ`.

* `Geometry.SimplicialComplex.HalfTurnTriangle.mem_polyhedron_iff`: the polyhedron in these
  coordinates.
* `Geometry.SimplicialComplex.HalfTurnTriangle.sideRatio_top`: at the top the logarithm of the
  quotient is `∓ π i / 2`.
-/

noncomputable section

namespace Geometry.SimplicialComplex.HalfTurnTriangle

open Set Topology Filter Complex

/-- The position in the plane of the triangle. -/
def base (e : Fin 4 → ℝ) : ℂ :=
  ⟨e 0 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3, e 1 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3⟩

/-- The two coordinates across the plane of the triangle. -/
def across (e : Fin 4 → ℝ) : ℂ :=
  ⟨(e 0 + e 1 + e 2 - 1) / 3, e 3⟩

/-- The point of the plane of the triangle at a position. -/
def planePt (w : ℂ) : Fin 4 → ℝ :=
  lift ![w.re, w.im, 0, 0]

theorem base_lift (q : Fin 4 → ℝ) : base (lift q) = ⟨q 0, q 1⟩ := by
  apply Complex.ext <;> simp [base, lift_apply] <;> ring

theorem across_lift (q : Fin 4 → ℝ) : across (lift q) = ⟨q 2, q 3⟩ := by
  apply Complex.ext <;> simp [across, lift_apply]
  ring

theorem lift_base_across (e : Fin 4 → ℝ) :
    lift ![(base e).re, (base e).im, (across e).re, (across e).im] = e := by
  rw [lift_apply]
  ext l
  fin_cases l <;> simp [base, across]
  all_goals ring

theorem eq_planePt {e : Fin 4 → ℝ} (h : across e = 0) : e = planePt (base e) := by
  conv_lhs => rw [← lift_base_across e]
  simp [planePt, h]

theorem base_planePt (w : ℂ) : base (planePt w) = w := by simp [planePt, base_lift]

theorem across_planePt (w : ℂ) : across (planePt w) = 0 := by
  simp [planePt, across_lift, Complex.ext_iff]

theorem continuous_planePt : Continuous planePt := by
  refine lift.continuous_of_finiteDimensional.comp (continuous_pi fun l => ?_)
  fin_cases l <;> simp <;> fun_prop

theorem continuous_base : Continuous base := by
  have : base = fun e => ((e 0 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3 : ℝ) : ℂ) +
      ((e 1 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3 : ℝ) : ℂ) * I := by
    funext e; apply Complex.ext <;> simp [base]
  rw [this]; fun_prop

theorem continuous_across : Continuous across := by
  have : across = fun e => (((e 0 + e 1 + e 2 - 1) / 3 : ℝ) : ℂ) + ((e 3 : ℝ) : ℂ) * I := by
    funext e; apply Complex.ext <;> simp [across]
  rw [this]; fun_prop

/-! ### The triangle -/

/-- The triGauge of the triangle about its centre. -/
def triGauge (w : ℂ) : ℝ :=
  max (-3 * w.re) (max (-3 * w.im) (3 * (w.re + w.im)))

theorem continuous_triGauge : Continuous triGauge := by unfold triGauge; fun_prop

theorem triGauge_le_iff {w : ℂ} {a : ℝ} :
    triGauge w ≤ a ↔ -3 * w.re ≤ a ∧ -3 * w.im ≤ a ∧ 3 * (w.re + w.im) ≤ a := by
  simp [triGauge]

theorem triGauge_bounds (w : ℂ) : |w.re| ≤ 2 / 3 * triGauge w ∧ |w.im| ≤ 2 / 3 * triGauge w := by
  obtain ⟨h1, h2, h3⟩ := triGauge_le_iff.1 (le_refl (triGauge w))
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem triGauge_nonneg (w : ℂ) : 0 ≤ triGauge w := by
  linarith [triGauge_bounds w, abs_nonneg w.re]

theorem triGauge_smul {c : ℝ} (hc : 0 ≤ c) (w : ℂ) : triGauge (c • w) = c * triGauge w := by
  simp [triGauge, mul_max_of_nonneg, hc]
  congr 1 <;> [ring; (congr 1 <;> ring)]

theorem triGauge_pos {w : ℂ} (hw : w ≠ 0) : 0 < triGauge w := by
  refine lt_of_not_ge fun h => hw ?_
  obtain ⟨h1, h2⟩ := triGauge_bounds w
  exact Complex.ext (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
    (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))

theorem convex_triGauge_le (a : ℝ) : Convex ℝ {w : ℂ | triGauge w ≤ a} := by
  intro x hx y hy p q hp hq hpq
  obtain ⟨x1, x2, x3⟩ := triGauge_le_iff.1 hx
  obtain ⟨y1, y2, y3⟩ := triGauge_le_iff.1 hy
  refine triGauge_le_iff.2 ⟨?_, ?_, ?_⟩ <;>
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul] <;> nlinarith

theorem convex_triGauge_lt : Convex ℝ {w : ℂ | triGauge w < 1} := by
  intro x hx y hy p q hp hq hpq
  have hm : max (triGauge x) (triGauge y) < 1 := max_lt hx hy
  exact (show triGauge _ ≤ _ from convex_triGauge_le _ (show triGauge x ≤ _ from le_max_left _ _)
    (show triGauge y ≤ _ from le_max_right _ _) hp hq hpq).trans_lt hm

theorem mem_facet_iff {e : Fin 4 → ℝ} : e ∈ facet.space ↔ across e = 0 ∧ triGauge (base e) ≤ 1 := by
  conv_lhs => rw [← lift_base_across e]
  rw [lift_mem_facet_iff, triGauge_le_iff, Complex.ext_iff (z := across e)]
  simp
  constructor
  · rintro ⟨h, h', a, b, c⟩; exact ⟨⟨h, h'⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨h, h'⟩, a, b, c⟩; exact ⟨h, h', by linarith, by linarith, by linarith⟩

theorem mem_boundary_iff {e : Fin 4 → ℝ} :
    e ∈ (facet.boundary 2).space ↔ across e = 0 ∧ triGauge (base e) = 1 := by
  rw [facet, CoordinateSurface.mem_space_boundary_facet, ← facet, mem_facet_iff]
  constructor
  · rintro ⟨⟨h, hg⟩, hb⟩
    refine ⟨h, le_antisymm hg ?_⟩
    have h0 : (e 0 + e 1 + e 2 - 1) / 3 = 0 := by simpa [across] using congrArg Complex.re h
    simp only [triGauge, le_max_iff, base]
    rcases hb with hb | hb | hb
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro ⟨h, hg⟩
    refine ⟨⟨h, hg.le⟩, ?_⟩
    have h0 : (e 0 + e 1 + e 2 - 1) / 3 = 0 := by simpa [across] using congrArg Complex.re h
    simp only [triGauge, base] at hg
    rcases max_choice (-3 * (e 0 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3))
      (max (-3 * (e 1 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3))
        (3 * (e 0 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3 +
          (e 1 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3)))) with h1 | h1 <;> rw [h1] at hg
    · exact Or.inl (by linarith)
    · rcases max_choice (-3 * (e 1 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3))
        (3 * (e 0 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3 +
          (e 1 - 1 / 3 - (e 0 + e 1 + e 2 - 1) / 3))) with h2 | h2 <;> rw [h2] at hg
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))

theorem mem_inner_iff {e : Fin 4 → ℝ} : e ∈ inner ↔ across e = 0 ∧ triGauge (base e) < 1 := by
  rw [inner_eq, Set.mem_sdiff, mem_facet_iff, mem_boundary_iff]
  grind

/-- A boundary point near the vertical axis is far from the horizontal one. -/
theorem rim_far {w : ℂ} (hw : triGauge w = 1) (h : |w.re| ≤ 1 / 8) : 5 / 24 ≤ |w.im| := by
  have h' := abs_le.1 h
  simp only [triGauge] at hw
  rcases max_choice (-3 * w.re) (max (-3 * w.im) (3 * (w.re + w.im))) with h1 | h1 <;>
    rw [h1] at hw
  · linarith
  · rcases max_choice (-3 * w.im) (3 * (w.re + w.im)) with h2 | h2 <;> rw [h2] at hw
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)

/-! ### The coordinate of a side -/

/-- The coefficient that makes the coordinate of a side a rotation near the vertical axis. -/
def knob (v : ℝ) : ℝ :=
  max (-1) (min 1 (6 * v))

/-- The coordinate across the triangle in which the band is real, for the side `σ`. -/
def sideCoord (σ : ℝ) (e : Fin 4 → ℝ) : ℂ :=
  let r := (across e).re + σ * (across e).im
  let h := (across e).im - σ * crease r (base e).im
  ⟨r + σ * knob (base e).im * h, h⟩

theorem continuous_sideCoord (σ : ℝ) : Continuous (sideCoord σ) := by
  have h0 := continuous_base; have h1 := continuous_across
  let r := fun e => (across e).re + σ * (across e).im
  let h := fun e => (across e).im - σ * crease (r e) (base e).im
  have : sideCoord σ = fun e => ((r e + σ * knob (base e).im * h e : ℝ) : ℂ) + (h e : ℂ) * I := by
    funext e; apply Complex.ext <;> simp [sideCoord, r, h]
  rw [this]
  simp only [r, h, crease, knob]
  fun_prop

/-- The point of the band of the side `σ` at a position and a height. -/
def bandPt (σ : ℝ) (w : ℂ) (r : ℝ) : Fin 4 → ℝ :=
  lift ![w.re, w.im, r - crease r w.im, σ * crease r w.im]

theorem base_bandPt (σ : ℝ) (w : ℂ) (r : ℝ) : base (bandPt σ w r) = w := by
  simp [bandPt, base_lift]

theorem bandPt_zero (σ : ℝ) (w : ℂ) : bandPt σ w 0 = planePt w := by
  simp [bandPt, planePt, crease_zero]

theorem continuous_bandPt (σ : ℝ) : Continuous fun p : ℂ × ℝ => bandPt σ p.1 p.2 := by
  refine lift.continuous_of_finiteDimensional.comp (continuous_pi fun l => ?_)
  fin_cases l <;> simp [crease] <;> fun_prop

theorem sideCoord_bandPt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : ℂ) (r : ℝ) :
    sideCoord σ (bandPt σ w r) = r := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e : r - crease r w.im + σ * (σ * crease r w.im) = r := by
    rw [← mul_assoc, hσ2]; ring
  apply Complex.ext <;> simp [sideCoord, bandPt, base_lift, across_lift, e]

theorem eq_bandPt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ} (h : (sideCoord σ e).im = 0) :
    e = bandPt σ (base e) (sideCoord σ e).re := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  simp only [sideCoord] at h
  have e1 : (sideCoord σ e).re = (across e).re + σ * (across e).im := by
    simp only [sideCoord]; rw [h]; ring
  rw [e1]
  conv_lhs => rw [← lift_base_across e]
  refine congrArg lift (funext fun l => ?_)
  fin_cases l <;> simp
  · linear_combination (-σ) * h - (crease ((across e).re + σ * (across e).im) (base e).im) * hσ2
  · linarith

theorem crease_of_nonpos {z v : ℝ} (hv : v ≤ 0) : crease z v = 0 := by unfold crease; grind

theorem crease_of_abs_le {z v : ℝ} (h : |z| ≤ v) : crease z v = z := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold crease; grind

theorem exists_crease_eq (z v : ℝ) : ∃ κ ∈ Icc (0 : ℝ) 1, crease z v = κ * z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp, by simp [crease_zero]⟩
  refine ⟨crease z v / z, ?_, (div_mul_cancel₀ _ hz).symm⟩
  rcases hz.lt_or_gt with h | h
  · have : z ≤ crease z v ∧ crease z v ≤ 0 := by unfold crease; grind
    exact ⟨div_nonneg_of_nonpos this.2 h.le, (div_le_one_of_neg h).2 this.1⟩
  · have : 0 ≤ crease z v ∧ crease z v ≤ z := by unfold crease; grind
    exact ⟨div_nonneg this.1 h.le, (div_le_one h).2 this.2⟩

theorem sideCoord_zero {σ : ℝ} {e : Fin 4 → ℝ} (h : across e = 0) : sideCoord σ e = 0 := by
  simp [sideCoord, h, crease_zero, Complex.ext_iff]

/-- The coordinate of a side is never opposite to the coordinates across. -/
theorem div_mem_slitPlane {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ} (h : across e ≠ 0) :
    sideCoord σ e / across e ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! hne
  obtain ⟨hre, him⟩ := hne
  set l := -(sideCoord σ e / across e).re
  have hl : 0 ≤ l := neg_nonneg.2 hre
  have e0 : sideCoord σ e = ((-l : ℝ) : ℂ) * across e := by
    rw [show ((-l : ℝ) : ℂ) = sideCoord σ e / across e from
        Complex.ext (by simp [l]) (by simp [him]),
      div_mul_cancel₀ _ h]
  obtain ⟨κ, ⟨k0, k1⟩, hκ⟩ := exists_crease_eq ((across e).re + σ * (across e).im) (base e).im
  have e1 := congrArg Complex.re e0
  have e2 := congrArg Complex.im e0
  simp [sideCoord, hκ] at e1 e2
  set z := (across e).re
  set y := (across e).im
  set k := knob (base e).im
  have hk : -1 ≤ k ∧ k ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hz : z * (1 + l) = -σ * y * (1 - k * l) := by linear_combination e1 - σ * k * e2
  have hy : y * ((1 + l) ^ 2 - κ * l * (1 + k)) = 0 := by
    linear_combination (1 + l) * e2 + σ * κ * hz +
      (-(κ * y * (1 - k * l)) + κ * y * (1 + l)) * hσ2
  have hpos : 0 < (1 + l) ^ 2 - κ * l * (1 + k) := by
    nlinarith [mul_le_mul (mul_le_of_le_one_left hl k1) (by linarith : 1 + k ≤ 2) (by linarith) hl]
  have hy0 : y = 0 := (mul_eq_zero.1 hy).resolve_right hpos.ne'
  rw [hy0] at hz
  have hz0 : z = 0 := (mul_eq_zero.1 (hz.trans (by ring))).resolve_right (by linarith)
  exact h (Complex.ext hz0 hy0)

/-- The logarithm of the quotient of the coordinate of a side by the coordinates across. -/
def sideRatio (σ : ℝ) (e : Fin 4 → ℝ) : ℂ :=
  Complex.log (sideCoord σ e / across e)

theorem continuousOn_sideRatio {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (sideRatio σ) {e | across e ≠ 0} :=
  ((continuous_sideCoord σ).continuousOn.div continuous_across.continuousOn fun _ h => h).clog
    fun _ h => div_mem_slitPlane hσ h

theorem sideCoord_eq_mul_exp {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ} (h : across e ≠ 0) :
    sideCoord σ e = across e * exp (sideRatio σ e) := by
  rw [sideRatio, exp_log (slitPlane_ne_zero (div_mem_slitPlane hσ h)), mul_div_cancel₀ _ h]

/-- At the bottom the coordinates agree. -/
theorem sideCoord_bottom {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ}
    (hv : (base e).im ≤ -(1 / 6)) : sideCoord σ e = across e := by
  have hk : knob (base e).im = -1 := by unfold knob; grind
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  apply Complex.ext <;> simp [sideCoord, hk, crease_of_nonpos (show (base e).im ≤ 0 by linarith)]

/-- At the top the coordinate of a side is a quarter turn of the coordinates across. -/
theorem sideCoord_top {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ} (hv : 1 / 6 ≤ (base e).im)
    (hsmall : |(across e).re + σ * (across e).im| ≤ 1 / 6) :
    sideCoord σ e = -(σ * I) * across e := by
  have hk : knob (base e).im = 1 := by unfold knob; grind
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  apply Complex.ext <;> simp [sideCoord, hk, crease_of_abs_le (hsmall.trans hv)]
  · linear_combination -((across e).re + σ * (across e).im) * hσ2
  · linear_combination -(across e).im * hσ2

theorem sideRatio_bottom {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ} (h : across e ≠ 0)
    (hv : (base e).im ≤ -(1 / 6)) : sideRatio σ e = 0 := by
  rw [sideRatio, sideCoord_bottom hσ hv, div_self h, log_one]

theorem sideRatio_top {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ} (h : across e ≠ 0)
    (hv : 1 / 6 ≤ (base e).im) (hsmall : |(across e).re + σ * (across e).im| ≤ 1 / 6) :
    sideRatio σ e = -(σ * (Real.pi / 2)) * I := by
  rw [sideRatio, sideCoord_top hσ hv hsmall, mul_div_assoc, div_self h, mul_one]
  rcases hσ with rfl | rfl <;> simp [log_I, log_neg_I]

/-- The pairs are the band points of opposite heights. -/
theorem pair_eq_bandPt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} {s : ℝ} (hs : 0 < s)
    (h : 0 < σ * w.re ∨ w.im ≤ 0 ∨ s ≤ w.im) :
    pair (planePt w) s = s(bandPt σ w s, bandPt σ w (-s)) := by
  have hh : hor (planePt w) = w.re ∧ ver (planePt w) = w.im := by
    simp [hor, ver, planePt, lift_apply]
  rw [pair, hh.1, hh.2]
  simp only [bandPt, crease_neg, crease_eq_turn hs]
  by_cases h0 : 0 ≤ w.re
  · rw [if_pos h0]
    rcases hσ with rfl | rfl
    · simp; ring_nf; simp
    · rcases h with h | h | h
      · exact absurd h (by linarith)
      · simp [turn, h]
      · rw [Sym2.eq_swap]; simp [turn, h, le_of_lt hs]
  · rw [if_neg h0]
    rcases hσ with rfl | rfl
    · rcases h with h | h | h
      · exact absurd (by linarith) h0
      · rw [Sym2.eq_swap]; simp [turn, h]
      · simp [turn, h, le_of_lt hs]
    · rw [Sym2.eq_swap]; simp; ring_nf; simp

/-- The polyhedron lies over the triangle, and off it over its boundary. -/
theorem base_of_mem_polyhedron {e : Fin 4 → ℝ} (he : e ∈ polyhedron) :
    triGauge (base e) = 1 ∨ (across e = 0 ∧ triGauge (base e) ≤ 1) := by
  rcases he with he | ⟨y, hy, s, -, hmem⟩
  · exact Or.inr (mem_facet_iff.1 he)
  · obtain ⟨h0, h1⟩ := mem_boundary_iff.1 hy
    rw [← lift_base_across e] at hmem
    obtain ⟨e0, e1⟩ := of_lift_mem_pair hmem
    rw [eq_planePt h0] at e0 e1
    simp [hor, ver, planePt, lift_apply] at e0 e1
    exact Or.inl (by rw [show base e = base y from Complex.ext e0 e1, h1])

/-- The polyhedron on the half of a side: the triangle and, over its boundary, the real axis. -/
theorem mem_polyhedron_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ}
    (hu : -(1 / 8) ≤ σ * (base e).re) (hr : |(sideCoord σ e).re| ≤ 1 / 16) :
    e ∈ polyhedron ↔ (across e = 0 ∧ triGauge (base e) ≤ 1) ∨
      (triGauge (base e) = 1 ∧ (sideCoord σ e).im = 0) := by
  have hcond : ∀ w : ℂ, triGauge w = 1 → -(1 / 8) ≤ σ * w.re → ∀ s : ℝ, s ≤ 1 / 16 →
      0 < σ * w.re ∨ w.im ≤ 0 ∨ s ≤ w.im := fun w hw hwu s hs => by
    by_contra! h
    obtain ⟨h0, h1, h2⟩ := h
    have := rim_far hw (by rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith)
    rw [abs_of_pos h1] at this
    linarith
  constructor
  · intro he
    rcases base_of_mem_polyhedron he with hg | h
    · refine Or.inr ⟨hg, ?_⟩
      rcases he with he | ⟨y, hy, s, ⟨hs0, hs1⟩, hmem⟩
      · rw [sideCoord_zero (mem_facet_iff.1 he).1]; rfl
      obtain ⟨h0, h1⟩ := mem_boundary_iff.1 hy
      rw [eq_planePt h0] at hmem
      rcases hs0.eq_or_lt with rfl | hs
      · rw [pair_zero (mem_facet_iff.2 ⟨across_planePt _, by rw [base_planePt]; exact h1.le⟩),
          Sym2.mem_iff, or_self] at hmem
        rw [hmem, sideCoord_zero (across_planePt _)]; rfl
      have hb : base e = base y := by
        have h' := hmem
        rw [← lift_base_across e] at h'
        obtain ⟨e0, e1⟩ := of_lift_mem_pair h'
        simp [hor, ver, planePt, lift_apply] at e0 e1
        exact Complex.ext e0 e1
      rw [hb] at hu
      rw [pair_eq_bandPt hσ hs (hcond _ h1 hu s hs1), Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl <;> simp [sideCoord_bandPt hσ]
    · exact Or.inl h
  · rintro (h | ⟨hg, him⟩)
    · exact Or.inl (mem_facet_iff.2 h)
    · rcases eq_or_ne (sideCoord σ e).re 0 with h0 | h0
      · rw [eq_bandPt hσ him, h0, bandPt_zero]
        exact Or.inl (mem_facet_iff.2 ⟨across_planePt _, by rw [base_planePt]; exact hg.le⟩)
      refine Or.inr ⟨planePt (base e),
        mem_boundary_iff.2 ⟨across_planePt _, by rw [base_planePt]; exact hg⟩,
        |(sideCoord σ e).re|, ⟨abs_nonneg _, hr⟩, ?_⟩
      rw [pair_eq_bandPt hσ (abs_pos.2 h0) (hcond _ hg hu _ hr), Sym2.mem_iff]
      rcases abs_choice (sideCoord σ e).re with h | h <;> rw [h]
      · exact Or.inl (eq_bandPt hσ him)
      · exact Or.inr (by rw [neg_neg]; exact eq_bandPt hσ him)

/-- The function that vanishes on the triangle and the wing of positive heights. -/
def wingAbove (σ : ℝ) (e : Fin 4 → ℝ) : ℂ :=
  ⟨min (1 - triGauge (base e)) (sideCoord σ e).re, (sideCoord σ e).im⟩

/-- The function that vanishes on the triangle and the wing of negative heights. -/
def wingBelow (σ : ℝ) (e : Fin 4 → ℝ) : ℂ :=
  ⟨max (triGauge (base e) - 1) (sideCoord σ e).re, (sideCoord σ e).im⟩

theorem continuous_wings (σ : ℝ) : Continuous (wingAbove σ) ∧ Continuous (wingBelow σ) := by
  have hg := continuous_triGauge.comp continuous_base
  have hs := continuous_sideCoord σ
  constructor
  · have : wingAbove σ = fun e => ((min (1 - triGauge (base e)) (sideCoord σ e).re : ℝ) : ℂ) +
        ((sideCoord σ e).im : ℂ) * I := by
      funext e; apply Complex.ext <;> simp [wingAbove]
    rw [this]; fun_prop
  · have : wingBelow σ = fun e => ((max (triGauge (base e) - 1) (sideCoord σ e).re : ℝ) : ℂ) +
        ((sideCoord σ e).im : ℂ) * I := by
      funext e; apply Complex.ext <;> simp [wingBelow]
    rw [this]; fun_prop

/-- Off the polyhedron neither function vanishes. -/
theorem wings_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {e : Fin 4 → ℝ}
    (hu : -(1 / 8) ≤ σ * (base e).re) (hr : |(sideCoord σ e).re| ≤ 1 / 16) (he : e ∉ polyhedron) :
    wingAbove σ e ≠ 0 ∧ wingBelow σ e ≠ 0 := by
  rw [mem_polyhedron_iff hσ hu hr, not_or, not_and, not_and] at he
  obtain ⟨hf, hb⟩ := he
  have key : (sideCoord σ e).im = 0 → (sideCoord σ e).re = 0 → across e = 0 := fun h h' => by
    rw [eq_bandPt hσ h, h', bandPt_zero, across_planePt]
  constructor <;> intro h <;>
    have h1 := congrArg Complex.re h <;> have h2 := congrArg Complex.im h <;>
    simp [wingAbove, wingBelow] at h1 h2
  · rcases min_choice (1 - triGauge (base e)) (sideCoord σ e).re with h3 | h3 <;> rw [h3] at h1
    · exact hb (by linarith) h2
    · exact hf (key h2 h1) (by linarith [min_le_left (1 - triGauge (base e)) (sideCoord σ e).re])
  · rcases max_choice (triGauge (base e) - 1) (sideCoord σ e).re with h3 | h3 <;> rw [h3] at h1
    · exact hb (by linarith) h2
    · exact hf (key h2 h1) (by linarith [le_max_left (triGauge (base e) - 1) (sideCoord σ e).re])

/-- Over the inside, near the plane, both functions are the coordinate of the side. -/
theorem wings_eq {σ : ℝ} {e : Fin 4 → ℝ} (h : |(sideCoord σ e).re| ≤ 1 - triGauge (base e)) :
    wingAbove σ e = sideCoord σ e ∧ wingBelow σ e = sideCoord σ e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨Complex.ext (min_eq_right h2) rfl, Complex.ext (max_eq_right (by linarith)) rfl⟩

/-- On the band they are real, of opposite signs on the wings they do not vanish on. -/
theorem wings_rim {σ : ℝ} {e : Fin 4 → ℝ} (hg : triGauge (base e) = 1)
    (him : (sideCoord σ e).im = 0) :
    (wingAbove σ e = ((min 0 (sideCoord σ e).re : ℝ) : ℂ)) ∧
      wingBelow σ e = ((max 0 (sideCoord σ e).re : ℝ) : ℂ) := by
  constructor <;> apply Complex.ext <;> simp [wingAbove, wingBelow, hg, him]

/-- Where the two sides read opposite coordinates, their wings change places. -/
theorem wings_neg {σ : ℝ} {e : Fin 4 → ℝ} (h : sideCoord (-σ) e = -sideCoord σ e) :
    wingAbove (-σ) e = -wingBelow σ e ∧ wingBelow (-σ) e = -wingAbove σ e := by
  constructor <;> apply Complex.ext <;> simp [wingAbove, wingBelow, h]
  · rw [← min_neg_neg, neg_sub]
  · rw [← max_neg_neg, neg_sub]

theorem wings_congr {σ τ : ℝ} {e : Fin 4 → ℝ} (h : sideCoord τ e = sideCoord σ e) :
    wingAbove τ e = wingAbove σ e ∧ wingBelow τ e = wingBelow σ e := by
  simp [wingAbove, wingBelow, h]

end Geometry.SimplicialComplex.HalfTurnTriangle

end
