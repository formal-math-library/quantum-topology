/-
Real profiles for heights and fields near the boundary of a sutured manifold.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Profiles near the boundary of a sutured manifold

Near the boundary the height of a balanced diagram is `g t - x m t` and the field is
`(-lam t) ∂ₓ + chi t ∂ₜ`, where `x ≥ 0` is the distance to the boundary and `t` the coordinate
across the annuli, saturated far from them.  The real functions are chosen so that the height
increases along the field except on the two edges `x = 0`, `t = ±1`.

## Main definitions

* `Sutured.Profile.saturate`, `rise`, `slope`, `outward`, `band`: the functions.

## Main results

* `Sutured.Profile.exists_pos_increase`: the height increases along the field off the edges.
* `Sutured.Profile.abs_height_lt_one`: the height lies strictly between `-1` and `1` off the
  boundary.
-/

open scoped ContDiff
open Real Set

noncomputable section

namespace Sutured.Profile

/-! ### The derivative of the smooth transition -/

/-- The derivative of `expNegInvGlue` at a positive point. -/
theorem hasDerivAt_expNegInvGlue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h : HasDerivAt (fun y : ℝ => exp (-y⁻¹)) (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    simpa using ((hasDerivAt_inv hx.ne').neg).exp
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => by
    simp [expNegInvGlue, not_le.2 hy])

/-- The smooth transition has positive derivative between `0` and `1`. -/
theorem deriv_smoothTransition_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < deriv smoothTransition x := by
  have hy : 0 < 1 - x := sub_pos.2 h1
  have ha := hasDerivAt_expNegInvGlue h0
  have hb : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ * -1) x :=
    (hasDerivAt_expNegInvGlue hy).comp x (by simpa using (hasDerivAt_id x).const_sub 1)
  have hd := smoothTransition.pos_denom x
  have h : HasDerivAt smoothTransition _ x := ha.fun_div (ha.fun_add hb) hd.ne'
  rw [h.deriv]
  have pa := expNegInvGlue.pos_of_pos h0
  have pb := expNegInvGlue.pos_of_pos hy
  refine div_pos ?_ (by positivity)
  have p : 0 < exp (-x⁻¹) * (x ^ 2)⁻¹ * expNegInvGlue (1 - x) := by positivity
  have q : 0 < expNegInvGlue x * (exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹) := by positivity
  linarith

/-! ### The functions -/

/-- The height along the boundary: `-1` up to `-1`, increasing to `1` at `1`. -/
def rise (t : ℝ) : ℝ := 2 * smoothTransition ((t + 1) / 2) - 1

/-- The inward derivative of the height, negated: positive above, negative below, and decreasing
at the two edges. -/
def slope (t : ℝ) : ℝ := t / (1 + t ^ 4)

/-- The outward speed of the field: positive beyond the upper edge, negative beyond the lower
one, zero on the annulus. -/
def outward (t : ℝ) : ℝ := expNegInvGlue (t - 1) - expNegInvGlue (-t - 1)

/-- The speed of the field across the annulus: one on it, zero beyond `3/2`. -/
def band (t : ℝ) : ℝ :=
  (1 - smoothTransition (2 * (t - 1))) * (1 - smoothTransition (2 * (-t - 1)))

/-- The coordinate across an annulus, made constant beyond `5/2`. -/
def saturate (t : ℝ) : ℝ :=
  t + smoothTransition (t - 3 / 2) * (2 - t) + smoothTransition (-t - 3 / 2) * (-2 - t)

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  contDiff_id.div (contDiff_const.add (contDiff_id.pow 4)) fun t => by
    have : (0 : ℝ) ≤ (t ^ 2) ^ 2 := sq_nonneg _
    have h : (t : ℝ) ^ 4 = (t ^ 2) ^ 2 := by ring
    linarith

theorem contDiff_outward : ContDiff ℝ ∞ outward :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const))

theorem contDiff_band : ContDiff ℝ ∞ band :=
  (contDiff_const.sub (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))).mul
    (contDiff_const.sub (smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.neg.sub contDiff_const))))

theorem contDiff_saturate : ContDiff ℝ ∞ saturate :=
  (contDiff_id.add ((smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub contDiff_id))).add
    ((smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))

theorem rise_of_le {t : ℝ} (h : t ≤ -1) : rise t = -1 := by
  rw [rise, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem rise_of_ge {t : ℝ} (h : 1 ≤ t) : rise t = 1 := by
  rw [rise, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem rise_zero : rise 0 = 0 := by
  have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  simp only [rise, smoothTransition, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

theorem abs_rise_le (t : ℝ) : |rise t| ≤ 1 := by
  have h0 := smoothTransition.nonneg ((t + 1) / 2)
  have h1 := smoothTransition.le_one ((t + 1) / 2)
  rw [rise, abs_le]
  constructor <;> linarith

theorem monotone_rise : Monotone rise := fun s t h => by
  have := smoothTransition.monotone (show (s + 1) / 2 ≤ (t + 1) / 2 by linarith)
  simp only [rise]
  linarith

theorem hasDerivAt_rise (t : ℝ) :
    HasDerivAt rise (deriv smoothTransition ((t + 1) / 2)) t := by
  have h1 : HasDerivAt smoothTransition (deriv smoothTransition ((t + 1) / 2)) ((t + 1) / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  refine (((h1.comp t (((hasDerivAt_id t).add_const 1).div_const 2)).const_mul 2).sub_const
    1).congr_deriv ?_
  ring

theorem deriv_rise_nonneg (t : ℝ) : 0 ≤ deriv rise t := monotone_rise.deriv_nonneg

theorem deriv_rise_pos {t : ℝ} (h0 : -1 < t) (h1 : t < 1) : 0 < deriv rise t := by
  rw [(hasDerivAt_rise t).deriv]
  exact deriv_smoothTransition_pos (by linarith) (by linarith)

theorem slope_pos {t : ℝ} (h : 0 < t) : 0 < slope t := by unfold slope; positivity

theorem slope_neg {t : ℝ} (h : t < 0) : slope t < 0 := by
  unfold slope
  exact div_neg_of_neg_of_pos h (by positivity)

theorem abs_slope_le (t : ℝ) : |slope t| ≤ 1 := by
  have hpos : (0 : ℝ) < 1 + t ^ 4 := by positivity
  rw [slope, abs_div, abs_of_pos hpos, div_le_one hpos]
  rcases le_or_gt |t| 1 with h | h
  · nlinarith [pow_nonneg (sq_nonneg t) 2]
  · nlinarith [sq_abs t, mul_le_mul h.le h.le zero_le_one (abs_nonneg t),
      mul_le_mul_of_nonneg_left h.le (abs_nonneg t), sq_nonneg (t ^ 2 - 1)]

theorem hasDerivAt_slope (t : ℝ) :
    HasDerivAt slope ((1 - 3 * t ^ 4) / (1 + t ^ 4) ^ 2) t := by
  have h : (1 + t ^ 4 : ℝ) ≠ 0 := by positivity
  refine ((hasDerivAt_id t).fun_div ((hasDerivAt_pow 4 t).const_add 1) h).congr_deriv ?_
  simp only [id]
  ring

theorem deriv_slope_le_one (t : ℝ) : deriv slope t ≤ 1 := by
  rw [(hasDerivAt_slope t).deriv, div_le_one (by positivity)]
  nlinarith [pow_nonneg (sq_nonneg t) 2, sq_nonneg (t ^ 4)]

/-- The slope decreases where `|t| ≥ 4/5`, so at the two edges. -/
theorem deriv_slope_neg {t : ℝ} (h : 4 / 5 ≤ |t|) : deriv slope t < 0 := by
  rw [(hasDerivAt_slope t).deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h4 : (4 / 5 : ℝ) ^ 4 ≤ |t| ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  rw [show |t| ^ 4 = t ^ 4 from (show Even 4 by decide).pow_abs t] at h4
  norm_num at h4
  linarith

theorem outward_of_abs_le {t : ℝ} (h : |t| ≤ 1) : outward t = 0 := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [outward, expNegInvGlue.zero_of_nonpos (by linarith),
    expNegInvGlue.zero_of_nonpos (by linarith), sub_zero]

theorem outward_pos {t : ℝ} (h : 1 < t) : 0 < outward t := by
  rw [outward, expNegInvGlue.zero_of_nonpos (show -t - 1 ≤ 0 by linarith), sub_zero]
  exact expNegInvGlue.pos_of_pos (by linarith)

theorem outward_neg {t : ℝ} (h : t < -1) : outward t < 0 := by
  rw [outward, expNegInvGlue.zero_of_nonpos (show t - 1 ≤ 0 by linarith), zero_sub, neg_lt_zero]
  exact expNegInvGlue.pos_of_pos (by linarith)

theorem outward_mul_slope_nonneg (t : ℝ) : 0 ≤ outward t * slope t := by
  rcases le_or_gt |t| 1 with h | h
  · rw [outward_of_abs_le h, zero_mul]
  rcases lt_abs.1 h with h | h
  · exact (mul_pos (outward_pos h) (slope_pos (by linarith))).le
  · exact (mul_pos_of_neg_of_neg (outward_neg (by linarith)) (slope_neg (by linarith))).le

theorem band_nonneg (t : ℝ) : 0 ≤ band t :=
  mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) (sub_nonneg.2 (smoothTransition.le_one _))

theorem band_of_abs_le {t : ℝ} (h : |t| ≤ 1) : band t = 1 := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [band, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem band_of_le_abs {t : ℝ} (h : 3 / 2 ≤ |t|) : band t = 0 := by
  rcases le_abs.1 h with h | h
  · rw [band, smoothTransition.one_of_one_le (x := 2 * (t - 1)) (by linarith)]
    simp
  · rw [band, smoothTransition.one_of_one_le (x := 2 * (-t - 1)) (by linarith)]
    simp

theorem saturate_of_abs_le {t : ℝ} (h : |t| ≤ 3 / 2) : saturate t = t := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [saturate, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem saturate_eq_two {t : ℝ} (h : 5 / 2 ≤ t) : saturate t = 2 := by
  rw [saturate, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem saturate_eq_neg_two {t : ℝ} (h : t ≤ -(5 / 2)) : saturate t = -2 := by
  rw [saturate, smoothTransition.one_of_one_le (x := -t - 3 / 2) (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem three_halves_le_saturate {t : ℝ} (h : 3 / 2 ≤ t) : 3 / 2 ≤ saturate t := by
  rw [saturate, smoothTransition.zero_of_nonpos (x := -t - 3 / 2) (by linarith)]
  nlinarith [smoothTransition.nonneg (t - 3 / 2), smoothTransition.le_one (t - 3 / 2)]

theorem saturate_le_neg_three_halves {t : ℝ} (h : t ≤ -(3 / 2)) : saturate t ≤ -(3 / 2) := by
  rw [saturate, smoothTransition.zero_of_nonpos (x := t - 3 / 2) (by linarith)]
  nlinarith [smoothTransition.nonneg (-t - 3 / 2), smoothTransition.le_one (-t - 3 / 2)]

/-- The saturated coordinate is `±1` at the edges only, and above `1` beyond the upper one. -/
theorem one_lt_saturate_iff {t : ℝ} : 1 < saturate t ↔ 1 < t := by
  rcases le_or_gt |t| (3 / 2) with h | h
  · rw [saturate_of_abs_le h]
  rcases lt_abs.1 h with h | h
  · have := three_halves_le_saturate h.le
    constructor <;> intro <;> linarith
  · have := saturate_le_neg_three_halves (t := t) (by linarith)
    constructor <;> intro <;> linarith

theorem saturate_lt_neg_one_iff {t : ℝ} : saturate t < -1 ↔ t < -1 := by
  rcases le_or_gt |t| (3 / 2) with h | h
  · rw [saturate_of_abs_le h]
  rcases lt_abs.1 h with h | h
  · have := three_halves_le_saturate h.le
    constructor <;> intro <;> linarith
  · have := saturate_le_neg_three_halves (t := t) (by linarith)
    constructor <;> intro <;> linarith

theorem eq_of_abs_saturate_le {t : ℝ} (h : |saturate t| ≤ 1) : saturate t = t := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  refine saturate_of_abs_le (abs_le.2 ⟨?_, ?_⟩) <;> by_contra h' <;> push Not at h'
  · linarith [saturate_le_neg_three_halves h'.le]
  · linarith [three_halves_le_saturate h'.le]

/-! ### The two properties -/

/-- The height `rise t - x * slope t` increases along the field off the edges `x = 0`, `|t| = 1`,
when `x` is small. -/
theorem exists_pos_increase : ∃ ε > 0, ∀ x t : ℝ, 0 ≤ x → x < ε → (x ≠ 0 ∨ |t| ≠ 1) →
    0 < outward t * slope t + band t * (deriv rise t - x * deriv slope t) := by
  have hc : Continuous (deriv rise) := contDiff_rise.continuous_deriv (by simp)
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (-(4 / 5) : ℝ)) (b := 4 / 5)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hc.continuousOn
  have hcpos : 0 < deriv rise t₀ := deriv_rise_pos (by linarith [ht₀.1]) (by linarith [ht₀.2])
  refine ⟨deriv rise t₀, hcpos, fun x t hx0 hx h => ?_⟩
  have hls := outward_mul_slope_nonneg t
  rcases lt_trichotomy |t| 1 with h1 | h1 | h1
  · rw [outward_of_abs_le h1.le, band_of_abs_le h1.le, zero_mul, zero_add, one_mul]
    rcases le_or_gt |t| (4 / 5) with h2 | h2
    · have hd : deriv rise t₀ ≤ deriv rise t := hmin (abs_le.1 h2)
      have hm : x * deriv slope t ≤ x := mul_le_of_le_one_right hx0 (deriv_slope_le_one t)
      linarith
    · obtain ⟨h3, h4⟩ := abs_lt.1 h1
      have := mul_nonpos_of_nonneg_of_nonpos hx0 (deriv_slope_neg h2.le).le
      linarith [deriv_rise_pos h3 h4]
  · have hx' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm (h.resolve_right (not_not.2 h1)))
    rw [outward_of_abs_le h1.le, band_of_abs_le h1.le, zero_mul, zero_add, one_mul]
    have := mul_neg_of_pos_of_neg hx' (deriv_slope_neg (t := t) (by linarith))
    linarith [deriv_rise_nonneg t]
  · have h2 : 0 < outward t * slope t := by
      rcases lt_abs.1 h1 with h' | h'
      · exact mul_pos (outward_pos h') (slope_pos (by linarith))
      · exact mul_pos_of_neg_of_neg (outward_neg (by linarith)) (slope_neg (by linarith))
    have h3 := mul_nonpos_of_nonneg_of_nonpos hx0 (deriv_slope_neg (t := t) (by linarith)).le
    have h4 : 0 ≤ band t * (deriv rise t - x * deriv slope t) :=
      mul_nonneg (band_nonneg t) (by linarith [deriv_rise_nonneg t])
    linarith

/-- A little inside, the height lies strictly between `-1` and `1`. -/
theorem abs_height_lt_one {x t : ℝ} (hx0 : 0 < x) (hx : x < 1) :
    |rise t - x * slope t| < 1 := by
  obtain ⟨hs0, hs1⟩ := abs_le.1 (abs_slope_le t)
  obtain ⟨hr0, hr1⟩ := abs_le.1 (abs_rise_le t)
  rw [abs_lt]
  rcases lt_trichotomy t 0 with h | h | h
  · have hr := monotone_rise h.le
    rw [rise_zero] at hr
    constructor <;> nlinarith [mul_pos hx0 (neg_pos.2 (slope_neg h))]
  · subst h
    simp [rise_zero, slope]
  · have hr := monotone_rise h.le
    rw [rise_zero] at hr
    constructor <;> nlinarith [mul_pos hx0 (slope_pos h)]

end Sutured.Profile
