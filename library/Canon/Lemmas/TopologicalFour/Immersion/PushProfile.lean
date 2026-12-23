/-
The profile of the local models of finger moves and kinks.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A bump of the plane with explicit middle level

The function `profile (x, y) = e · exp (-1 / (1 - x² - y²))`, extended by zero, is a smooth bump of
the unit disc with the value `1` at the centre.  It decreases strictly along radii, and it takes
the value `1 / 2` on the horizontal axis at the two points `± halfPoint` only.

## Main results

* `TopologicalFour.Immersion.profile_axis_eq_half_iff`: the middle level on the axis.
* `TopologicalFour.Immersion.hasFDerivAt_profile`: the differential is a multiple of `x dx + y dy`,
  nonzero inside the disc.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace TopologicalFour.Immersion

/-- The bump `e · exp (-1 / (1 - x² - y²))` of the unit disc of the plane. -/
def profile (p : ℝ × ℝ) : ℝ := exp 1 * expNegInvGlue (1 - p.1 ^ 2 - p.2 ^ 2)

/-- The positive point of the horizontal axis where the bump has the value one half. -/
def halfPoint : ℝ := √(log 2 / (1 + log 2))

/-- The factor of `x dx + y dy` in the differential of the bump. -/
def profileSlope (p : ℝ × ℝ) : ℝ :=
  -(2 * exp 1 * deriv expNegInvGlue (1 - p.1 ^ 2 - p.2 ^ 2))

/-- The bump is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  unfold profile
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp
    ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)))

/-- The bump is nonnegative. -/
theorem profile_nonneg (p : ℝ × ℝ) : 0 ≤ profile p :=
  mul_nonneg (exp_pos 1).le (expNegInvGlue.nonneg _)

/-- The bump is at most one. -/
theorem profile_le_one (p : ℝ × ℝ) : profile p ≤ 1 := by
  have h : expNegInvGlue (1 - p.1 ^ 2 - p.2 ^ 2) ≤ expNegInvGlue 1 :=
    expNegInvGlue.monotone (by nlinarith)
  refine (mul_le_mul_of_nonneg_left h (exp_pos 1).le).trans ?_
  simp [expNegInvGlue, ← exp_add, not_le.2 (one_pos (α := ℝ))]

/-- The bump is one at the centre. -/
theorem profile_zero : profile 0 = 1 := by
  simp [profile, expNegInvGlue, ← exp_add, not_le.2 (one_pos (α := ℝ))]

/-- The bump vanishes outside the open unit disc. -/
theorem profile_eq_zero {p : ℝ × ℝ} (h : 1 ≤ p.1 ^ 2 + p.2 ^ 2) : profile p = 0 := by
  simp [profile, expNegInvGlue.zero_of_nonpos (show 1 - p.1 ^ 2 - p.2 ^ 2 ≤ 0 by linarith)]

/-- Where the bump is nonzero, the point lies in the open unit disc. -/
theorem lt_one_of_profile_ne_zero {p : ℝ × ℝ} (h : profile p ≠ 0) : p.1 ^ 2 + p.2 ^ 2 < 1 :=
  lt_of_not_ge fun h' => h (profile_eq_zero h')

/-- The derivative of the one-sided flat function at a positive point. -/
theorem hasDerivAt_expNegInvGlue {u : ℝ} (hu : 0 < u) :
    HasDerivAt expNegInvGlue (exp (-u⁻¹) / u ^ 2) u := by
  have h : HasDerivAt (fun x : ℝ => exp (-x⁻¹)) (exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
    simpa using ((hasDerivAt_inv hu.ne').neg).exp
  rw [div_eq_mul_inv]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with x hx
  simp [expNegInvGlue, not_le.2 hx]

/-- The bump has the differential `profileSlope p * (x dx + y dy)`. -/
theorem hasFDerivAt_profile (p : ℝ × ℝ) :
    HasFDerivAt profile (profileSlope p •
      (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 - q.1 ^ 2 - q.2 ^ 2)
      (-((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h0 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).const_sub (1 : ℝ)).fun_sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
    refine h0.congr_fderiv ?_
    ext <;> simp
  have hd : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - p.1 ^ 2 - p.2 ^ 2))
      (1 - p.1 ^ 2 - p.2 ^ 2) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  refine ((hd.comp_hasFDerivAt p h1).const_mul (exp 1)).congr_fderiv ?_
  ext <;> simp [profileSlope] <;> ring

/-- Inside the disc the bump decreases strictly along the radii. -/
theorem profileSlope_neg {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 < 1) : profileSlope p < 0 := by
  have hu : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by linarith
  rw [profileSlope, (hasDerivAt_expNegInvGlue hu).deriv, neg_lt_zero]
  positivity

/-- The slope of the bump is smooth. -/
theorem contDiff_profileSlope : ContDiff ℝ ∞ profileSlope := by
  have h : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.1 expNegInvGlue.contDiff).2
  unfold profileSlope
  exact (contDiff_const.mul (h.comp
    ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)))).neg

/-- Outside the open unit disc the slope of the bump is zero. -/
theorem profileSlope_eq_zero {p : ℝ × ℝ} (h : 1 ≤ p.1 ^ 2 + p.2 ^ 2) : profileSlope p = 0 := by
  have hmin : IsLocalMin expNegInvGlue (1 - p.1 ^ 2 - p.2 ^ 2) :=
    Filter.Eventually.of_forall (f := nhds _) fun x => by
      rw [expNegInvGlue.zero_of_nonpos (show 1 - p.1 ^ 2 - p.2 ^ 2 ≤ 0 by linarith)]
      exact expNegInvGlue.nonneg x
  simp [profileSlope, IsLocalMin.deriv_eq_zero hmin]

/-- The middle point lies strictly between the centre and the boundary. -/
theorem halfPoint_pos : 0 < halfPoint :=
  sqrt_pos.2 (div_pos (log_pos one_lt_two) (by linarith [log_pos one_lt_two]))

/-- The square of the middle point. -/
theorem halfPoint_sq : halfPoint ^ 2 = log 2 / (1 + log 2) :=
  sq_sqrt (div_nonneg (log_pos one_lt_two).le (by linarith [log_pos one_lt_two]))

/-- The middle point lies inside the disc. -/
theorem halfPoint_sq_lt_one : halfPoint ^ 2 < 1 := by
  rw [halfPoint_sq, div_lt_one (by linarith [log_pos one_lt_two])]
  linarith

/-- On the horizontal axis the bump is one half at the two middle points only. -/
theorem profile_axis_eq_half_iff {x : ℝ} :
    profile (x, 0) = 1 / 2 ↔ x = halfPoint ∨ x = -halfPoint := by
  have hl : 0 < 1 + log 2 := by linarith [log_pos one_lt_two]
  rw [← sq_eq_sq_iff_eq_or_eq_neg, halfPoint_sq]
  rcases le_or_gt 1 (x ^ 2) with h | h
  · rw [profile_eq_zero (by simpa using h)]
    refine iff_of_false (by norm_num) fun e => ?_
    rw [e, one_le_div hl] at h
    linarith
  · have hu : 0 < 1 - x ^ 2 := by linarith
    have hp : profile (x, 0) = exp (1 + -(1 - x ^ 2)⁻¹) := by
      simp [profile, expNegInvGlue, not_le.2 hu, exp_add]
    have h2 : (1 : ℝ) / 2 = exp (-log 2) := by rw [exp_neg, exp_log two_pos, one_div]
    rw [hp, h2, exp_eq_exp, eq_div_iff hl.ne']
    constructor <;> intro e <;> field_simp at e ⊢ <;> nlinarith

end TopologicalFour.Immersion
