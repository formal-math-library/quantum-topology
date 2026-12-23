/-
The radial profile of the standard cap.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The profile of the standard cap

The standard cap is the metric `g_x = 2 exp (Q (|x|²)) |dx|²` with `Q s = ∫ t in s..1, q t`.
Its sectional curvatures are governed by `q` through the two numbers `q (2 - s q)` (planes
tangent to the spheres) and `(s q)'` (planes through the radius). With
`q s = (s + F (1 - s))⁻¹`, where `F` is smooth, monotone and zero exactly on the non-positive
numbers, both are non-negative, both are positive for `s < 1`, and `q s = s⁻¹` for `1 ≤ s`, so that
the metric is the round cylinder of scalar curvature `1` there.

* `Riemannian.StandardCap.contDiff_rate`, `rate_pos`, `mul_rate_le_one`, `rate_of_one_le`.
* `Riemannian.StandardCap.rate_add_mul_deriv_nonneg`, `rate_add_mul_deriv_pos`.
* `Riemannian.StandardCap.hasDerivAt_logFactor`, `exp_logFactor_of_one_le`.
-/

open scoped ContDiff
open MeasureTheory

namespace Riemannian.StandardCap

/-- The glue `F u = e^{-1/u} (1 + u²)` for positive `u`, and `0` otherwise. -/
noncomputable def glue (u : ℝ) : ℝ := expNegInvGlue u * (1 + u ^ 2)

/-- The rate `q s = (s + F (1 - s))⁻¹` of the cap. -/
noncomputable def rate (s : ℝ) : ℝ := (s + glue (1 - s))⁻¹

/-- The logarithm `Q s = ∫ t in s..1, q t` of the conformal factor. -/
noncomputable def logFactor (s : ℝ) : ℝ := ∫ t in s..1, rate t

theorem contDiff_glue : ContDiff ℝ ∞ glue :=
  expNegInvGlue.contDiff.mul (contDiff_const.add (contDiff_id.pow 2))

/-- The glue is monotone. -/
theorem monotone_glue : Monotone glue := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · simp only [glue, expNegInvGlue.zero_of_nonpos ha, zero_mul]
    exact mul_nonneg (expNegInvGlue.nonneg _) (by positivity)
  · refine mul_le_mul (expNegInvGlue.monotone hab) ?_ (by positivity) (expNegInvGlue.nonneg _)
    gcongr

theorem glue_nonneg (u : ℝ) : 0 ≤ glue u :=
  mul_nonneg (expNegInvGlue.nonneg _) (by positivity)

theorem glue_pos {u : ℝ} (hu : 0 < u) : 0 < glue u :=
  mul_pos (expNegInvGlue.pos_of_pos hu) (by positivity)

theorem glue_of_nonpos {u : ℝ} (hu : u ≤ 0) : glue u = 0 := by
  simp [glue, expNegInvGlue.zero_of_nonpos hu]

/-- The denominator of the rate is positive. -/
theorem add_glue_pos (s : ℝ) : 0 < s + glue (1 - s) := by
  rcases lt_or_ge 0 s with hs | hs
  · exact add_pos_of_pos_of_nonneg hs (glue_nonneg _)
  · have hu : 1 ≤ 1 - s := by linarith
    have he : Real.exp (-1) ≤ expNegInvGlue (1 - s) := by
      refine le_trans (le_of_eq ?_) (expNegInvGlue.monotone hu)
      simp [expNegInvGlue]
    have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have : (1 : ℝ) / 3 * (1 + (1 - s) ^ 2) ≤ glue (1 - s) :=
      mul_le_mul_of_nonneg_right (h3.trans he) (by positivity)
    nlinarith [sq_nonneg (2 * (1 - s) - 3)]

theorem contDiff_rate : ContDiff ℝ ∞ rate :=
  (contDiff_id.add (contDiff_glue.comp (contDiff_const.sub contDiff_id))).inv
    fun s => (add_glue_pos s).ne'

theorem rate_pos (s : ℝ) : 0 < rate s := inv_pos.2 (add_glue_pos s)

/-- `s q ≤ 1`. -/
theorem mul_rate_le_one (s : ℝ) : s * rate s ≤ 1 := by
  rw [rate, ← div_eq_mul_inv, div_le_one (add_glue_pos s)]
  linarith [glue_nonneg (1 - s)]

theorem rate_of_one_le {s : ℝ} (hs : 1 ≤ s) : rate s = s⁻¹ := by
  simp [rate, glue_of_nonpos (show 1 - s ≤ 0 by linarith)]

/-- The derivative of `s q` has the sign of `F (1 - s) + s F' (1 - s)`. -/
theorem rate_add_mul_deriv_eq (s : ℝ) :
    rate s + s * deriv rate s =
      (glue (1 - s) + s * deriv glue (1 - s)) / (s + glue (1 - s)) ^ 2 := by
  have hg : HasDerivAt glue (deriv glue (1 - s)) (1 - s) :=
    (contDiff_glue.differentiable (by simp) _).hasDerivAt
  have h : HasDerivAt rate (-(1 + deriv glue (1 - s) * -1) / (s + glue (1 - s)) ^ 2) s :=
    ((hasDerivAt_id s).add (hg.comp s ((hasDerivAt_id s).const_sub 1))).inv (add_glue_pos s).ne'
  rw [h.deriv, rate]
  field_simp [(add_glue_pos s).ne']
  ring

/-- The curvature of the planes through the radius is non-negative. -/
theorem rate_add_mul_deriv_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rate s + s * deriv rate s := by
  rw [rate_add_mul_deriv_eq]
  exact div_nonneg (add_nonneg (glue_nonneg _) (mul_nonneg hs monotone_glue.deriv_nonneg))
    (sq_nonneg _)

/-- The curvature of the planes through the radius is positive inside the cap. -/
theorem rate_add_mul_deriv_pos {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1) :
    0 < rate s + s * deriv rate s := by
  rw [rate_add_mul_deriv_eq]
  exact div_pos (add_pos_of_pos_of_nonneg (glue_pos (by linarith))
    (mul_nonneg hs monotone_glue.deriv_nonneg)) (pow_pos (add_glue_pos s) 2)

/-- On the cylinder the rate has derivative `-s⁻²`. -/
theorem deriv_rate_of_one_lt {s : ℝ} (hs : 1 < s) : deriv rate s = -(s ^ 2)⁻¹ := by
  have h : rate =ᶠ[nhds s] fun t => t⁻¹ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht => rate_of_one_le ht.le
  rw [h.deriv_eq, deriv_inv]

theorem hasDerivAt_logFactor (s : ℝ) : HasDerivAt logFactor (-rate s) s :=
  intervalIntegral.integral_hasDerivAt_left (contDiff_rate.continuous.intervalIntegrable _ _)
    (contDiff_rate.continuous.stronglyMeasurableAtFilter _ _) contDiff_rate.continuous.continuousAt

theorem contDiff_logFactor : ContDiff ℝ ∞ logFactor := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_logFactor s).differentiableAt, ?_⟩
  rw [show deriv logFactor = fun s => -rate s from funext fun s => (hasDerivAt_logFactor s).deriv]
  exact contDiff_rate.neg

/-- On the cylinder the conformal factor is `1/s`. -/
theorem exp_logFactor_of_one_le {s : ℝ} (hs : 1 ≤ s) : Real.exp (logFactor s) = s⁻¹ := by
  have h : logFactor s = -Real.log s := by
    rw [logFactor, intervalIntegral.integral_symm,
      intervalIntegral.integral_congr (g := fun t => t⁻¹) (fun t ht => rate_of_one_le ?_),
      integral_inv_of_pos one_pos (by linarith), div_one]
    rw [Set.uIcc_of_le hs] at ht
    exact ht.1
  rw [h, Real.exp_neg, Real.exp_log (by linarith)]

end Riemannian.StandardCap
