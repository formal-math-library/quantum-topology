/-
The radial integral in the scale itself.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Expansion

/-!
# The radial integral as an integral over one scale

Written in the scale `τ = exp u`, the radial integral is the integral over `τ > 0` of the
logarithms and the function at `(τ, r / τ)` against `dτ / τ`.

## Main results

* `QuantisationTheory.BVBFV.radialIntegral_eq_integral_Ioi`
* `QuantisationTheory.BVBFV.hasLogExpansion_integral_Ioi`
-/

open MeasureTheory Set Real
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Substituting `τ = exp u`. -/
theorem integral_comp_exp_eq_integral_Ioi (g : ℝ → W) :
    ∫ u : ℝ, g (exp u) = ∫ τ in Ioi (0 : ℝ), τ⁻¹ • g τ := by
  rw [show Ioi (0 : ℝ) = exp '' univ by rw [image_univ, Real.range_exp],
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun u _ => (hasDerivAt_exp u).hasDerivWithinAt) exp_injective.injOn, Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [smul_smul, abs_of_pos (exp_pos u)]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The radial integral over the first scale. -/
theorem radialIntegral_eq_integral_Ioi (q : ℕ) (f : P × ℝ × ℝ → W) (z : P) (r : ℝ) :
    radialIntegral q f (z, r) =
      ∫ τ in Ioi (0 : ℝ), (log τ ^ q / τ) • f (z, τ, r / τ) := by
  have h := integral_comp_exp_eq_integral_Ioi fun τ => log τ ^ q • f (z, τ, r / τ)
  simp only [log_exp, smul_smul] at h
  rw [radialIntegral]
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
      simp [div_eq_mul_inv, exp_neg])
  · simp only [div_eq_mul_inv, mul_comm]

variable [FiniteDimensional ℝ P] [CompleteSpace W]

/-- **Both logarithms, over the first scale.** -/
theorem hasLogExpansion_integral_Ioi (p q : ℕ) {R : ℝ} {f : P × ℝ × ℝ → W}
    (hf : ContDiff ℝ ∞ f) (hsup : VanishesOffSquare R f) :
    HasLogExpansion (p + q + 2) fun y : P × ℝ =>
      ∫ τ in Ioi (0 : ℝ), (log τ ^ p * log (y.2 / τ) ^ q / τ) • f (y.1, τ, y.2 / τ) := by
  refine (hasLogExpansion_integral_log_pow_mul p q hf hsup).congr fun z r hr => ?_
  have h := integral_comp_exp_eq_integral_Ioi
    fun τ => (log τ ^ p * log (r / τ) ^ q) • f (z, τ, r / τ)
  simp only [log_exp, smul_smul, log_div hr.ne' (exp_ne_zero _)] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · simp only [div_eq_mul_inv, mul_comm]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
      simp [div_eq_mul_inv, exp_neg])

end QuantisationTheory.BVBFV

end
