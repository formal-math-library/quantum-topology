/-
The integral of a phase, damped by a Gaussian, tends to the delta function of its frequency.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# Damped phases

The integral of `exp (2πits)` damped by `exp (-ηt²)` over `t` is a Gaussian of `s` with integral
one, which shrinks to the delta function of `s` as `η` tends to `0`.

## Main results

* `QuantumTeichmuller.integral_phase_mul_gaussian`
* `QuantumTeichmuller.tendsto_integral_gaussian_mul`
-/

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped Real

namespace QuantumTeichmuller

/-- The integral of a phase damped by a Gaussian is a Gaussian of the frequency. -/
theorem integral_phase_mul_gaussian {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∫ t : ℝ, exp (2 * π * I * (t * s : ℝ)) * (Real.exp (-η * t ^ 2) : ℂ) =
      ((√(π / η) * Real.exp (-π * (√(π / η) * s) ^ 2) : ℝ) : ℂ) := by
  have h := integral_cexp_quadratic (b := -(η : ℂ)) (by simpa using hη) (2 * π * I * s) 0
  have e : ∀ t : ℝ, exp (2 * π * I * (t * s : ℝ)) * (Real.exp (-η * t ^ 2) : ℂ) =
      exp (-(η : ℂ) * t ^ 2 + 2 * π * I * s * t + 0) := fun t => by
    rw [ofReal_exp, ← exp_add]
    congr 1
    push_cast
    ring
  simp only [e, h]
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη.ne'
  rw [mul_pow (√(π / η)), Real.sq_sqrt (by positivity), Real.sqrt_eq_rpow, ofReal_mul, neg_neg,
    ofReal_cpow (by positivity), ofReal_exp]
  congr 1
  · push_cast
    rfl
  · congr 1
    push_cast
    field_simp
    rw [I_sq]
    ring

/-- Gaussians that shrink to the delta function. -/
theorem tendsto_integral_gaussian_mul {H : ℝ → ℂ} (hH : Integrable H) (hc : ContinuousAt H 0) :
    Tendsto (fun η : ℝ => ∫ s, ((√(π / η) * Real.exp (-π * (√(π / η) * s) ^ 2) : ℝ) : ℂ) * H s)
      (𝓝[>] 0) (𝓝 (H 0)) := by
  have h1 : ∫ x : ℝ, Real.exp (-π * x ^ 2) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  have h2 : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * Real.exp (-π * x ^ 2))
      (Bornology.cobounded ℝ) (𝓝 0) := by
    rw [Metric.cobounded_eq_cocompact]
    simpa using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact Real.pi_pos 1
  have h3 := tendsto_integral_comp_smul_smul_of_integrable (μ := volume)
    (fun x : ℝ => (Real.exp_pos (-π * x ^ 2)).le) h1 h2 hH hc
  have h4 : Tendsto (fun η : ℝ => √(π / η)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp <|
      (tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos).congr fun _ => (div_eq_mul_inv _ _).symm
  refine (h3.comp h4).congr fun η => integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp [Complex.real_smul]

end QuantumTeichmuller

end
