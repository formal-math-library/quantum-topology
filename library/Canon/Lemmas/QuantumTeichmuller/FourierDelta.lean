import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The damped Fourier kernel tends to a delta function

The integral over `z` of `exp (2πivz) exp (-εz²)` is a Gaussian of `v` of total mass one that
shrinks to the origin with `ε`, so it reproduces the value at the origin of a bounded continuous
function, also when this is damped itself.

## Main results

* `QuantumTeichmuller.tendsto_integral_fourier_gaussian`
-/

noncomputable section

open Filter MeasureTheory Complex
open scoped Topology Real

namespace QuantumTeichmuller

/-- The damped Fourier kernel is a normalised Gaussian. -/
theorem integral_exp_mul_gaussian {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ∫ z : ℝ, cexp (2 * π * I * v * z) * (Real.exp (-(ε * z ^ 2)) : ℝ) =
      ((√(π / ε) * Real.exp (-(π ^ 2 / ε * v ^ 2)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (ε : ℂ)) (by simpa using hε) (2 * π * v : ℂ)
  have hs : ((π : ℂ) / ε) ^ (1 / 2 : ℂ) = ((√(π / ε) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hs] at h
  rw [ofReal_mul, ofReal_exp]
  convert h using 1
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ofReal_exp]
    push_cast
    congr 2 <;> ring
  · push_cast
    congr 2
    field_simp
    ring

/-- The damped Fourier kernel reproduces the value at the origin of a bounded continuous function,
damped itself. -/
theorem tendsto_integral_fourier_gaussian {h : ℝ → ℂ} (hc : Continuous h) {M : ℝ}
    (hM : ∀ v, ‖h v‖ ≤ M) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ, (∫ z : ℝ, cexp (2 * π * I * v * z) *
      (Real.exp (-(ε * z ^ 2)) : ℝ)) * (h v * (Real.exp (-(ε * v ^ 2)) : ℝ)))
      (𝓝[>] 0) (𝓝 (h 0)) := by
  set F : ℝ → ℝ → ℂ := fun ε u =>
    h (√ε * u) * ((√π * Real.exp (-(π ^ 2 * u ^ 2)) * Real.exp (-(ε ^ 2 * u ^ 2)) : ℝ) : ℂ)
  have hkey : ∀ ε : ℝ, 0 < ε → ∫ v : ℝ, (∫ z : ℝ, cexp (2 * π * I * v * z) *
      (Real.exp (-(ε * z ^ 2)) : ℝ)) * (h v * (Real.exp (-(ε * v ^ 2)) : ℝ)) =
      ∫ u, F ε u := fun ε hε => by
    simp only [integral_exp_mul_gaussian hε]
    set G : ℝ → ℂ := fun v => ((√(π / ε) * Real.exp (-(π ^ 2 / ε * v ^ 2)) : ℝ) : ℂ) *
      (h v * (Real.exp (-(ε * v ^ 2)) : ℝ))
    have hs : 0 < √ε := Real.sqrt_pos.2 hε
    have hF : F ε = fun u => √ε • G (√ε * u) := by
      funext u
      simp only [F, G, real_smul]
      rw [mul_pow, Real.sq_sqrt hε.le, ← mul_assoc (π ^ 2 / ε), div_mul_cancel₀ _ hε.ne',
        show ε * (ε * u ^ 2) = ε ^ 2 * u ^ 2 by ring,
        show √π = √ε * √(π / ε) by
          rw [← Real.sqrt_mul hε.le, mul_div_cancel₀ _ hε.ne']]
      push_cast
      ring
    rw [hF, integral_smul, Measure.integral_comp_mul_left, smul_smul, abs_inv, abs_of_pos hs,
      mul_inv_cancel₀ hs.ne', one_smul]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hkey ε hε).symm) ?_
  have hval : ∫ u : ℝ, h 0 * ((√π * Real.exp (-(π ^ 2 * u ^ 2)) : ℝ) : ℂ) = h 0 := by
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul]
    simp only [← neg_mul]
    rw [integral_gaussian, ← Real.sqrt_mul Real.pi_pos.le,
      show π * (π / π ^ 2) = 1 by field_simp, Real.sqrt_one, ofReal_one, mul_one]
  rw [← hval]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => M * (√π * Real.exp (-π ^ 2 * u ^ 2))) (Eventually.of_forall fun ε => ?_) ?_
    (((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _)
    (Eventually.of_forall fun u => ?_)
  · exact (Continuous.mul (hc.comp (by fun_prop)) (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_mul (π ^ 2)]
    refine mul_le_mul (hM _) (mul_le_of_le_one_right (by positivity) ?_) (by positivity)
      ((norm_nonneg _).trans (hM 0))
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · have hcont : Continuous fun ε : ℝ => F ε u :=
      (hc.comp (Real.continuous_sqrt.mul continuous_const)).mul (by fun_prop)
    refine (hcont.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp [F]

end QuantumTeichmuller

end
