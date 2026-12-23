import Canon.Lemmas.QuantumTeichmuller.FourierDelta

/-!
# The damped Fourier kernel against a family of functions

The damped Fourier kernel tends to a delta function also against a bounded family of continuous
functions that depends on the damping, as in the H-triangulation of `5₂`.

## Main results

* `QuantisationTheory.FiveTwo.tendsto_integral_fourier_gaussian_family`
-/

noncomputable section

open Filter MeasureTheory Complex
open scoped Topology Real

namespace QuantisationTheory.FiveTwo

/-- The damped Fourier kernel reproduces, in the limit, the limit at the origin of a uniformly
bounded family of continuous functions, damped itself. -/
theorem tendsto_integral_fourier_gaussian_family {h : ℝ → ℝ → ℂ}
    (hm : ∀ ε, 0 < ε → Continuous (h ε)) {M : ℝ} (hM : ∀ ε, 0 < ε → ∀ v, ‖h ε v‖ ≤ M) {c : ℂ}
    (hc : Tendsto (fun q : ℝ × ℝ => h q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 c)) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ, (∫ z : ℝ, cexp (2 * π * I * v * z) *
      (Real.exp (-(ε * z ^ 2)) : ℝ)) * (h ε v * (Real.exp (-(ε * v ^ 2)) : ℝ)))
      (𝓝[>] 0) (𝓝 c) := by
  set F : ℝ → ℝ → ℂ := fun ε u =>
    h ε (√ε * u) * ((√π * Real.exp (-(π ^ 2 * u ^ 2)) * Real.exp (-(ε ^ 2 * u ^ 2)) : ℝ) : ℂ)
  have hkey : ∀ ε : ℝ, 0 < ε → ∫ v : ℝ, (∫ z : ℝ, cexp (2 * π * I * v * z) *
      (Real.exp (-(ε * z ^ 2)) : ℝ)) * (h ε v * (Real.exp (-(ε * v ^ 2)) : ℝ)) =
      ∫ u, F ε u := fun ε hε => by
    simp only [QuantumTeichmuller.integral_exp_mul_gaussian hε]
    set G : ℝ → ℂ := fun v => ((√(π / ε) * Real.exp (-(π ^ 2 / ε * v ^ 2)) : ℝ) : ℂ) *
      (h ε v * (Real.exp (-(ε * v ^ 2)) : ℝ))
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
  have hval : ∫ u : ℝ, c * ((√π * Real.exp (-(π ^ 2 * u ^ 2)) : ℝ) : ℂ) = c := by
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul]
    simp only [← neg_mul]
    rw [integral_gaussian, ← Real.sqrt_mul Real.pi_pos.le,
      show π * (π / π ^ 2) = 1 by field_simp, Real.sqrt_one, ofReal_one, mul_one]
  rw [← hval]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => M * (√π * Real.exp (-π ^ 2 * u ^ 2)))
    (eventually_nhdsWithin_of_forall fun ε hε => ?_) ?_
    (((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _)
    (Eventually.of_forall fun u => ?_)
  · exact (Continuous.mul ((hm ε hε).comp (by fun_prop)) (by fun_prop)).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε => Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_mul (π ^ 2)]
    refine mul_le_mul (hM ε hε _) (mul_le_of_le_one_right (by positivity) ?_) (by positivity)
      ((norm_nonneg _).trans (hM ε hε 0))
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · have h2 : Tendsto (fun ε : ℝ => √ε * u) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun ε : ℝ => √ε * u).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    refine Tendsto.mul (hc.comp (tendsto_id.prodMk h2)) ?_
    exact ((by fun_prop : Continuous fun ε : ℝ =>
      ((√π * Real.exp (-(π ^ 2 * u ^ 2)) * Real.exp (-(ε ^ 2 * u ^ 2)) : ℝ) : ℂ)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds

end QuantisationTheory.FiveTwo

end
