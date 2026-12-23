import Canon.Other.Proofs.Manifold.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Lobachevsky function

Integrability of `log |2 sin (π t)|`, its integral in terms of the Lobachevsky function `Λ`, the
derivative of that integral, the sign of `Λ` between `0` and `π / 2` and its value at `π / 3`.
-/

noncomputable section

namespace Canon

open Real MeasureTheory intervalIntegral Filter Topology

/-- The integrand of the Lobachevsky function is integrable on every interval. -/
theorem intervalIntegrable_log_abs_two_mul_sin (a b : ℝ) :
    IntervalIntegrable (fun t => log |2 * sin t|) volume a b := by
  refine (intervalIntegrable_const
    (c := log 2).add intervalIntegrable_log_sin).congr_codiscreteWithin
    ?_
  apply Filter.codiscreteWithin_mono (by tauto : Set.uIoc a b ⊆ Set.univ)
  filter_upwards [(analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2) (by simp) :
    sin ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ)] with y hy
  show log 2 + log (sin y) = log |2 * sin y|
  rw [log_abs, log_mul two_ne_zero (by simpa using hy)]

/-- The integral of `log |2 sin (π t)|` from `0` is `-Λ (π x) / π`. -/
theorem integral_log_abs_two_mul_sin_pi (x : ℝ) :
    ∫ t in (0 : ℝ)..x, log |2 * sin (π * t)| = -(lobachevsky (π * x) / π) := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => log |2 * sin t|) pi_ne_zero, mul_zero,
    lobachevsky, smul_eq_mul]
  ring

/-- The derivative of the Lobachevsky function. -/
theorem hasDerivAt_lobachevsky_of_sin_ne_zero {θ : ℝ} (hθ : sin θ ≠ 0) :
    HasDerivAt lobachevsky (-log |2 * sin θ|) θ := by
  have hc : ContinuousAt (fun t => log |2 * sin t|) θ :=
    ContinuousAt.log (by fun_prop) (by simpa using hθ)
  have hm : StronglyMeasurableAtFilter (fun t => log |2 * sin t|) (𝓝 θ) :=
    ((measurable_log.comp (by fun_prop)).stronglyMeasurable).stronglyMeasurableAtFilter
  exact (integral_hasDerivAt_right (intervalIntegrable_log_abs_two_mul_sin 0 θ) hm hc).neg

/-- The integrand of the Lobachevsky function has integral `0` up to `π / 2`. -/
theorem integral_log_abs_two_mul_sin_pi_div_two :
    ∫ t in (0 : ℝ)..π / 2, log |2 * sin t| = 0 := by
  rw [intervalIntegral.integral_congr_codiscreteWithin (f₂ := fun t => log 2 + log (sin t)),
    intervalIntegral.integral_add intervalIntegrable_const (by exact intervalIntegrable_log_sin),
    integral_log_sin_zero_pi_div_two]
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  apply Filter.codiscreteWithin_mono (by tauto : Set.uIoc 0 (π / 2) ⊆ Set.univ)
  filter_upwards [(analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2) (by simp) :
    sin ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ)] with y hy
  rw [log_abs, log_mul two_ne_zero (by simpa using hy)]

/-- The Lobachevsky function is continuous. -/
theorem continuous_lobachevsky : Continuous lobachevsky :=
  (continuous_primitive intervalIntegrable_log_abs_two_mul_sin 0).neg

/-- The symmetry `Λ (π - θ) = -Λ θ`. -/
theorem lobachevsky_pi_sub (θ : ℝ) : lobachevsky (π - θ) = -lobachevsky θ := by
  have key : ∀ x, ∫ t in (0 : ℝ)..π - x, log |2 * sin t| = ∫ t in x..π, log |2 * sin t| := by
    intro x
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π - x)
      (fun t => log |2 * sin t|) π
    simpa only [sin_pi_sub, sub_zero, sub_sub_cancel] using h
  have h2 := integral_add_adjacent_intervals (intervalIntegrable_log_abs_two_mul_sin 0 θ)
    (intervalIntegrable_log_abs_two_mul_sin θ π)
  have h4 := key (π / 2)
  rw [sub_half] at h4
  rw [← integral_add_adjacent_intervals (intervalIntegrable_log_abs_two_mul_sin 0 (π / 2))
    (intervalIntegrable_log_abs_two_mul_sin (π / 2) π), ← h4,
    integral_log_abs_two_mul_sin_pi_div_two] at h2
  unfold lobachevsky
  linarith [key θ]

/-- The Lobachevsky function is odd. -/
theorem lobachevsky_neg (θ : ℝ) : lobachevsky (-θ) = -lobachevsky θ := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := θ) (fun t => log |2 * sin t|)
  simp only [sin_neg, mul_neg, abs_neg, neg_zero] at h
  simp only [lobachevsky]
  rw [h, integral_symm]

/-- The Lobachevsky function has period `π`. -/
theorem lobachevsky_add_pi (θ : ℝ) : lobachevsky (θ + π) = lobachevsky θ := by
  have h := lobachevsky_pi_sub (-θ)
  rw [sub_neg_eq_add, add_comm, lobachevsky_neg, neg_neg] at h
  exact h

/-- The duplication formula. -/
theorem lobachevsky_two_mul (θ : ℝ) :
    lobachevsky (2 * θ) = 2 * lobachevsky θ + 2 * lobachevsky (θ + π / 2) := by
  set g := fun t => log |2 * sin t| with hg
  have hev : (fun t => g t + g (t + π / 2))
      =ᶠ[Filter.codiscreteWithin (Set.uIoc 0 θ)] fun t => g (2 * t) := by
    apply Filter.codiscreteWithin_mono (by tauto : Set.uIoc 0 θ ⊆ Set.univ)
    filter_upwards [(analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2) (by simp) :
        sin ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ),
      (analyticOnNhd_cos.preimage_zero_mem_codiscrete (x := 0) (by simp) :
        cos ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ)] with t hs hc
    simp only [hg, sin_add_pi_div_two, sin_two_mul]
    rw [← log_mul (by simpa using hs) (by simpa using hc), ← abs_mul]
    ring_nf
  have hshift : IntervalIntegrable (fun t => g (t + π / 2)) volume 0 θ := by
    simpa [hg] using (intervalIntegrable_log_abs_two_mul_sin (π / 2) (θ + π / 2)).comp_add_right
      (π / 2)
  have h1 := intervalIntegral.integral_congr_codiscreteWithin hev
  rw [integral_add (intervalIntegrable_log_abs_two_mul_sin 0 _) hshift,
    integral_comp_add_right g, integral_comp_mul_left g (two_ne_zero : (2 : ℝ) ≠ 0)] at h1
  simp only [zero_add, mul_zero, smul_eq_mul, hg] at h1
  have h2 := integral_add_adjacent_intervals (intervalIntegrable_log_abs_two_mul_sin 0 (π / 2))
    (intervalIntegrable_log_abs_two_mul_sin (π / 2) (θ + π / 2))
  have h4 := integral_log_abs_two_mul_sin_pi_div_two
  unfold lobachevsky
  linarith

/-- The duplication formula gives `3 Λ (π / 3) = 2 Λ (π / 6)`. -/
theorem regularIdealTetrahedronVolume_eq :
    regularIdealTetrahedronVolume = 2 * lobachevsky (π / 6) := by
  have h := lobachevsky_two_mul (π / 6)
  have h3 := lobachevsky_pi_sub (π / 3)
  rw [show π - π / 3 = π / 6 + π / 2 by ring] at h3
  rw [show 2 * (π / 6) = π / 3 by ring, h3] at h
  unfold regularIdealTetrahedronVolume
  linarith

/-- The Lobachevsky function is positive between `0` and `π / 2`. -/
theorem lobachevsky_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) : 0 < lobachevsky θ := by
  have hpi := pi_pos
  have hsin : ∀ t, 0 < t → t < π → 0 < sin t := fun t => sin_pos_of_pos_of_lt_pi
  rcases le_or_gt θ (π / 6) with h6 | h6
  · have h : 0 < ∫ t in (0 : ℝ)..θ, -log |2 * sin t| := by
      refine intervalIntegral_pos_of_pos_on (intervalIntegrable_log_abs_two_mul_sin 0 θ).neg
        (fun t ht => ?_) h0
      have hs : 0 < sin t := hsin t ht.1 (by linarith [ht.2])
      rw [neg_pos, abs_of_pos (by linarith)]
      refine log_neg (by linarith) ?_
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1]) (by linarith)
        (lt_of_lt_of_le ht.2 h6)
      rw [sin_pi_div_six] at this
      linarith
    rwa [intervalIntegral.integral_neg] at h
  · have h : 0 < ∫ t in θ..π / 2, log |2 * sin t| := by
      refine intervalIntegral_pos_of_pos_on (intervalIntegrable_log_abs_two_mul_sin θ _)
        (fun t ht => ?_) h1
      have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (le_of_lt ht.2) (h6.trans ht.1)
      rw [sin_pi_div_six] at this
      rw [abs_of_pos (by linarith)]
      exact log_pos (by linarith)
    have hz := integral_log_abs_two_mul_sin_pi_div_two
    rw [← integral_add_adjacent_intervals (intervalIntegrable_log_abs_two_mul_sin 0 θ)
      (intervalIntegrable_log_abs_two_mul_sin θ _)] at hz
    unfold lobachevsky
    linarith

end Canon

end
