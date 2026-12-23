import Canon.Lemmas.AndersenKashaev.Parameter

/-!
# Analyticity of Laplace transforms

* `QuantumTeichmuller.analyticOnNhd_integral_mul_exp`: a two-sided Laplace transform is analytic
  where it converges absolutely.
-/

open Complex MeasureTheory Metric Set

namespace QuantumTeichmuller

/-- A two-sided Laplace transform is analytic where it converges absolutely. -/
theorem analyticOnNhd_integral_mul_exp {f : ℝ → ℂ} {a r : ℝ}
    (hf : ∀ s ∈ Ioo (-a) a, Integrable fun x : ℝ => f x * Real.exp (-(x * s) / r)) :
    AnalyticOnNhd ℝ (fun s : ℝ => ∫ x : ℝ, f x * Real.exp (-(x * s) / r)) (Ioo (-a) a) := by
  set S : Set ℂ := {z | |z.re| < a} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  have hd : DifferentiableOn ℂ (fun z : ℂ => ∫ x : ℝ, f x * exp (-(x * z) / r)) S := fun z hz => by
    have hz : |z.re| < a := hz
    set ρ := (a - |z.re|) / 2 with hρ
    set c := |z.re| + ρ with hc
    have hca : c ∈ Ioo (-a) a ∧ -c ∈ Ioo (-a) a := by
      have := abs_nonneg z.re
      constructor <;> constructor <;> linarith
    have h0 := hf 0 ⟨by linarith [abs_nonneg z.re], by linarith [abs_nonneg z.re]⟩
    refine (AndersenKashaev.differentiableAt_integral_of_dominated (by linarith : 0 < ρ)
      (fun w _ => ?_) ((hf c hca.1).norm.add (hf (-c) hca.2).norm)
      fun x w hw => ⟨by fun_prop, ?_⟩).differentiableWithinAt
    · simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, ofReal_one, mul_one] at h0
      exact h0.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun x : ℝ => exp (-(x * w) / r)).aestronglyMeasurable
    · have hw : |w.re| ≤ c := by
        have h1 := (abs_re_le_norm (w - z)).trans (mem_ball_iff_norm.1 hw).le
        rw [sub_re] at h1
        linarith [abs_sub_abs_le_abs_sub w.re z.re]
      have e : (-((x : ℂ) * w) / r).re = -(x * w.re) / r := by
        rw [div_ofReal_re, neg_re, re_ofReal_mul]
      rw [Pi.add_apply, norm_mul, norm_mul, norm_mul, norm_exp, e, norm_real, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have key : -(x * w.re) / r ≤ |x / r| * c := by
        rw [show -(x * w.re) / r = -(x / r * w.re) by ring]
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      refine (Real.exp_le_exp.2 key).trans ?_
      rcases abs_choice (x / r) with h | h <;> rw [h]
      · rw [show -(x * -c) / r = x / r * c by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [show -(x * c) / r = -(x / r) * c by ring]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
  intro s hs
  have h := ((hd.analyticOnNhd hSo) s (by simpa [hS, abs_lt] using hs)).restrictScalars (𝕜 := ℝ)
  refine (h.comp (Complex.ofRealCLM.analyticAt s)).congr (.of_forall fun t => ?_)
  simp

end QuantumTeichmuller
