import Canon.StateIntegral.Basic
import Canon.Lemmas.StateIntegral.Inversion

/-!
# Growth of the quantum dilogarithm and convergence of the state integrals

On horizontal lines in the strip the quantum dilogarithm is bounded above and below on the left
and grows like `exp (π i z ^ 2)` on the right, so the integrands of the state integrals decay
exponentially.
-/

open MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace StateIntegral

/-- The absolute value of the Gaussian `exp (π i z²)`. -/
theorem norm_exp_pi_I_sq (z : ℂ) :
    ‖Complex.exp (π * Complex.I * z ^ 2)‖ = Real.exp (-(2 * π * z.re * z.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]
  ring

/-- The constant of the inversion relation has absolute value one for real `b`. -/
theorem norm_inversion_constant (b : ℝ) :
    ‖Complex.exp (π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)‖ = 1 := by
  have e : π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12 =
      ((π * (b ^ 2 + (b ^ 2)⁻¹) / 12 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- Faddeev's function is bounded above and below in a closed left half strip. -/
theorem exists_bound_faddeevPhi_of_re_nonpos {b Y : ℝ} (hb : 0 < b) (hY : Y < (b + b⁻¹) / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, z.re ≤ 0 → |z.im| ≤ Y →
      K⁻¹ ≤ ‖Complex.faddeevPhi b z‖ ∧ ‖Complex.faddeevPhi b z‖ ≤ K := by
  have hc := isPhiHeight_default hb
  obtain ⟨K₀, hK₀, hK⟩ := norm_phiKernel_le hb hc
  set c : ℝ := π * min b b⁻¹ / 2
  have hc0 : 0 < c := by
    have : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
    positivity
  set δ : ℝ := b + b⁻¹ - 2 * Y with hδ
  set C : ℝ := ∫ t : ℝ, K₀ * Real.exp (-δ * |t|)
  refine ⟨Real.exp C, Real.exp_pos _, fun z hre him => ?_⟩
  have hz : |z.im| < (b + b⁻¹) / 2 := him.trans_lt hY
  have hle : |(∫ t : ℝ, phiKernel b z (t + c * Complex.I)).re| ≤ C := by
    refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le
      ((integrable_exp_neg_mul_abs (by linarith)).const_mul _) (Eventually.of_forall fun t => ?_))
    refine (hK z t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK₀.le
    refine (mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith))).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
  rw [faddeevPhi_eq hb hz, Complex.norm_exp, ← Real.exp_neg]
  exact ⟨Real.exp_le_exp.2 (abs_le.1 hle).1, Real.exp_le_exp.2 (abs_le.1 hle).2⟩

/-- In a closed right half strip Faddeev's function grows like the Gaussian. -/
theorem exists_bound_faddeevPhi_of_re_nonneg {b Y : ℝ} (hb : 0 < b) (hY : Y < (b + b⁻¹) / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ Y →
      K⁻¹ * Real.exp (-(2 * π * z.re * z.im)) ≤ ‖Complex.faddeevPhi b z‖ ∧
        ‖Complex.faddeevPhi b z‖ ≤ K * Real.exp (-(2 * π * z.re * z.im)) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_of_re_nonpos hb hY
  refine ⟨K, hK0, fun z hre him => ?_⟩
  obtain ⟨h1, h2⟩ := hK (-z) (by simpa using hre) (by simpa using him)
  have h := congrArg norm (faddeevPhi_mul_neg hb (him.trans_lt hY : |z.im| < (b + b⁻¹) / 2))
  rw [norm_mul, norm_mul, norm_inversion_constant, norm_exp_pi_I_sq, one_mul] at h
  have hn : 0 < ‖Complex.faddeevPhi b (-z)‖ := (inv_pos.2 hK0).trans_le h1
  have e : ‖Complex.faddeevPhi b z‖ =
      ‖Complex.faddeevPhi b (-z)‖⁻¹ * Real.exp (-(2 * π * z.re * z.im)) := by
    field_simp
    exact h
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (inv_anti₀ hn h2) (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right ((inv_le_comm₀ hn hK0).2 h1) (Real.exp_pos _).le⟩

/-- Faddeev's function is continuous along a horizontal line inside the strip. -/
theorem continuous_faddeevPhi_line {b ε : ℝ} (hb : 0 < b) (hε : |ε| < (b + b⁻¹) / 2) :
    Continuous fun t : ℝ => Complex.faddeevPhi b (t + ε * Complex.I) :=
  continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + ε * Complex.I)
      (differentiableAt_faddeevPhi hb (by simpa using hε)).continuousAt
      (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + ε * Complex.I).continuousAt

/-- The integrand is integrable on a line above the real axis inside the strip when `0 < A < B`. -/
theorem integrable_integrand {A B : ℕ} (hA : 0 < A) (hAB : A < B) {b ε : ℝ} (hb : 0 < b)
    (hε : 0 < ε) (hε' : ε < (b + b⁻¹) / 2) : Integrable (integrand A B b ε) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_faddeevPhi_of_re_nonpos hb hε'
  obtain ⟨K', hK0', hK'⟩ := exists_bound_faddeevPhi_of_re_nonneg hb hε'
  have hε0 : |ε| < (b + b⁻¹) / 2 := by rwa [abs_of_pos hε]
  set a : ℝ := 2 * π * ε
  have ha : 0 < a := by positivity
  refine ((integrable_exp_neg_mul_abs ha).const_mul (max K K' ^ B)).mono'
    (((continuous_faddeevPhi_line hb hε0).pow B).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (A : ℝ) + 1 ≤ B := by exact_mod_cast hAB
  set z : ℂ := (t : ℂ) + ε * Complex.I
  have hzre : z.re = t := by simp [z]
  have hzim : z.im = ε := by simp [z]
  have e : ‖Complex.exp (-(A : ℂ) * π * Complex.I * z ^ 2)‖ = Real.exp ((A : ℝ) * a * t) := by
    rw [Complex.norm_exp]
    congr 1
    simp [z, pow_two, a]
    ring
  rw [integrand, norm_mul, norm_pow, e]
  rcases le_total t 0 with ht | ht
  · have h := (hK z (hzre ▸ ht) (by rw [hzim, abs_of_pos hε])).2
    calc ‖Complex.faddeevPhi b z‖ ^ B * Real.exp ((A : ℝ) * a * t)
        ≤ max K K' ^ B * Real.exp ((A : ℝ) * a * t) := by gcongr; exact h.trans (le_max_left _ _)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        rw [abs_of_nonpos ht]
        have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 hA') ha.le) ht
        nlinarith
  · have h := (hK' z (hzre.symm ▸ ht) (by rw [hzim, abs_of_pos hε])).2
    rw [hzre, hzim] at h
    calc ‖Complex.faddeevPhi b z‖ ^ B * Real.exp ((A : ℝ) * a * t)
        ≤ (K' * Real.exp (-(2 * π * t * ε))) ^ B * Real.exp ((A : ℝ) * a * t) := by gcongr
      _ = K' ^ B * Real.exp ((A - B : ℝ) * (a * t)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        simp only [a]
        ring
      _ ≤ _ := by
        refine mul_le_mul (pow_le_pow_left₀ hK0'.le (le_max_right _ _) B) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (by positivity)
        rw [abs_of_nonneg ht]
        have := mul_le_mul_of_nonneg_right hB' (mul_nonneg ha.le ht)
        nlinarith

/-- The ratio integrand is a phase times the integrand with parameters one and two. -/
theorem dilogRatioIntegrand_eq {b ε : ℝ} (hb : 0 < b) (hε : |ε| < (b + b⁻¹) / 2) (t : ℝ) :
    dilogRatioIntegrand b ε t =
      Complex.exp (-(π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) *
        integrand 1 2 b ε t := by
  set z : ℂ := (t : ℂ) + ε * Complex.I
  have hz : |z.im| < (b + b⁻¹) / 2 := by simpa [z] using hε
  have h := faddeevPhi_mul_neg hb hz
  have h0 := faddeevPhi_ne_zero hb (z := -z) (by simpa using hz)
  have e : Complex.exp (-((1 : ℕ) : ℂ) * π * Complex.I * z ^ 2) =
      (Complex.exp (π * Complex.I * z ^ 2))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [dilogRatioIntegrand, integrand, e, Complex.exp_neg, div_eq_iff h0]
  change Complex.faddeevPhi b z = _ * (Complex.faddeevPhi b z ^ 2 * _) * _
  have k1 := Complex.exp_ne_zero (π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)
  have k2 := Complex.exp_ne_zero (π * Complex.I * z ^ 2)
  generalize Complex.exp (π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12) = E₁ at h k1 ⊢
  generalize Complex.exp (π * Complex.I * z ^ 2) = E₂ at h k2 ⊢
  field_simp
  linear_combination -(Complex.faddeevPhi b z) * h

/-- The ratio integrand is integrable on such a line. -/
theorem integrable_dilogRatioIntegrand {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) : Integrable (dilogRatioIntegrand b ε) := by
  rw [funext (dilogRatioIntegrand_eq hb (by rwa [abs_of_pos hε]))]
  exact (integrable_integrand one_pos one_lt_two hb hε hε').const_mul _

/-- The ratio integral is a phase times the value with parameters one and two. -/
theorem dilogRatioIntegral_eq {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hε' : ε < (b + b⁻¹) / 2) :
    dilogRatioIntegral b ε =
      Complex.exp (-(π * Complex.I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) * value 1 2 b ε := by
  rw [dilogRatioIntegral, value, ← integral_const_mul]
  exact integral_congr_ae
    (Eventually.of_forall (dilogRatioIntegrand_eq hb (by rwa [abs_of_pos hε])))

end StateIntegral
