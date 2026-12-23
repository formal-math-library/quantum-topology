import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The kernel `exp (-θ t) / cosh (π t)`

Contour integrals on strips and the uniqueness property of the kernels `exp (-θ t) / cosh (π t)`,
`|θ| < π`, as used to solve the sandwich identity of modular theory.

## Main results

* `TomitaTakesaki.integral_line_eq`: moving a horizontal line of integration.
* `TomitaTakesaki.integral_kernel_strip`: the mean value property on the strip `|Im z| ≤ 1/2`.
* `TomitaTakesaki.eq_zero_of_integral_kernel_eq_zero`: uniqueness.
-/

open Filter Topology MeasureTheory Set Complex

namespace TomitaTakesaki

/-- A two-sided exponential decay is integrable. -/
theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ => Real.exp (-c * |t|) := by
  refine ((integrable_inv_one_add_sq).const_mul (1 + 2 / c ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg]
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg t))
  rw [mul_pow, sq_abs] at h
  have h0 : 0 ≤ c * |t| := mul_nonneg hc.le (abs_nonneg t)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
    div_le_iff₀ (Real.exp_pos _)]
  have e : (1 + 2 / c ^ 2) * (1 + c ^ 2 * t ^ 2 / 2) =
      1 + t ^ 2 + (2 / c ^ 2 + c ^ 2 * t ^ 2 / 2) := by field_simp; ring
  calc 1 + t ^ 2 ≤ (1 + 2 / c ^ 2) * (1 + c ^ 2 * t ^ 2 / 2) := by
        rw [e]
        have : 0 ≤ 2 / c ^ 2 + c ^ 2 * t ^ 2 / 2 := by positivity
        linarith
    _ ≤ _ := by gcongr; linarith

/-- The kernel. -/
noncomputable def kernel (θ t : ℝ) : ℝ := Real.exp (-θ * t) / Real.cosh (Real.pi * t)

/-- The kernel is continuous. -/
@[fun_prop]
theorem continuous_kernel (θ : ℝ) : Continuous (kernel θ) :=
  Continuous.div (by fun_prop) (by fun_prop) fun t => (Real.cosh_pos _).ne'

/-- The kernel is nonnegative. -/
theorem kernel_nonneg (θ t : ℝ) : 0 ≤ kernel θ t :=
  div_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

/-- The kernel decays exponentially. -/
theorem kernel_le (θ t : ℝ) : kernel θ t ≤ 2 * Real.exp (-(Real.pi - |θ|) * |t|) := by
  rw [kernel, div_le_iff₀ (Real.cosh_pos _)]
  have hc : Real.exp (Real.pi * |t|) / 2 ≤ Real.cosh (Real.pi * t) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  have e : Real.exp (-θ * t) ≤ Real.exp (|θ| * |t|) := Real.exp_le_exp.2 (by
    rw [← abs_mul, neg_mul]; exact neg_le_abs _)
  calc Real.exp (-θ * t) ≤ Real.exp (|θ| * |t|) := e
    _ = 2 * Real.exp (-(Real.pi - |θ|) * |t|) * (Real.exp (Real.pi * |t|) / 2) := by
        rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add, mul_div_cancel₀ _ two_ne_zero]
        congr 1; ring
    _ ≤ _ := by gcongr

/-- The kernel is integrable. -/
theorem integrable_kernel {θ : ℝ} (hθ : |θ| < Real.pi) : Integrable (kernel θ) :=
  ((integrable_exp_neg_abs (sub_pos.2 hθ)).const_mul 2).mono'
    (continuous_kernel θ).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (kernel_nonneg θ t)]; exact kernel_le θ t)

/-- A bounded continuous function times the kernel is integrable. -/
theorem integrable_kernel_mul {θ : ℝ} (hθ : |θ| < Real.pi) {h : ℝ → ℂ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ t, ‖h t‖ ≤ C) : Integrable fun t => (kernel θ t : ℂ) * h t :=
  (integrable_kernel hθ).ofReal.mul_bdd hh.aestronglyMeasurable (Eventually.of_forall hC)

/-- Two horizontal lines give the same integral when the function decays in the strip between. -/
theorem integral_line_eq {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (s : Set ℂ) (hs : s.Countable)
    (hc : ContinuousOn f {z | z.im ∈ Icc a b})
    (hd : ∀ z ∉ s, z.im ∈ Ioo a b → DifferentiableAt ℂ f z)
    {g : ℝ → ℝ} (hg : Integrable g) (hg0 : Tendsto g atTop (𝓝 0)) (hg0' : Tendsto g atBot (𝓝 0))
    (hb : ∀ t : ℝ, ∀ y ∈ Icc a b, ‖f (t + y * I)‖ ≤ g t) :
    ∫ t : ℝ, f (t + a * I) = ∫ t : ℝ, f (t + b * I) := by
  have hint : ∀ y ∈ Icc a b, Integrable fun t : ℝ => f (t + y * I) := fun y hy =>
    hg.mono' (hc.comp_continuous (by fun_prop) fun t => by simpa using hy).aestronglyMeasurable
      (Eventually.of_forall fun t => hb t y hy)
  have hv : ∀ l : Filter ℝ, Tendsto g l (𝓝 0) →
      Tendsto (fun T : ℝ => ∫ y : ℝ in a..b, f (T + y * I)) l (𝓝 0) := fun l hl => by
    refine squeeze_zero_norm (a := fun T => g T * |b - a|) (fun T => ?_)
      (by simpa using hl.mul_const |b - a|)
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hab] at hy
    exact hb T y ⟨hy.1.le, hy.2⟩
  have hA : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f (t + a * I)) atTop
      (𝓝 (∫ t : ℝ, f (t + a * I))) :=
    intervalIntegral_tendsto_integral (hint a ⟨le_rfl, hab⟩) tendsto_neg_atTop_atBot tendsto_id
  have hB : Tendsto (fun T : ℝ => ∫ t : ℝ in (-T)..T, f (t + b * I)) atTop
      (𝓝 (∫ t : ℝ, f (t + b * I))) :=
    intervalIntegral_tendsto_integral (hint b ⟨hab, le_rfl⟩) tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, (∫ t : ℝ in (-T)..T, f (t + a * I)) -
      (∫ t : ℝ in (-T)..T, f (t + b * I)) + I • (∫ y : ℝ in a..b, f (T + y * I)) -
      I • (∫ y : ℝ in a..b, f ((-T : ℝ) + y * I)) = 0 := fun T => by
    have h := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
      ((-T : ℝ) + a * I) (T + b * I) s hs (hc.mono fun z hz => by
        simp only [mem_reProdIm, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add] at hz
        rw [uIcc_of_le hab] at hz
        exact hz.2)
      fun z hz => by
        obtain ⟨hz, hzs⟩ := hz
        simp only [mem_reProdIm, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
          mul_zero, add_zero, zero_add, min_eq_left hab, max_eq_right hab] at hz
        exact hd z hzs hz.2
    simpa using h
  have hlim := ((hA.sub hB).add ((hv atTop hg0).const_smul I)).sub
    (((hv atBot hg0').comp tendsto_neg_atTop_atBot).const_smul I)
  rw [smul_zero, add_zero, sub_zero] at hlim
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun T => (hrect T).symm))

/-- The hyperbolic sine is large far out along horizontal lines. -/
theorem exp_abs_le_norm_sinh (z : ℂ) (h : 1 ≤ |z.re|) :
    Real.exp |z.re| / 4 ≤ ‖sinh z‖ := by
  have h1 : ‖exp z‖ - ‖exp (-z)‖ ≤ ‖exp z - exp (-z)‖ := norm_sub_norm_le _ _
  have h2 : ‖exp (-z)‖ - ‖exp z‖ ≤ ‖exp z - exp (-z)‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  rw [norm_exp, norm_exp, neg_re] at h1 h2
  have hs : ‖sinh z‖ = ‖exp z - exp (-z)‖ / 2 := by
    rw [Complex.sinh, norm_div, RCLike.norm_ofNat]
  have hkey : ∀ x : ℝ, 1 ≤ x → Real.exp x / 2 ≤ Real.exp x - Real.exp (-x) := fun x hx => by
    have e1 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have e2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  rw [hs]
  rcases le_total 0 z.re with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    linarith [hkey _ h]
  · rw [abs_of_nonpos hx] at h ⊢
    have := hkey _ h
    rw [neg_neg] at this
    linarith

/-- The hyperbolic sine of `π z` vanishes in the closed strip `|Im z| ≤ 1/2` only at zero. -/
theorem sinh_pi_mul_ne_zero {z : ℂ} (hz : z ≠ 0) (h : |z.im| ≤ 1 / 2) :
    sinh ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h0
  have h2 : exp ((Real.pi : ℂ) * z) = exp (-((Real.pi : ℂ) * z)) := by
    rw [Complex.sinh, div_eq_zero_iff, sub_eq_zero] at h0
    exact h0.resolve_right two_ne_zero
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz' : z = (n : ℂ) * I := by
    refine mul_left_cancel₀ hpi (mul_left_cancel₀ two_ne_zero ?_)
    linear_combination hn
  have him : z.im = n := by rw [hz']; simp
  have hn0 : n = 0 := by
    rw [him, ← Int.cast_abs] at h
    have h1 : |n| < 1 := by
      exact_mod_cast (h.trans_lt (by norm_num) : ((|n| : ℤ) : ℝ) < 1)
    exact abs_eq_zero.1 (by linarith [abs_nonneg n])
  exact hz (by rw [hz', hn0]; simp)

/-- The value on the lines `Im z = ± 1/2`. -/
theorem sinh_pi_mul_half (t : ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    sinh ((Real.pi : ℂ) * (t + (σ / 2 : ℝ) * I)) = (σ : ℂ) * I * Real.cosh (Real.pi * t) := by
  rw [mul_add, ← mul_assoc, ← ofReal_mul, ← ofReal_mul, sinh_add, cosh_mul_I, sinh_mul_I,
    ofReal_cosh]
  rcases hσ with rfl | rfl
  · rw [show (Real.pi * (1 / 2) : ℝ) = Real.pi / 2 by ring, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [mul_comm]
  · rw [show (Real.pi * (-1 / 2) : ℝ) = -(Real.pi / 2) by ring, ← ofReal_cos, ← ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [mul_comm]

/-- **Mean value property on the strip.** For a function differentiable everywhere and bounded on
the strip `|Im z| ≤ 1/2` the value at zero is given by the boundary values against the kernel. -/
theorem integral_kernel_strip {G : ℂ → ℂ} (hG : Differentiable ℂ G) {C : ℝ}
    (hC : ∀ z : ℂ, |z.im| ≤ 1 / 2 → ‖G z‖ ≤ C) {θ : ℝ} (hθ : |θ| < Real.pi) :
    ∫ t : ℝ, (kernel θ t : ℂ) * (exp (θ / 2 * I) * G (t + (-1 / 2 : ℝ) * I) +
      exp (-(θ / 2) * I) * G (t + (1 / 2 : ℝ) * I)) =
      2 * G 0 * ((∫ t : ℝ, kernel 0 t : ℝ) : ℂ) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  set ψ : ℂ → ℂ := fun z => exp (-(θ : ℂ) * z) * G z with hψ
  set S : ℂ → ℂ := fun z => sinh ((Real.pi : ℂ) * z) with hS
  have hψd : Differentiable ℂ ψ := by fun_prop
  have hSd : Differentiable ℂ S := by fun_prop
  set Φ : ℂ → ℂ := fun z => dslope ψ 0 z / dslope S 0 z with hΦ
  have hS0 : S 0 = 0 := by simp [hS]
  have hΦne : ∀ z : ℂ, z ≠ 0 → Φ z = (ψ z - ψ 0) / S z := fun z hz => by
    simp only [hΦ]
    rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_field, slope_def_field, hS0]
    simp only [sub_zero, hψ]
    rw [div_div_div_cancel_right₀ hz]
  have hden : ∀ z : ℂ, |z.im| ≤ 1 / 2 → dslope S 0 z ≠ 0 := fun z hz => by
    by_cases h0 : z = 0
    · rw [h0, dslope_same]
      have : HasDerivAt S ((Real.pi : ℂ) * cosh ((Real.pi : ℂ) * 0)) 0 := by
        simpa [hS, mul_comm] using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csinh
      rw [this.deriv]
      simp [Real.pi_ne_zero]
    · rw [dslope_of_ne _ h0, slope_def_field, hS0, sub_zero, sub_zero]
      exact div_ne_zero (sinh_pi_mul_ne_zero h0 hz) h0
  have hcont : ∀ z : ℂ, |z.im| ≤ 1 / 2 → ContinuousAt Φ z := fun z hz => by
    refine ContinuousAt.div ?_ ?_ (hden z hz)
    · rcases eq_or_ne z 0 with rfl | h
      · exact continuousAt_dslope_same.2 (hψd 0)
      · exact (continuousAt_dslope_of_ne h).2 (hψd z).continuousAt
    · rcases eq_or_ne z 0 with rfl | h
      · exact continuousAt_dslope_same.2 (hSd 0)
      · exact (continuousAt_dslope_of_ne h).2 (hSd z).continuousAt
  have hstrip : ∀ {z : ℂ}, z.im ∈ Icc (-1 / 2 : ℝ) (1 / 2) → |z.im| ≤ 1 / 2 := fun hz =>
    abs_le.2 ⟨by linarith [hz.1], hz.2⟩
  set K := {z : ℂ | z.re ∈ Icc (-1 : ℝ) 1 ∧ z.im ∈ Icc (-1 / 2 : ℝ) (1 / 2)}
  have hK : IsCompact K := by
    have : K = Icc (-1 : ℝ) 1 ×ℂ Icc (-1 / 2 : ℝ) (1 / 2) := rfl
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := Φ) fun z hz => (hcont z (hstrip hz.2)).continuousWithinAt
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by simp, by norm_num⟩)
  have hπθ : 0 < Real.pi - |θ| := sub_pos.2 hθ
  set A := 8 * C + B * Real.exp (Real.pi - |θ|) with hA
  have hdec : Tendsto (fun x : ℝ => A * Real.exp (-(Real.pi - |θ|) * x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hπθ))).const_mul A
  have hmove := integral_line_eq (f := Φ) (a := -1 / 2) (b := 1 / 2) (by norm_num) {0}
    (countable_singleton 0) (fun z hz => (hcont z (hstrip hz)).continuousWithinAt)
    (fun z hz hzi => ((differentiableAt_dslope_of_ne (by simpa using hz)).2 (hψd z)).div
      ((differentiableAt_dslope_of_ne (by simpa using hz)).2 (hSd z))
      (hden z (hstrip ⟨hzi.1.le, hzi.2.le⟩)))
    (g := fun t => A * Real.exp (-(Real.pi - |θ|) * |t|))
    ((integrable_exp_neg_abs hπθ).const_mul _)
    (hdec.comp tendsto_abs_atTop_atTop) (hdec.comp tendsto_abs_atBot_atTop)
    fun t y hy => by
      have hAe : 0 ≤ Real.exp (-(Real.pi - |θ|) * |t|) := (Real.exp_pos _).le
      rcases le_total |t| 1 with ht | ht
      · refine (hB _ ⟨by simpa using abs_le.1 ht, by simpa using hy⟩).trans ?_
        have h1 : 1 ≤ Real.exp (Real.pi - |θ|) * Real.exp (-(Real.pi - |θ|) * |t|) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        have := mul_le_mul_of_nonneg_left h1 hB0
        rw [mul_one, ← mul_assoc] at this
        refine this.trans (mul_le_mul_of_nonneg_right ?_ hAe)
        rw [hA]; linarith
      · set z : ℂ := t + y * I
        have hzi : |z.im| ≤ 1 / 2 := hstrip (by simpa [z] using hy)
        have hz0 : z ≠ 0 := fun h => by
          have := congrArg Complex.re h
          simp [z] at this
          simp [this] at ht
          norm_num at ht
        rw [hΦne z hz0]
        have hden' : Real.exp (Real.pi * |t|) / 4 ≤ ‖S z‖ := by
          have hre : |((Real.pi : ℂ) * z).re| = Real.pi * |t| := by
            simp [z, abs_mul, abs_of_pos Real.pi_pos]
          rw [← hre]
          refine exp_abs_le_norm_sinh _ ?_
          rw [hre]; nlinarith [Real.pi_gt_three]
        have hnum : ‖ψ z - ψ 0‖ ≤ 2 * C * Real.exp (|θ| * |t|) := by
          have e : ‖exp (-(θ : ℂ) * z)‖ ≤ Real.exp (|θ| * |t|) := by
            rw [norm_exp]
            refine Real.exp_le_exp.2 ?_
            simp [z]
            rw [← abs_mul]; exact neg_le_abs _
          calc ‖ψ z - ψ 0‖ ≤ ‖ψ z‖ + ‖ψ 0‖ := norm_sub_le _ _
            _ ≤ Real.exp (|θ| * |t|) * C + C := by
              refine add_le_add ?_ ?_
              · rw [hψ, norm_mul]
                exact mul_le_mul e (hC z hzi) (norm_nonneg _) (Real.exp_pos _).le
              · simpa [hψ] using hC 0 (by simp)
            _ ≤ 2 * C * Real.exp (|θ| * |t|) := by
              have : 1 ≤ Real.exp (|θ| * |t|) := Real.one_le_exp (by positivity)
              nlinarith
        rw [norm_div]
        refine (div_le_div₀ (by positivity) hnum (by positivity) hden').trans ?_
        have e2 : 2 * C * Real.exp (|θ| * |t|) / (Real.exp (Real.pi * |t|) / 4) =
            8 * C * Real.exp (-(Real.pi - |θ|) * |t|) := by
          rw [div_div_eq_mul_div, div_eq_iff (Real.exp_pos _).ne', mul_assoc (8 * C),
            ← Real.exp_add]
          ring_nf
        rw [e2]
        refine mul_le_mul_of_nonneg_right ?_ hAe
        rw [hA]
        have : 0 ≤ B * Real.exp (Real.pi - |θ|) := by positivity
        linarith
  have hline : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ t : ℝ, Φ (t + (σ / 2 : ℝ) * I) =
      -(σ : ℂ) * I * ((kernel θ t : ℂ) * (exp (-((σ : ℂ) * θ / 2) * I) * G (t + (σ / 2 : ℝ) * I)) -
        G 0 * (kernel 0 t : ℂ)) := by
    intro σ hσ t
    have hne : ((t : ℂ) + (σ / 2 : ℝ) * I) ≠ 0 := fun h => by
      have := congrArg Complex.im h
      rcases hσ with rfl | rfl <;> simp at this
    rw [hΦne _ hne, hS]
    simp only []
    rw [sinh_pi_mul_half t σ hσ]
    have hc : (Real.cosh (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
    have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
    have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
    have hexp : exp (-(θ : ℂ) * ((t : ℂ) + (σ / 2 : ℝ) * I)) =
        (Real.exp (-θ * t) : ℂ) * exp (-((σ : ℂ) * θ / 2) * I) := by
      rw [ofReal_exp, ← exp_add]; push_cast; ring_nf
    simp only [hψ, kernel]
    rw [hexp, mul_zero, exp_zero, one_mul]
    simp only [neg_zero, zero_mul, Real.exp_zero, ofReal_div, ofReal_one]
    have hinv : ((σ : ℂ) * I)⁻¹ = -(σ : ℂ) * I := by
      rw [mul_inv, inv_I, inv_eq_of_mul_eq_one_right hσ2, mul_neg, neg_mul]
    rw [div_eq_mul_inv, mul_inv ((σ : ℂ) * I), hinv]
    ring
  have hint : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → Integrable fun t : ℝ =>
      (kernel θ t : ℂ) * (exp (-((σ : ℂ) * θ / 2) * I) * G (t + (σ / 2 : ℝ) * I)) := by
    intro σ hσ
    have hGc := hG.continuous
    refine integrable_kernel_mul hθ (by fun_prop) (C := C) fun t => ?_
    rw [norm_mul, norm_exp]
    have h0 : Real.exp (-((σ : ℂ) * θ / 2) * I).re = 1 := by simp
    rw [h0, one_mul]
    refine hC _ ?_
    rcases hσ with rfl | rfl <;> norm_num
  have h0i : Integrable fun t : ℝ => G 0 * (kernel 0 t : ℂ) :=
    ((integrable_kernel (by simpa using Real.pi_pos)).ofReal).const_mul _
  rw [show (-1 / 2 : ℝ) = ((-1 : ℝ) / 2) from rfl] at hmove
  simp only [hline (-1) (Or.inr rfl), hline 1 (Or.inl rfl), integral_const_mul] at hmove
  rw [integral_sub (hint _ (Or.inr rfl)) h0i, integral_sub (hint _ (Or.inl rfl)) h0i,
    integral_const_mul, integral_complex_ofReal] at hmove
  have hsplit : (∫ t : ℝ, (kernel θ t : ℂ) * (exp (θ / 2 * I) * G (t + (-1 / 2 : ℝ) * I) +
      exp (-(θ / 2) * I) * G (t + (1 / 2 : ℝ) * I))) =
      (∫ t : ℝ, (kernel θ t : ℂ) *
        (exp (-(((-1 : ℝ) : ℂ) * θ / 2) * I) * G (t + ((-1 : ℝ) / 2 : ℝ) * I))) +
      ∫ t : ℝ, (kernel θ t : ℂ) *
        (exp (-(((1 : ℝ) : ℂ) * θ / 2) * I) * G (t + ((1 : ℝ) / 2 : ℝ) * I)) := by
    rw [← integral_add (hint _ (Or.inr rfl)) (hint _ (Or.inl rfl))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [mul_add]
    congr 1 <;> · congr 3; push_cast; ring
  rw [hsplit]
  generalize (∫ t : ℝ, (kernel θ t : ℂ) *
    (exp (-(((-1 : ℝ) : ℂ) * θ / 2) * I) * G (t + ((-1 : ℝ) / 2 : ℝ) * I))) = P at hmove ⊢
  generalize (∫ t : ℝ, (kernel θ t : ℂ) *
    (exp (-(((1 : ℝ) : ℂ) * θ / 2) * I) * G (t + ((1 : ℝ) / 2 : ℝ) * I))) = Q at hmove ⊢
  push_cast at hmove
  linear_combination (-I) * hmove +
    (P + Q - 2 * G 0 * ((∫ t : ℝ, kernel 0 t : ℝ) : ℂ)) * I_mul_I

/-- The total mass of the kernel at `θ = 0` is positive. -/
theorem integral_kernel_zero_pos : 0 < ∫ t : ℝ, kernel 0 t :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_kernel 0)
    (integrable_kernel (by simpa using Real.pi_pos)) (kernel_nonneg 0)
    (x := 0) (by simp [kernel])

/-- **Uniqueness.** A bounded continuous function orthogonal to all the kernels is zero. -/
theorem eq_zero_of_integral_kernel_eq_zero {h : ℝ → ℂ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ t, ‖h t‖ ≤ C)
    (h0 : ∀ θ : ℝ, |θ| < Real.pi → ∫ t : ℝ, (kernel θ t : ℂ) * h t = 0) : h = 0 := by
  set g : ℝ → ℂ := fun t => (kernel 0 t : ℂ) * h t with hg
  set F : ℂ → ℂ := fun z => ∫ t : ℝ, exp (-z * t) * g t with hF
  set U : Set ℂ := {z | |z.re| < Real.pi} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hgc : Continuous g := by fun_prop
  have hgi : ∀ z : ℂ, |z.re| < Real.pi → Integrable fun t : ℝ => exp (-z * t) * g t := by
    intro z hz
    refine (((integrable_exp_neg_abs (sub_pos.2 hz)).const_mul (2 * C))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
    have hk : ‖exp (-z * t) * g t‖ = kernel z.re t * ‖h t‖ := by
      rw [hg, norm_mul, norm_mul, norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (kernel_nonneg 0 t), kernel, kernel]
      simp [neg_mul]; ring
    rw [hk]
    calc kernel z.re t * ‖h t‖ ≤ 2 * Real.exp (-(Real.pi - |z.re|) * |t|) * C :=
          mul_le_mul (kernel_le _ t) (hC t) (norm_nonneg _) (by positivity)
      _ = 2 * C * Real.exp (-(Real.pi - |z.re|) * |t|) := by ring
  have hFd : DifferentiableOn ℂ F U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    set d := (Real.pi - |z.re|) / 3
    have hd0 : 0 < d := div_pos (sub_pos.2 hz) three_pos
    refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun w (t : ℝ) => exp (-w * t) * g t)
      (F' := fun w (t : ℝ) => exp (-w * t) * (-(t : ℂ)) * g t)
      (bound := fun t => 2 * C * (1 / d) * Real.exp (-d * |t|))
      (Metric.ball_mem_nhds z hd0)
      (Eventually.of_forall fun w => Continuous.aestronglyMeasurable (by fun_prop))
      (hgi z hz) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t w hw => ?_)
      ((integrable_exp_neg_abs hd0).const_mul _)
      (Eventually.of_forall fun t w _ => ?_)).2.differentiableAt)
    · have hw' : |w.re| ≤ |z.re| + d := by
        have h1 := (Complex.abs_re_le_norm (w - z)).trans (mem_ball_iff_norm.1 hw).le
        rw [sub_re] at h1
        calc |w.re| = |z.re + (w.re - z.re)| := by rw [add_sub_cancel]
          _ ≤ |z.re| + |w.re - z.re| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hk : ‖exp (-w * t) * (-(t : ℂ)) * g t‖ = |t| * (kernel w.re t * ‖h t‖) := by
        rw [hg, norm_mul, norm_mul, norm_mul, norm_exp, norm_neg, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (kernel_nonneg 0 t), Real.norm_eq_abs, kernel,
          kernel]
        simp [neg_mul]; ring
      rw [hk]
      have h3 : Real.exp (-(Real.pi - |w.re|) * |t|) ≤ Real.exp (-d * |t|) * Real.exp (-d * |t|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : 2 * d ≤ Real.pi - |w.re| := by
          show 2 * ((Real.pi - |z.re|) / 3) ≤ _
          rw [show d = (Real.pi - |z.re|) / 3 from rfl] at hw'
          linarith
        nlinarith [abs_nonneg t]
      have h4 : |t| * Real.exp (-d * |t|) ≤ 1 / d := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hd0]
        linarith [Real.add_one_le_exp (d * |t|)]
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      calc |t| * (kernel w.re t * ‖h t‖)
          ≤ |t| * (2 * Real.exp (-(Real.pi - |w.re|) * |t|) * C) := by
            gcongr
            · exact kernel_le _ t
            · exact hC t
        _ ≤ |t| * (2 * (Real.exp (-d * |t|) * Real.exp (-d * |t|)) * C) := by gcongr
        _ = 2 * C * Real.exp (-d * |t|) * (|t| * Real.exp (-d * |t|)) := by ring
        _ ≤ 2 * C * Real.exp (-d * |t|) * (1 / d) := by gcongr
        _ = _ := by ring
    · have h1 : HasDerivAt (fun u : ℂ => -u * t) (-(t : ℂ)) w := by
        simpa using (hasDerivAt_id w).neg.mul_const (t : ℂ)
      exact h1.cexp.mul_const _
  have hF0 : ∀ θ : ℝ, |θ| < Real.pi → F θ = 0 := fun θ hθ => by
    rw [← h0 θ hθ]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hg]
    rw [← mul_assoc]
    congr 1
    simp [kernel, ofReal_exp, div_eq_mul_inv]
  have hconv : Convex ℝ U := by
    have : U = Complex.re ⁻¹' Ioo (-Real.pi) Real.pi := by
      ext z; simp [hU, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage Complex.reLm
  have hzero : EqOn F 0 U := by
    refine (hFd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hconv.isPreconnected (z₀ := 0) (by simp [hU, Real.pi_pos]) ?_
    have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa [Function.comp_def] using
        (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => ?_⟩
      show ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0
      exact_mod_cast (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)
    refine hseq.frequently (Eventually.of_forall fun n => hF0 _ ?_).frequently
    rw [abs_of_pos (by positivity)]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hgint : Integrable g := by
    simpa using hgi 0 (by simpa using Real.pi_pos)
  have hfour : FourierTransform.fourier g = 0 := by
    funext ξ
    rw [Pi.zero_apply, Real.fourier_real_eq_integral_exp_smul]
    have e := hzero (show (2 * Real.pi * ξ : ℂ) * I ∈ U by simp [hU, Real.pi_pos])
    rw [Pi.zero_apply, hF] at e
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) e
    show exp _ • g t = exp _ * g t
    rw [smul_eq_mul]
    congr 2
    push_cast; ring
  have hinv := hgc.fourierInv_fourier_eq hgint (by rw [hfour]; exact integrable_zero _ _ _)
  rw [hfour] at hinv
  funext t
  have hz : g t = 0 := by
    rw [← hinv, Real.fourierInv_eq']
    simp
  simp only [hg, mul_eq_zero, ofReal_eq_zero, kernel, div_eq_zero_iff, Real.exp_ne_zero,
    (Real.cosh_pos _).ne', false_or] at hz
  exact hz

end TomitaTakesaki
