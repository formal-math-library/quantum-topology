/-
Cut-offs for operators with walls.
-/
import Canon.Lemmas.Calculus.SmoothTransition
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator

/-!
# Cut-offs behind a barrier

Behind a barrier solutions of an equation with walls are cut off.

## Main results

* `SeibergWitten.DiscSurface.exists_smoothStep`: smooth steps.
* `SeibergWitten.DiscSurface.integral_norm_sq_cutoff_le`: the error of a cut-off.
* `SeibergWitten.DiscSurface.IsWallOperator.contDiffOn`: operators with walls have smooth and
  bounded coefficients.
-/

open Complex MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- **Smooth steps** of length `L`. -/
theorem exists_smoothStep : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₁ : ℝ) {L : ℝ}, 0 < L → ∃ χ : ℝ → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x, x₁ ≤ x → χ x = 1) ∧
      (∀ x, x ≤ x₁ - L → χ x = 0) ∧ (∀ x, |deriv χ x| ≤ C / L) ∧ ∀ x, x₁ ≤ x → deriv χ x = 0 := by
  obtain ⟨c, hc⟩ := Real.smoothTransition.exists_norm_iteratedFDeriv_le 1
  refine ⟨c, (norm_nonneg _).trans (hc 0), fun x₁ L hL => ?_⟩
  have h1 (x : ℝ) (hx : x₁ ≤ x) : Real.smoothTransition ((x - x₁) / L + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [div_nonneg (sub_nonneg.2 hx) hL.le])
  refine ⟨fun x => Real.smoothTransition ((x - x₁) / L + 1), Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const L).add contDiff_const), fun x =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h1, fun x hx =>
        Real.smoothTransition.zero_of_nonpos ?_, fun x => ?_, fun x hx => IsLocalMax.deriv_eq_zero
          (.of_forall fun y => (Real.smoothTransition.le_one _).trans_eq (h1 x hx).symm)⟩
  · have : (x - x₁) / L ≤ -1 := (div_le_iff₀ hL).2 (by linarith)
    linarith
  · have h2 : HasDerivAt (fun x => Real.smoothTransition ((x - x₁) / L + 1))
        (deriv Real.smoothTransition ((x - x₁) / L + 1) * (1 / L)) x :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
        ((((hasDerivAt_id x).sub_const x₁).div_const L).add_const 1)
    have h3 := hc ((x - x₁) / L + 1)
    rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at h3
    rw [h2.deriv, mul_one_div, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right h3 hL.le

/-- A large factor on a set where a function is small. -/
theorem integral_sq_mul_le {ρ : ℂ → ℝ} {C r N : ℝ} {U : Set ℂ} (hρ : Continuous ρ) (hr : 0 < r)
    (hρC : ∀ z, |ρ z| ≤ C / r) (hρU : ∀ z ∉ U, ρ z = 0) {g : ℂ → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (h : ∫ z in U, ‖g z‖ ^ 2 ≤ r ^ 2 * N) :
    ∫ z, ρ z ^ 2 * ‖g z‖ ^ 2 ≤ C ^ 2 * N := by
  have h1 : Integrable fun z : ℂ => ρ z ^ 2 * ‖g z‖ ^ 2 :=
    ((hρ.pow 2).mul (hg.norm.pow 2)).integrable_of_hasCompactSupport
      (hgc.mono fun z hz h => hz (by simp [h]))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz => by
    rw [hρU z hz, zero_pow two_ne_zero, zero_mul]]
  calc ∫ z in U, ρ z ^ 2 * ‖g z‖ ^ 2
    _ ≤ ∫ z in U, (C / r) ^ 2 * ‖g z‖ ^ 2 :=
        integral_mono h1.integrableOn ((integrable_norm_sq hg hgc).integrableOn.const_mul _)
          fun z => mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hρC z)).1 (abs_le.1 (hρC z)).2)
            (sq_nonneg _)
    _ ≤ (C / r) ^ 2 * (r ^ 2 * N) := by
        rw [integral_const_mul]
        gcongr
    _ = C ^ 2 * N := by
        field_simp

/-- The derivatives of a product of functions of the two coordinates. -/
theorem fderiv_mul_re_im {β χ : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hχ : ContDiff ℝ ∞ χ) (z : ℂ) :
    fderiv ℝ (fun z : ℂ => β z.im * χ z.re) z 1 = β z.im * deriv χ z.re ∧
      fderiv ℝ (fun z : ℂ => β z.im * χ z.re) z I = deriv β z.im * χ z.re := by
  have h1 : HasFDerivAt (fun z : ℂ => β z.im) (deriv β z.im • imCLM) z :=
    (hβ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => χ z.re) (deriv χ z.re • reCLM) z :=
    (hχ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun z : ℂ => β z.im * χ z.re) _ z := h1.mul h2
  rw [h3.fderiv]
  simp [mul_comm]

/-- The coefficients of an operator with walls are smooth and bounded. -/
theorem IsWallOperator.contDiffOn {K κ ℓ r τ : ℝ} {p q : ℂ} {V : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C) :
    ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ A' V ∧ ContDiffOn ℝ ∞ C V ∧
      ∀ z ∈ V, ‖A z‖ ≤ 2 ∧ ‖A' z‖ ≤ 2 := by
  obtain ⟨M, N, S, hM, hN, hS, -, h1⟩ := h.exists_factors
  have hm (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f V) :
      ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.mul ℝ ℂ (f z)) V :=
    (ContinuousLinearMap.contDiff _).comp_contDiffOn hf
  refine ⟨(hm _ (hM.mul (contDiffOn_const (c := I)))).congr fun z hz => ?_,
    (hm _ (hM.mul hN)).congr fun z hz => ?_, ((hm _ hM).clm_comp hS).congr fun z hz => ?_,
      fun z hz => ?_⟩
  · ext1 b
    rw [((h1 z hz).2.2.2.2 b).1, ContinuousLinearMap.mul_apply', mul_assoc]
  · ext1 b
    rw [((h1 z hz).2.2.2.2 b).2.1, ContinuousLinearMap.mul_apply', mul_assoc]
  · ext1 b
    rw [((h1 z hz).2.2.2.2 b).2.2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  · obtain ⟨h2, h3, -, -, h4⟩ := h1 z hz
    have h5 : ‖M z‖ ≤ 9 / 8 := by
      have := norm_le_norm_add_norm_sub' (M z) 1
      rw [norm_one] at this
      linarith
    have h6 : ‖N z‖ ≤ 9 / 8 := by
      have := norm_le_norm_add_norm_sub' (N z) τ
      rw [norm_real, Real.norm_eq_abs, h.abs_sign] at this
      linarith
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun b => ?_,
      ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun b => ?_⟩
    · rw [(h4 b).1, norm_mul, norm_mul, norm_I, one_mul]
      gcongr
      linarith
    · rw [(h4 b).2.1, norm_mul, norm_mul, ← mul_assoc]
      gcongr
      nlinarith [norm_nonneg (M z), norm_nonneg (N z)]

/-- The error of a cut-off with the derivatives `φ` and `φ'`. -/
theorem integral_norm_sq_cutoff_le {A A' : ℂ → ℂ →L[ℝ] ℂ} (hA : ∀ z, ‖A z‖ ≤ 2 ∧ ‖A' z‖ ≤ 2)
    {g : ℂ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {φ φ' : ℂ → ℝ} {ε : ℝ} (hφ : ∀ z, φ z ^ 2 ≤ ρ z.re ∧ |φ' z| ≤ ε) :
    ∫ z, ‖φ z • A z (g z) + φ' z • A' z (g z)‖ ^ 2 ≤
      8 * (∫ z : ℂ, ρ z.re * ‖g z‖ ^ 2) + 8 * ε ^ 2 * ∫ z, ‖g z‖ ^ 2 := by
  have h1 := integrable_norm_sq hg hgc
  have h2 : Integrable fun z : ℂ => ρ z.re * ‖g z‖ ^ 2 :=
    ((hρ.comp continuous_re).mul (hg.norm.pow 2)).integrable_of_hasCompactSupport
      (hgc.mono fun z hz h => hz (by simp [h]))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h2.const_mul 8)
    (h1.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) ((h2.const_mul 8).add
    (h1.const_mul _)) (.of_forall fun z => ?_)
  have h3 : ‖φ z • A z (g z)‖ ^ 2 ≤ 4 * (ρ z.re * ‖g z‖ ^ 2) := by
    have h4 := (A z).le_of_opNorm_le (hA z).1 (g z)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h5 := mul_le_mul (hφ z).1 (pow_le_pow_left₀ (norm_nonneg _) h4 2) (sq_nonneg _)
      ((sq_nonneg _).trans (hφ z).1)
    linarith
  have h4 : ‖φ' z • A' z (g z)‖ ^ 2 ≤ 4 * (ε ^ 2 * ‖g z‖ ^ 2) := by
    have h4 := (A' z).le_of_opNorm_le (hA z).2 (g z)
    rw [norm_smul, mul_pow, Real.norm_eq_abs]
    have h5 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hφ z).2 2)
      (pow_le_pow_left₀ (norm_nonneg _) h4 2) (sq_nonneg _) (sq_nonneg _)
    linarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (φ z • A z (g z)) (φ' z • A' z (g z))) 2
  show _ ≤ 8 * (ρ z.re * ‖g z‖ ^ 2) + 8 * ε ^ 2 * ‖g z‖ ^ 2
  nlinarith [sq_nonneg (‖φ z • A z (g z)‖ - ‖φ' z • A' z (g z)‖)]

end SeibergWitten.DiscSurface
