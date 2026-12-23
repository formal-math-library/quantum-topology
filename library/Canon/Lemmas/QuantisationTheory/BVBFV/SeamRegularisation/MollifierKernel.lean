/-
The average over translations of a form which is only integrable.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Mollifier
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The kernel of the mollifier

The average of a form on `X`, pulled back to `X × ℝ`, over the translations proportional to a
positive width is the integral of the form against a smooth kernel with locally bounded support.
So it is smooth when the form is only integrable, and its value and derivative at a point are
bounded by the integral of the norm of the form.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.liftForm`: the pull-back to `X × ℝ`.
* `QuantisationTheory.BVBFV.SeamRegularisation.mollifierKernel`: the kernel.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contDiffOn_mollify_liftForm`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_norm_mollify_liftForm_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Metric Module
open scoped ContDiff Topology Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {q : ℕ}

section Kernel

variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : P × X → V →L[ℝ] W} {s : Set P}
  {k : Set X}

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
/-- **An integral against a smooth kernel** is smooth, and bounded with its derivative by the
integral of the norm. -/
theorem contDiffOn_kernelIntegral (hs : IsOpen s) (hk : IsCompact k)
    (hQ : ContDiffOn ℝ ∞ Q (s ×ˢ univ)) (h0 : ∀ p ∈ s, ∀ x ∉ k, Q (p, x) = 0) :
    (∀ g : X → V, Integrable g μ → ContDiffOn ℝ ∞ (fun p => ∫ x, Q (p, x) (g x) ∂μ) s) ∧
      ∀ p ∈ s, ∃ C, ∀ g : X → V, Integrable g μ →
        ‖∫ x, Q (p, x) (g x) ∂μ‖ ≤ C * ∫ x, ‖g x‖ ∂μ ∧
          ‖fderiv ℝ (fun p => ∫ x, Q (p, x) (g x) ∂μ) p‖ ≤ C * ∫ x, ‖g x‖ ∂μ := by
  set G : P → X → V →L[ℝ] W := fun p x => Q (p, -x)
  set L : V →L[ℝ] (V →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W
  have hk' : IsCompact (Neg.neg '' k) := hk.image continuous_neg
  have hG0 : ∀ p, ∀ x, p ∈ s → x ∉ Neg.neg '' k → G p x = 0 := fun p x hp hx =>
    h0 p hp _ fun h => hx ⟨-x, h, neg_neg x⟩
  have hG : ContDiffOn ℝ ∞ ↿G (s ×ˢ univ) :=
    hQ.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn fun z hz => ⟨hz.1, trivial⟩
  have heq : ∀ (g : X → V) p, ∫ x, Q (p, x) (g x) ∂μ = (g ⋆[L, μ] G p) 0 := fun g p => by
    simp [convolution_def, G, L]
  refine ⟨fun g hg => ?_, fun p hp => ?_⟩
  · refine ((contDiffOn_convolution_right_with_param (n := (⊤ : ℕ∞)) L hs hk' hG0
      hg.locallyIntegrable hG).comp (contDiffOn_id.prodMk contDiffOn_const)
        fun p hp => ⟨hp, mem_univ (0 : X)⟩).congr fun p _ => ?_
    exact heq g p
  · have hsec : ∀ {Y : Type} [NormedAddCommGroup Y] (F : P × X → Y), ContinuousOn F (s ×ˢ univ) →
        (∀ x ∉ Neg.neg '' k, F (p, x) = 0) → ∃ C, ∀ x, ‖F (p, x)‖ ≤ C := by
      intro Y _ F hF hF0
      exact (HasCompactSupport.intro hk' hF0).exists_bound_of_continuous
        (hF.comp_continuous (Continuous.prodMk_right p) fun x => ⟨hp, trivial⟩)
    obtain ⟨C₁, hC₁⟩ := hsec (↿G) hG.continuousOn (fun x hx => hG0 p x hp hx)
    obtain ⟨C₂, hC₂⟩ := hsec (fderiv ℝ ↿G) (hG.continuousOn_fderiv_of_isOpen
      (hs.prod isOpen_univ) (by simp)) fun x hx => by
      refine (hasFDerivAt_zero_of_eventually_const 0 ?_).fderiv
      filter_upwards [(hs.prod hk'.isClosed.isOpen_compl).mem_nhds (x := (p, x)) ⟨hp, hx⟩] with y hy
      exact hG0 y.1 y.2 hy.1 hy.2
    set C := max (‖L‖ * C₁) (‖L.precompR (P × X)‖ * C₂)
    refine ⟨C, fun g hg => ⟨?_, ?_⟩⟩
    · rw [heq, convolution_def, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hg.norm.const_mul C) (Eventually.of_forall fun x => ?_)
      refine (L.le_opNorm₂ _ _).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hC₁ (0 - x)) (norm_nonneg _)).trans (le_max_left _ _))
        (norm_nonneg _)
    · have hd := hasFDerivAt_convolution_right_with_param L hs hk' hG0
        hg.locallyIntegrable (hG.of_le (by simp)) (p, (0 : X)) hp
      have hd' : HasFDerivAt (fun p => ∫ x, Q (p, x) (g x) ∂μ)
          (((g ⋆[L.precompR (P × X), μ] fun x : X => fderiv ℝ ↿G (p, x)) 0).comp
            (ContinuousLinearMap.inl ℝ P X)) p := by
        refine (hd.comp p (hasFDerivAt_prodMk_left p (0 : X))).congr_of_eventuallyEq ?_
        exact Eventually.of_forall fun y => heq g y
      rw [hd'.fderiv, ← integral_const_mul]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inl_le_one ℝ P X)).trans ?_)
      rw [convolution_def]
      refine norm_integral_le_of_norm_le (hg.norm.const_mul C) (Eventually.of_forall fun x => ?_)
      refine ((L.precompR (P × X)).le_opNorm₂ _ _).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hC₂ (0 - x)) (norm_nonneg _)).trans (le_max_right _ _))
        (norm_nonneg _)

end Kernel

/-- The pull-back of a form on `X` to `X × ℝ`. -/
def liftForm (g : X → X [⋀^Fin q]→L[ℝ] ℝ) (z : X × ℝ) : (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (g z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ X ℝ)

variable (q) in
/-- The kernel by which a form on `X` gives the average of its pull-back. -/
def mollifierKernel (φ : X → ℝ) (p : (X × ℝ) × X) :
    (X [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (φ (p.1.2⁻¹ • (p.2 - p.1.1)) * (p.1.2 ^ finrank ℝ X)⁻¹) •
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      ((ContinuousLinearMap.fst ℝ X ℝ).comp (widthTranslation (p.1.2⁻¹ • (p.2 - p.1.1))))

variable {φ : X → ℝ}

/-- At a positive width the average is the integral against the kernel. -/
theorem mollify_liftForm (g : X → X [⋀^Fin q]→L[ℝ] ℝ) {z : X × ℝ} (hz : 0 < z.2) :
    mollify φ μ (liftForm g) z = ∫ x, mollifierKernel q φ (z, x) (g x) ∂μ := by
  rw [← integral_add_left_eq_self (μ := μ) (fun x => mollifierKernel q φ (z, x) (g x)) z.1]
  have hH : ∀ ξ : X, mollifierKernel q φ (z, z.1 + z.2 • ξ) (g (z.1 + z.2 • ξ)) =
      (z.2 ^ finrank ℝ X)⁻¹ •
        (φ ξ • (liftForm g (widthTranslation ξ z)).compContinuousLinearMap
          (widthTranslation ξ)) := fun ξ => by
    have hξ : z.2⁻¹ • (z.1 + z.2 • ξ - z.1) = ξ := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz.ne', one_smul]
    simp only [mollifierKernel, hξ, liftForm, widthTranslation_apply, mul_comm (φ ξ),
      ← smul_smul]
    rfl
  have h := Measure.integral_comp_smul_of_nonneg μ
    (fun x => mollifierKernel q φ (z, z.1 + x) (g (z.1 + x))) z.2 (hR := hz.le)
  rw [integral_congr_ae (Eventually.of_forall hH), integral_smul] at h
  exact smul_right_injective _ (inv_ne_zero (pow_ne_zero _ hz.ne')) h

variable {c : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Near a positive width the kernel is smooth with bounded support. -/
theorem exists_mollifierKernel_bounds (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    {z₀ : X × ℝ} (hz₀ : 0 < z₀.2) :
    ∃ (s : Set (X × ℝ)) (k : Set X), IsOpen s ∧ z₀ ∈ s ∧ (∀ z ∈ s, 0 < z.2) ∧ IsCompact k ∧
      ContDiffOn ℝ ∞ (mollifierKernel q φ) (s ×ˢ univ) ∧
      ∀ z ∈ s, ∀ x ∉ k, mollifierKernel q φ (z, x) = 0 := by
  have hmfd : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin q => X) ℝ) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        ContinuousMultilinearMap ℝ (fun _ : Fin q => X) ℝ →ₗ[ℝ]
          MultilinearMap ℝ (fun _ : Fin q => X) ℝ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : FiniteDimensional ℝ (X [⋀^Fin q]→L[ℝ] ℝ) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := X) (F := ℝ)
      (ι := Fin q)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  set s : Set (X × ℝ) := ball z₀.1 1 ×ˢ Ioo (z₀.2 / 2) (2 * z₀.2)
  have hpos : ∀ z ∈ s, 0 < z.2 := fun z hz => (half_pos hz₀).trans hz.2.1
  refine ⟨s, closedBall z₀.1 (1 + 2 * z₀.2 * |c|), isOpen_ball.prod isOpen_Ioo,
    ⟨mem_ball_self one_pos, by linarith, by linarith⟩, hpos, isCompact_closedBall _ _, ?_,
    fun z hz x hx => ?_⟩
  · have hξ : ContDiffOn ℝ ∞ (fun p : (X × ℝ) × X => p.1.2⁻¹ • (p.2 - p.1.1)) (s ×ˢ univ) :=
      ((contDiff_fst.snd.contDiffOn).inv fun p hp => (hpos p.1 hp.1).ne').smul
        (contDiff_snd.sub contDiff_fst.fst).contDiffOn
    refine ((hφ.comp_contDiffOn hξ).mul (((contDiff_fst.snd).pow _).contDiffOn.inv
      fun p hp => pow_ne_zero _ (hpos p.1 hp.1).ne')).smul ?_
    refine contDiffOn_clm_apply.2 fun η => ?_
    exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((contDiffOn_const (c := η)).prodMk
        (contDiffOn_const.clm_comp ((contDiff_widthTranslation (X := X)).comp_contDiffOn hξ)))
  · have h0 : φ (z.2⁻¹ • (x - z.1)) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ?_
    · simp [mollifierKernel, h0]
    have h1 := mem_ball_zero_iff.1 (hsupp h)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos z hz).le, inv_mul_lt_iff₀ (hpos z hz)] at h1
    have h2 : ‖z.1 - z₀.1‖ < 1 := mem_ball_iff_norm.1 hz.1
    have h3 : z.2 * c ≤ 2 * z₀.2 * |c| :=
      mul_le_mul hz.2.2.le (le_abs_self c) (by nlinarith [norm_nonneg (x - z.1), hpos z hz])
        (by linarith)
    rw [mem_closedBall_iff_norm]
    calc ‖x - z₀.1‖ ≤ ‖x - z.1‖ + ‖z.1 - z₀.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + 2 * z₀.2 * |c| := by linarith

/-- **The average of an integrable form is smooth at positive widths.** -/
theorem contDiffOn_mollify_liftForm (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    {g : X → X [⋀^Fin q]→L[ℝ] ℝ} (hg : Integrable g μ) :
    ContDiffOn ℝ ∞ (mollify φ μ (liftForm g)) {z | 0 < z.2} := fun z hz => by
  obtain ⟨s, k, hs, hzs, hpos, hk, hQ, h0⟩ := exists_mollifierKernel_bounds (q := q) hφ hsupp hz
  refine (((contDiffOn_kernelIntegral (μ := μ) hs hk hQ h0).1 g hg).contDiffAt
    (hs.mem_nhds hzs)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
  filter_upwards [hs.mem_nhds hzs] with y hy
  exact mollify_liftForm g (hpos y hy)

/-- **Its value and derivative at a point are bounded by the integral of the norm.** -/
theorem exists_norm_mollify_liftForm_le (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    {z : X × ℝ} (hz : 0 < z.2) :
    ∃ C, ∀ g : X → X [⋀^Fin q]→L[ℝ] ℝ, Integrable g μ →
      ‖mollify φ μ (liftForm g) z‖ ≤ C * ∫ x, ‖g x‖ ∂μ ∧
        ‖fderiv ℝ (mollify φ μ (liftForm g)) z‖ ≤ C * ∫ x, ‖g x‖ ∂μ := by
  obtain ⟨s, k, hs, hzs, hpos, hk, hQ, h0⟩ := exists_mollifierKernel_bounds (q := q) hφ hsupp hz
  obtain ⟨C, hC⟩ := (contDiffOn_kernelIntegral (μ := μ) hs hk hQ h0).2 z hzs
  refine ⟨C, fun g hg => ?_⟩
  have he : mollify φ μ (liftForm g) =ᶠ[𝓝 z]
      fun y => ∫ x, mollifierKernel q φ (y, x) (g x) ∂μ :=
    eventually_of_mem (hs.mem_nhds hzs) fun y hy => mollify_liftForm g (hpos y hy)
  rw [he.fderiv_eq, he.self_of_nhds]
  exact hC g hg

end QuantisationTheory.BVBFV.SeamRegularisation
