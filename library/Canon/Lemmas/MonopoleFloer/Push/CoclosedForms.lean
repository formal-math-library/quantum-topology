/-
One-forms on a closed three-manifold are co-closed up to small differentials.
-/
import Canon.Lemmas.MonopoleFloer.PairValue
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.MonopoleFloer.Reducible.GenericIrreducible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Inverse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# Co-closed one-forms

A small one-form on a closed three-manifold is co-closed after a small gauge transformation.  The
function is bounded by its differential, and this by its divergence, since the extended Hessian at
the pair zero gains one derivative on the sections orthogonal to its kernel.

## Main result

* `MonopoleFloer.exists_coclosed_le`: the function.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open SeibergWitten (spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

section Kernel

variable (hq : IsTame he u q)
include hq

/-- At the pair zero the derivative of the gradient vanishes on the differentials. -/
private theorem fieldDerivative_orbitDirection_zero {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    fieldDerivative (gradient he u q) ![orbitDirection he u 0 f] 0 = 0 := by
  have h1 : (gradient he u q 0).2 = 0 := gradient_reducible_snd hu hu0 hq (a := 0) contMDiff_const
  rw [fieldDerivative_gradient_orbitDirection hf hu hu0 hq ⟨contMDiff_const, contMDiff_const⟩, h1]
  simp [spinorSMul, Prod.ext_iff, funext_iff]

/-- The kernel of the extended Hessian at the pair zero consists of co-closed forms and of functions
without differential. -/
private theorem eq_zero_of_pairHessian_zero {w : Extended Y} (hw : IsSmoothExtended w)
    (h : pairHessian he u q 0 w = 0) :
    orbitAdjoint he u 0 w.2 = 0 ∧ orbitDirection he u 0 w.1 = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have ho := isSmoothField_orbitDirection (he := he) hw.1 hn h0
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient (he := he) hu hu0 hq
  have hg := isSmoothMap_gradient hn hq.smooth
  refine ⟨congrArg Prod.fst h, eq_zero_of_fieldInner_self he ho ?_⟩
  have h1 := fieldInner_add_left he (isSmoothField_fieldDerivative hg h0 hw.2) ho ho
  rw [show fieldDerivative (gradient he u q) ![w.2] 0 + orbitDirection he u 0 w.1 = 0 from
    congrArg Prod.snd h, hL.fieldInner_fieldDerivative he hg h0 hw.2 ho,
    fieldDerivative_orbitDirection_zero hu hu0 hq hw.1] at h1
  simpa [fieldInner] using h1.symm

end Kernel

omit hu hu0 in
/-- Every one-form is co-closed up to the differential of a function with mean zero. -/
private theorem exists_coclosed [Nonempty Y] {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∫ y, f y ∂frameVolume e = 0 ∧
        orbitAdjoint he u 0 (b - (orbitDirection he u 0 f).1, 0) = 0 := by
  obtain ⟨g, c, hg, -, hgc, hdiv⟩ := SeibergWitten.exists_coclosed_add_gradient he hb
  have := isOpenPosMeasure_frameVolume he
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have hμ : (frameVolume e).real univ ≠ 0 :=
    (measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _ univ_nonempty)
  set m := 1 / 2 * (∫ y, g y ∂frameVolume e) / (frameVolume e).real univ
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => m + -(1 / 2) * g y :=
    contMDiff_const.add (contMDiff_const.mul hg)
  refine ⟨_, hf, ?_, funext fun y => ?_⟩
  · rw [integral_add (integrable_const _) ((integrable_frameVolume he hg.continuous).const_mul _),
      integral_const, integral_const_mul, smul_eq_mul, mul_div_cancel₀ _ hμ]
    ring
  · have h1 : b - (orbitDirection he u 0 fun y => m + -(1 / 2) * g y).1 = c :=
      funext fun y => funext fun i => by
        have h2 : frameDeriv e i (fun y => m + -(1 / 2) * g y) y = -(1 / 2) * frameDeriv e i g y :=
          (frameDeriv_fun_add e i mdifferentiableAt_const
            ((contMDiff_const.mul hg).mdifferentiableAt (by simp))).trans (by
              rw [FrameHodge.frameDeriv_constant, zero_add]
              exact frameDeriv_clm_apply e i (-(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
                (hg.mdifferentiableAt (by simp)))
        simp only [orbitDirection, Pi.sub_apply, h2, hgc]
        ring
    rw [orbitAdjoint_zero, h1, hdiv, mul_zero]
    rfl

/-- **One-forms are co-closed up to small differentials.** -/
theorem exists_coclosed_le [ConnectedSpace Y] (k : ℕ) : ∃ C : ℝ, ∀ b : Y → Fin 3 → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      orbitAdjoint he u 0 (b - (orbitDirection he u 0 f).1, 0) = 0 ∧
      jetNorm e (k + 2) f ≤ C * fieldNorm e (k + 1) (b, 0) := by
  have hn := contMDiff_direction he u hu hu0
  have hq : IsTame he u 0 := isTame_zero_of_frame hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨C₁, h1⟩ := exists_jetNorm_le_sliceOperator (he := he) hu hu0 hq h0 (k + 1)
  obtain ⟨C₂, h2⟩ := exists_jetNorm_le_sliceOperator (he := he) hu hu0 hq h0 k
  obtain ⟨C₃, hC₃, h3⟩ := exists_jetNorm_pairHessian_le (he := he) hu hu0 hq h0 k
  obtain ⟨C₄, h4⟩ := exists_jetNorm_extendedSection_le he (k + 1)
  set A := sliceOperator (he := he) hn hq.smooth h0
  -- the function of a triple, and the triple without the rest
  let P : SpinorPair →L[ℝ] ℝ := .fst ℝ ℝ _ ∘L
    (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  let R : SpinorPair →L[ℝ] SpinorPair := .id ℝ _ - pairValue
  have hP (f : Y → ℝ) : f = fun y => P (extendedSection (f, 0) y) := funext fun y => by
    simp [P, extendedSection_eq]
  have hR (w : Extended Y) : extendedSection (w.1, 0) = fun y => R (extendedSection w y) :=
    funext fun y => by simp [R, pairValue, extendedSection_eq, ← map_sub]
  refine ⟨‖P‖ * (|C₁| * (|C₂| * (‖R‖ * (C₃ * |C₄|)))), fun b hb => ?_⟩
  obtain ⟨f, hf, hf0, hfb⟩ := exists_coclosed (he := he) (u := u) hb
  refine ⟨f, hf, hfb, ?_⟩
  set o := orbitDirection he u 0 f with ho
  have hos : IsSmoothField o := isSmoothField_orbitDirection hf hn h0
  have hw₀ : IsSmoothExtended ((0, b, 0) : Extended Y) := ⟨contMDiff_const, hb, contMDiff_const⟩
  have hw₁ : IsSmoothExtended ((f, 0) : Extended Y) := ⟨hf, h0⟩
  have hw₂ : IsSmoothExtended ((0, o) : Extended Y) := ⟨contMDiff_const, hos⟩
  have h5 : pairHessian he u 0 0 (f, 0) = (0, o) := by
    have h6 := fieldDerivative_orbitDirection_zero (he := he) hu hu0 hq (f := 0) contMDiff_const
    rw [orbitDirection_zero] at h6
    refine Prod.ext (funext fun y => ?_) ?_
    · simp [pairHessian, orbitAdjoint_zero, FrameHodge.frameDeriv_constant]
    · rw [pairHessian, h6, zero_add]
  have h6 : pairHessian he u 0 0 (0, o) = ((pairHessian he u 0 0 (0, b, 0)).1, 0) := by
    refine Prod.ext ?_ (by rw [pairHessian, fieldDerivative_orbitDirection_zero hu hu0 hq hf,
      orbitDirection_zero, add_zero])
    have h7 := congrArg Prod.fst (pairHessian_add (he := he) hn isSmoothMap_zero h0
      (w := (0, b - o.1, 0)) (w' := (0, o)) ⟨contMDiff_const, hb.sub hos.1, contMDiff_const⟩ hw₂)
    have h8 : ((0, b - o.1, 0) : Extended Y) + (0, o) = (0, b, 0) := by
      refine Prod.ext (add_zero 0) (Prod.ext (sub_add_cancel b o.1) (funext fun y => ?_))
      simp [ho, orbitDirection, spinorSMul]
    rw [h8, Prod.fst_add, show (pairHessian he u (fun _ => 0) 0 (0, b - o.1, 0)).1 = 0 from hfb,
      zero_add] at h7
    exact h7.symm
  -- both triples are orthogonal to the kernel
  have hker {z : FrameFields he SpinorPair} (hz : A z = 0) :=
    eq_zero_of_pairHessian_zero hu hu0 hq (isSmoothExtended_symm z.contMDiff)
      ((map_eq_zero_iff _ extendedSection.injective).1 (congrArg DFunLike.coe hz))
  have hinner (z : FrameFields he SpinorPair) {w : Extended Y} (hw : IsSmoothExtended w) :
      ⟪z, .mk he _ (contMDiff_extendedSection hw)⟫ =
        ∫ y, (extendedSection.symm ⇑z).1 y * w.1 y + (⟪(extendedSection.symm ⇑z).2.2 y, w.2.2 y⟫ +
          1 / 4 * ∑ k, (extendedSection.symm ⇑z).2.1 y k * w.2.1 y k) ∂frameVolume e := by
    rw [FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h7 := inner_extendedSection (extendedSection.symm ⇑z) w y
    rwa [LinearEquiv.apply_symm_apply] at h7
  have hA {w : Extended Y} (hw : IsSmoothExtended w) :
      ⇑(A (.mk he _ (contMDiff_extendedSection hw))) = extendedSection (pairHessian he u 0 0 w) :=
    congrArg (fun w => extendedSection (pairHessian he u 0 0 w))
      (extendedSection.symm_apply_apply w)
  have h7 := h1 (.mk he _ (contMDiff_extendedSection hw₁)) fun z hz => by
    have h8 (y : Y) : (extendedSection.symm ⇑z).1 y =
        (extendedSection.symm ⇑z).1 (Classical.arbitrary Y) := by
      refine eq_of_frameDeriv_eq_zero he ((isSmoothExtended_symm z.contMDiff).1.mdifferentiable
        (by simp)) (fun k y => ?_) y _
      have h1 := congrFun (congrFun (congrArg Prod.fst (hker hz).2) y) k
      simpa [orbitDirection] using h1
    rw [hinner z hw₁]
    simp [h8, integral_const_mul, hf0]
  have h8 := h2 (.mk he _ (contMDiff_extendedSection hw₂)) fun z hz => by
    have h9 := fieldInner_orbitDirection (he := he) hn h0 (isSmoothExtended_symm z.contMDiff).2 hf
    rw [(hker hz).1, fieldInner_comm] at h9
    rw [hinner z hw₂]
    simpa [fieldInner] using h9
  rw [hA hw₁, h5, FrameFields.coe_mk] at h7
  rw [hA hw₂, h6, FrameFields.coe_mk, hR] at h8
  have h9 := jetNorm_clm_le he P (k + 2) (contMDiff_extendedSection hw₁)
  rw [← hP] at h9
  refine (h9.trans (mul_le_mul_of_nonneg_left (h7.trans (mul_le_mul (le_abs_self C₁) (h8.trans
    (mul_le_mul (le_abs_self C₂) ((jetNorm_clm_le he R k (contMDiff_extendedSection
      (isSmoothExtended_pairHessian hn hq.smooth h0 hw₀))).trans (mul_le_mul_of_nonneg_left
        ((h3 _ hw₀).trans (mul_le_mul_of_nonneg_left ((h4 (b, 0) hw₀.2).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₄) (Real.sqrt_nonneg _))) hC₃))
            (norm_nonneg R))) (jetNorm_nonneg _ _) (abs_nonneg _))) (jetNorm_nonneg _ _)
              (abs_nonneg _))) (norm_nonneg P))).trans_eq ?_
  rw [fieldNorm]
  ring

end MonopoleFloer
