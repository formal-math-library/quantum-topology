/-
The operators of converging families of points of the blow-up.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.PathTerms
import Canon.Lemmas.MonopoleFloer.BlownUp.PointOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# Operators of converging points

Let the points `δ a` of the blow-up for `a` in `[-∞, ∞]` converge in every order at both ends.  They
may lie on the boundary of the blow-up.  Then the terms of order zero in their operators converge,
too.

## Main results

* `MonopoleFloer.blownTerm_mem_convergingTerms`: the terms converge.
* `MonopoleFloer.exists_haveOperators_of_isConvergingFamily`: so the deformed operators of the
  points are converging terms minus the free operator.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot Module UniformSpace FurtherTheory
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.IsMeanTerm

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {P : End ℝ S} {q : S → S} {M : S → End ℝ S} {N N' : S → S → End ℝ S}
  (hM : IsMeanTerm hT P q M N N')

include hM

/-- The means depend smoothly on the vector. -/
theorem isSmoothTerm : IsSmoothTerm hT M :=
  ⟨hM.isSymmetric, fun n hn => (hM.exists_lift n hn).imp fun _ h => ⟨h.1, h.2.1⟩⟩

/-- The derivatives of the means along converging families. -/
theorem mem_convergingTerms {p k : EReal → S} (hp : IsConvergingFamily hT p)
    (hk : IsConvergingFamily hT k) : (fun a => N (p a) (k a)) ∈ convergingTerms hT := by
  refine mem_convergingTerms_of_lifts (K' := fun a => N' (p a) (k a))
    (fun a v w => hM.inner_eq _ _ v w) (fun n hn => ?_) fun n hn => ?_
  · obtain ⟨Λ, hΛ, -, hN⟩ := hM.exists_lift n hn
    have h1 : ContDiff ℝ ∞ fun x => (fderiv ℝ Λ x).flip :=
      (ContinuousLinearMap.flipₗᵢ ℝ (Completion S) (Completion S)
        (Completion S)).toContinuousLinearEquiv.contDiff.comp (hΛ.fderiv_right (by simp))
    exact ⟨_, (isConverging_comp (hp n) h1).bilinear (hk n) (ContinuousLinearMap.id ℝ _),
      fun a v => hN _ _ v⟩
  · obtain ⟨Λ, hΛ, hN⟩ := hM.exists_adjoint_lift n hn
    exact ⟨_, (isConverging_comp (hp n) hΛ).bilinear (hk n) (ContinuousLinearMap.id ℝ _),
      fun a v => hN _ _ v⟩

end FurtherProofs.MonopoleKnot.IsMeanTerm

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {δ : EReal → BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)
  {M : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair)}
  {N N' : FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair →
    End ℝ (FrameFields e.isFrame SpinorPair)}
  (hM : IsMeanTerm hT (spinorPart e) (sectionMap hq.isSmoothMap) M N N')
  (hδ : ∀ a, IsConfiguration e.toFun (δ a))
  (hp : IsConvergingFamily hT fun a => pairSection e.isFrame (hδ a).1)
  (hρ : IsConverging fun a => (δ a).radius)

include hu hu0 hp hρ

include hM in
/-- The spinor parts of the gradients at converging points. -/
theorem isConvergingFamily_spinorOperator : IsConvergingFamily hT fun a =>
    spinorOperator hn M (hδ a).1 (spinorField e (hδ a).1.2) := by
  have hf : IsConvergingFamily hT fun a => spinorField e (hδ a).1.2 :=
    isConvergingFamily_spinorField hu hu0 hδ hp
  have hx := isConvergingFamily_blowDown hu hu0 hδ hp hρ
  have hP : (fun _ => spinorPart e) ∈ convergingTerms hT := const_mem_convergingTerms
    (fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const)
  have hTf := hf.map fun n => ⟨n + 1, hT.isScaleBounded_self n⟩
  have hK := add_mem (comp_mem_convergingTerms
    (isSmoothTerm_pairTerm hu hu0 hn (isTame_zero_of_frame hu hu0) hT) hx)
      (comp_mem_convergingTerms hM.isSmoothTerm hx)
  convert IsConvergingFamily.apply hP ((IsConvergingFamily.apply hK hf).add
    (hTf.smul (.const (-1)))) using 2 with a
  have h2 : sliceOperator hn isSmoothMap_zero (isSmoothField_blowDown (hδ a).1) =
      pairTerm hn isSmoothMap_zero (pairSection e.isFrame (isSmoothField_blowDown (hδ a).1)) -
        freeOperator hn := by
    rw [← neg_inj, neg_sub, freeOperator_sub_pairTerm]
  rw [spinorOperator, h2, Module.End.mul_apply]
  congr 1
  simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.sub_apply]
  module

include hM in
/-- **The terms of order zero in the operators of converging points.** -/
theorem blownTerm_mem_convergingTerms :
    (fun a => blownTerm hn hq.isSmoothMap (hδ a) M N) ∈ convergingTerms hT := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hf : IsConvergingFamily hT fun a => spinorField e (hδ a).1.2 :=
    isConvergingFamily_spinorField hu hu0 hδ hp
  have hx := isConvergingFamily_blowDown hu hu0 hδ hp hρ
  have hg := isConvergingFamily_spinorOperator hu hu0 hq hM hδ hp hρ
  have hP : (fun _ => spinorPart e) ∈ convergingTerms hT :=
    const_mem_convergingTerms (fieldMul_mem_adjointableTerms h contMDiff_const)
  have hE : (fun _ => fieldMul e (contMDiff_const (c := pairValue))) ∈ convergingTerms hT :=
    const_mem_convergingTerms (fieldMul_mem_adjointableTerms h contMDiff_const)
  have hPT := const_mem_convergingTerms
    (sectionSpinor_mul_sub_mem_adjointableTerms (e := e) hu hu0 hn hT)
  have hTf := hf.map fun n => ⟨n + 1, hT.isScaleBounded_self n⟩
  have hS := stretch_mem_convergingTerms hu hu0 hf hρ
  have hD := add_mem (add_mem (comp_mem_convergingTerms
    (isSmoothTerm_pairTerm hu hu0 hn (isTame_zero_of_frame hu hu0) hT) hp)
      (mul_mem (hM.mem_convergingTerms hx hf) (mul_mem hE hS)))
        (mul_mem (comp_mem_convergingTerms hM.isSmoothTerm hx) hP)
  have hΛ := hf.inner hg
  have hQ := smulRight_mem_convergingTerms hf hf
  have hr := hρ.sub (.const 1)
  have h1 := sub_mem (convergingTerms hT).one_mem hP
  exact add_mem (add_mem (add_mem (add_mem (mul_mem h1 (add_mem (mul_mem
    (comp_mem_convergingTerms (isSmoothTerm_pairTerm hu hu0 hn hq hT) hx) hS)
      (orbitTerm_mem_convergingTerms hu hu0 hδ hp))) (smul_mem_convergingTerms hr (mul_mem h1
        (add_mem hPT (smulRight_mem_convergingTerms hf hTf))))) (mul_mem hP hD))
          (smul_mem_convergingTerms hΛ (sub_mem hQ hP))) (smul_mem_convergingTerms hr
            (sub_mem (sub_mem (add_mem (smulRight_mem_convergingTerms hg hf) (mul_mem hQ hD))
              (smulRight_mem_convergingTerms hTf hf)) (smul_mem_convergingTerms (hΛ.add hΛ) hQ)))

include hq in
/-- **The operators of converging points of the blow-up.** -/
theorem exists_haveOperators_of_isConvergingFamily (s : ℝ) :
    ∃ K ∈ convergingTerms hT, HaveOperators q δ hn s K := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  have hB := blownTerm_mem_convergingTerms hu hu0 hq hM hδ hp hρ
  have h0 : HaveOperators q δ hn 0 fun a => blownTerm hn hq.isSmoothMap (hδ a) M N := fun a v => by
    have h1 (w : Extended Y) : deformedHessian e.isFrame u q 0 (δ a) w =
        extendedHessian e.isFrame u q (δ a) w := by simp [deformedHessian]
    rw [h1, extendedSection_extendedHessian_eq hn (hδ a) hu hu0 h hq hM
      (extendedSection.apply_symm_apply _), blownOperator_eq _ _ _ _ hT.isSymmetric]
    rfl
  obtain ⟨N, hN, h1⟩ := exists_haveOperators_one hu hu0 hB h0
  exact ⟨_, add_mem hB ((convergingTerms hT).smul_mem (sub_mem hN hB) s),
    fun a v => h0.deform h1 s a v⟩

end MonopoleFloer
