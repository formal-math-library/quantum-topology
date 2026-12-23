/-
The identity expansions and flips of the chosen cells.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeMaps
import Canon.Lemmas.Supplements.ConformalNets.GapCommutator
import Canon.Lemmas.Supplements.ConformalNets.Passes

/-!
# The identity expansions and the flip

The chosen identity expansions and flips, given on products of vectors and by transfers to the fused
vacuum sector, are the maps built from the twists and the `1 ⊠ 1` isomorphism.

## Main results

* `Supplements.ConformalNets.isIdentityExpansion_of_values`: the expansions of any twists.
* `Supplements.ConformalNets.isIdentityExpansion_expansionIso`: the chosen ones.
* `Supplements.ConformalNets.isIdentityFlip_flipIso`: the flips.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets
open FurtherTheory.ConformalNets
open SectorObj (upperFunctor lowerFunctor)

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable (K : Choices) (Ω : VacuumFusion K.op) {A B C : FiniteNet} (D : Defect A B) (E : Defect B C)

section Expansion

variable {u : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (K.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (K.op.leftUnit D).sector.space}
  {v : ∀ ⦃A B : FiniteNet⦄ (D : Defect A B),
    (K.op.vacuum D).sector.space ≃ₗᵢ[ℂ] (K.op.rightUnit D).sector.space}
  {Φ c d : ℝ → ℝ} {hc : IsGapCollapse c} {hd : IsGapCollapse d} {S T : DefectObj ⥤ SectorObj} {D E}

variable (E) in
/-- A left twist of the vacuum sector of the first defect fuses with the identity. -/
theorem exists_isFusedMap_of_isLeftTwist (hu : IsLeftTwist K.op hc (u D)) :
    ∃ P, IsFusedMap (K.op.rightFusion (K.op.vacuum D) E) (K.op.rightFusion (K.op.leftUnit D) E)
      (u D) (ContinuousLinearMap.id ℂ _) P := by
  have ha : CommutesFirst (K.op.vacuum D).sector (K.op.leftUnit D).sector (u D) :=
    fun n => ContinuousLinearMap.ext (hu.comp_right n)
  obtain ⟨P, hP⟩ := exists_isPairMap (K.op.rightFusion (K.op.vacuum D) E)
    (K.op.rightFusion (K.op.leftUnit D) E) ha (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  exact ⟨P, isFusedMap_of_isPairMap ha (fun _ => rfl) hP⟩

/-- An isomorphism whose inverse is the associator of defects. -/
theorem isDefectAssociatorMap_inv {N : FiniteNet} {G : Defect C N}
    {a : (⟨A, N, K.op.comp D (K.op.comp E G)⟩ : DefectObj) ≅ ⟨A, N, K.op.comp (K.op.comp D E) G⟩}
    (h : a.hom = (K.op.compAssociator D E G).inv) : IsDefectAssociatorMap K.op D E G a.inv :=
  (Iso.ext h : a = (K.op.compAssociator D E G).symm) ▸ isDefectAssociatorMap_compAssociator D E G

/-- **Expansions given on products of vectors are the identity expansions** of the twists. -/
theorem isIdentityExpansion_of_values
    (h : IsLeftUnitFunctor K.op Φ u S ∧ IsRightUnitFunctor K.op (fun s => -Φ (-s)) v T)
    (hu : IsLeftTwist K.op hc (u D)) (hv : IsRightTwist K.op hd (v E))
    {f : (⟨A, C, _, _, K.op.whiskerRight (K.op.leftUnit D) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, K.op.leftUnit (K.op.comp D E)⟩}
    {g : (⟨A, C, _, _, K.op.whiskerLeft D (K.op.rightUnit E)⟩ : SectorObj) ≅
      ⟨A, C, _, _, K.op.rightUnit (K.op.comp D E)⟩}
    (hf : upperFunctor.map f.hom = (K.op.compAssociator (Defect.identity A) D E).hom ∧
      lowerFunctor.map f.hom = 𝟙 (⟨A, C, K.op.comp D E⟩ : DefectObj) ∧
        IsLeftIdentityExpansion (K.presentation D E) (u D) (u (K.op.comp D E)) f.hom.toCLM)
    (hg : upperFunctor.map g.hom = (K.op.compAssociator D E (Defect.identity C)).inv ∧
      lowerFunctor.map g.hom = 𝟙 (⟨A, C, K.op.comp D E⟩ : DefectObj) ∧
        IsRightIdentityExpansion (K.presentation D E) (v E) (v (K.op.comp D E)) g.hom.toCLM) :
    IsIdentityExpansion K.op Ω Φ u v S T D E f g := by
  obtain ⟨hfu, hfl, hf⟩ := hf
  obtain ⟨hgu, hgl, hg⟩ := hg
  obtain ⟨P, hP⟩ := exists_isFusedMap_of_isLeftTwist K E hu
  have hb : CommutesSecond (K.op.vacuum E).sector (K.op.rightUnit E).sector (v E) :=
    fun n => ContinuousLinearMap.ext (hv.comp_left n)
  obtain ⟨Q, hQ⟩ := exists_isPairMap (K.op.leftFusion D (K.op.vacuum E))
    (K.op.leftFusion D (K.op.rightUnit E)) (commutesFirst_id _) hb
  refine ⟨h, ⟨⟨hfu ▸ isDefectAssociatorMap_compAssociator _ D E,
      isDefectAssociatorMap_inv K (a := upperFunctor.mapIso g) hgu⟩, hfl, hgl⟩, P, Q, hP,
    isFusedMap_of_isPairMap (commutesFirst_id _) hb hQ,
    (K.op.rightFusion (K.op.vacuum D) E).ext_tmul fun ξ η => ?_,
    (K.op.leftFusion D (K.op.vacuum E)).ext_tmul fun ξ η => ?_⟩
  · let ξ' := (K.op.middle B).boundedVectorsComp (X := (K.op.vacuum D).sector.firstBimodule)
      (X' := (K.op.leftUnit D).sector.firstBimodule) _ hP.first_linear ξ
    exact (congrArg f.hom.toCLM (hP.isPairMap.apply ξ ξ' η rfl)).trans
      ((hf ξ ξ' η fun _ => rfl).trans (congrArg (u (K.op.comp D E)) (hom_tmul K Ω D E ξ η).symm))
  · exact (congrArg g.hom.toCLM (hQ.apply ξ ξ η rfl)).trans
      ((hg ξ η).trans (congrArg (v (K.op.comp D E)) (hom_tmul K Ω D E ξ η).symm))

end Expansion

/-- **The chosen identity expansions are the identity expansions** of the twists. -/
theorem isIdentityExpansion_expansionIso :
    IsIdentityExpansion K.op Ω K.gap.left (fun _ _ D => K.leftVacuumTwist D)
      (fun _ _ D => K.rightVacuumTwist D) (K.op.leftTwisting K.isLeftTwist).functor
      (K.op.rightTwisting K.isRightTwist).functor D E (K.leftExpansionIso D E)
      (K.rightExpansionIso D E) :=
  isIdentityExpansion_of_values K Ω (isUnitFunctor_twisting K) (K.isLeftTwist_leftVacuumTwist D)
    (K.isRightTwist_rightVacuumTwist E) (K.leftExpansionIso_spec D E) (K.rightExpansionIso_spec D E)

/-- **The chosen flip is the flip** of the twists for the commutator of the gap shift. -/
theorem isIdentityFlip_flipIso :
    IsIdentityFlip K.op K.gap.left (fun _ _ D => K.leftVacuumTwist D)
      (fun _ _ D => K.rightVacuumTwist D) (K.op.leftTwisting K.isLeftTwist).functor
      (K.op.rightTwisting K.isRightTwist).functor D E [gapPair K.gap] (K.flipIso D E) := by
  obtain ⟨-, hl, F, T₁, T₂, ⟨γ, U, ⟨hγ, hγl, hγr⟩, hU, rfl⟩, hT₁, hT₂, hf⟩ := K.flipIso_spec D E
  obtain ⟨Ω, -⟩ := exists_vacuumFusion K
  obtain ⟨W, hΩ, hW⟩ := exists_hom_unitary K Ω D E
  have hb : CommutesFirst (K.op.vacuum D).sector (K.op.rightUnit D).sector
    (K.rightVacuumTwist D) := fun n => ContinuousLinearMap.ext
      ((K.isRightTwist_rightVacuumTwist D).comp_right (fun _ => K.gap.right_translation) n)
  have ha : CommutesSecond (K.op.vacuum E).sector (K.op.leftUnit E).sector
    (K.leftVacuumTwist E) := fun n => ContinuousLinearMap.ext
      ((K.isLeftTwist_leftVacuumTwist E).comp_left (fun _ => K.gap.left_translation) n)
  obtain ⟨P, hP⟩ := exists_isPairMap (K.op.rightFusion (K.op.vacuum D) E)
    (K.op.rightFusion (K.op.rightUnit D) E) hb (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Q, hQ⟩ := exists_isPairMap (K.op.leftFusion D (K.op.vacuum E))
    (K.op.leftFusion D (K.op.leftUnit E)) (commutesFirst_id _) ha
  have hTP : ∀ z, T₁ (P z) = W z := DFunLike.congr_fun
    ((K.op.rightFusion (K.op.vacuum D) E).ext_tmul
      (P := T₁.toLinearIsometry.toContinuousLinearMap ∘L P)
      (Q := W.toLinearIsometry.toContinuousLinearMap) fun ξ η => by
        let ξ' := (K.op.middle B).boundedVectorsComp (X := (K.op.vacuum D).sector.firstBimodule)
          (X' := (K.op.rightUnit D).sector.firstBimodule) _ hb ξ
        exact (congrArg T₁ (hP.apply ξ ξ' η rfl)).trans
          ((hT₁ ξ ξ' η fun _ => rfl).trans (hW ξ η).symm))
  have hTQ : ∀ z, T₂ (Q z) = W z := DFunLike.congr_fun
    ((K.op.leftFusion D (K.op.vacuum E)).ext_tmul
      (P := T₂.toLinearIsometry.toContinuousLinearMap ∘L Q)
      (Q := W.toLinearIsometry.toContinuousLinearMap) fun ξ η =>
        (congrArg T₂ (hQ.apply ξ ξ η rfl)).trans ((hT₂ ξ ξ η fun _ => rfl).trans (hW ξ η).symm))
  let X := (K.op.whiskerRight (K.op.vacuum D) E).sector
  let V := (K.op.vacuum (K.op.comp D E)).sector
  have hWu : ∀ z v, W (X.upper _ isUpper_standard z v) = V.upper _ isUpper_standard z (W v) :=
    fun z v => (hΩ _).symm.trans ((DFunLike.congr_fun
      (SectorHom.comm_upper (Ω.hom D E) _ isUpper_standard z) v).trans (congrArg₂
        (fun (q : DefectHom _ _) w => V.upper _ isUpper_standard (q.iso.hom standard z) w)
          (Ω.hom_boundary D E).1 (hΩ v)))
  have hW' : ∀ z, W.symm.conjStarAlgEquiv (V.upper _ isUpper_standard z) =
      X.upper _ isUpper_standard z := fun z =>
    conjStarAlgEquiv_eq_of_comp_eq (ContinuousLinearMap.ext fun v => W.symm_apply_eq.2
      ((congrArg (V.upper _ isUpper_standard z) (W.apply_symm_apply v)).symm.trans (hWu z _).symm))
  have hδ := K.gap.margin_pos
  refine ⟨isUnitFunctor_twisting K, hl,
    ⟨by linarith [K.gap.gap_lo], by linarith [K.gap.gap_hi], prod_gapPair K.gap⟩, P, Q,
    W.symm.conjStarAlgEquiv.toStarAlgHom.comp γ, [U], isFusedMap_of_isPairMap hb (fun _ => rfl) hP,
    isFusedMap_of_isPairMap (commutesFirst_id _) ha hQ,
    ⟨isNormalMap_conj hγ W.symm, fun J j g hg y => ?_, fun J j g hg y => ?_⟩,
    List.Forall₂.cons hU List.Forall₂.nil, ContinuousLinearMap.ext fun z => T₂.injective ?_⟩
  · exact (congrArg W.symm.conjStarAlgEquiv (hγl J j g hg y)).trans (hW' _)
  · exact (congrArg W.symm.conjStarAlgEquiv (hγr J j g hg y)).trans (hW' _)
  · rw [List.prod_singleton]
    exact (hf _).trans ((congrArg (γ U) (hTP z)).trans
      ((W.apply_symm_apply _).symm.trans (hTQ _).symm))

end Supplements.ConformalNets

end
