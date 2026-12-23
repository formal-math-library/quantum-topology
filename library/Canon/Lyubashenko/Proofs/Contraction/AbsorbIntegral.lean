import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.TwistedEvaluationTensor
import Canon.Lyubashenko.Proofs.Contraction.Absorb
import Canon.Lyubashenko.Proofs.Contraction.CoendConversion
import Canon.Lyubashenko.Proofs.Contraction.ReversalLines
import Canon.TensorCat.ThreeModular

/-!
# An integral absorbs parallel strands and reversals

For a two-sided integral of the coend that is fixed by the antipode, the two properties that the
band slide asks of the element put in: it absorbs a parallel strand, and it is fixed by the
reversals of the legs.

## Main results

* `Lyubashenko.Contraction.isAbsorbing_of_absorber`
* `Lyubashenko.Contraction.isAbsorbing_integral`
* `Lyubashenko.Contraction.isReversalFixed_integral`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

section Absorber

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- An element absorbs a parallel strand when a morphism on the merged strands carries the legs
to the legs of the products and the element to the element after an evaluation. -/
theorem isAbsorbing_of_absorber {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}
    (hj : IsRightDualCoend F j) {Λ : 𝟙_ C ⟶ F}
    (habs : ∀ A : C, ∃ Ψ : A ⊗ (F ⊗ (Aᘁ : C)) ⟶ F,
      (∀ U : C, A ◁ (((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ▷ (Aᘁ : C)) ≫ Ψ =
        𝟙 _ ⊗≫ (A ⊗ U) ◁ (rightDualTensorIso A U).inv ≫
          (twist (A ⊗ U)).hom ▷ ((A ⊗ U : C)ᘁ : C) ≫ (β_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C)).hom ≫
            j (A ⊗ U)) ∧
      A ◁ ((λ_ (Aᘁ : C)).inv ≫ Λ ▷ (Aᘁ : C)) ≫ Ψ = leftEvaluation A ≫ Λ) :
    IsAbsorbing j Λ := by
  intro A l r K K₂ H hH hK₂
  obtain ⟨Ψ, hΨ, hΨΛ⟩ := habs A
  let f : Box C [(A, true), (F, true), (A, false)] [(F, true)] :=
    A ◁ (F ◁ (ρ_ (Aᘁ : C)).hom) ≫ Ψ ≫ (ρ_ F).inv
  have s₁ : ∀ U : C, Same
      [⟨[(A, true)], .coupon (legBox j true U), [(A, false)]⟩,
        ⟨[], .coupon f, []⟩]
      [⟨[], .coupon (mergeUp A U), [(U, false), (A, false)]⟩,
        ⟨[(A ⊗ U, true)], .coupon (mergeDown A U), []⟩,
        legS j [] [] true (A ⊗ U)] := by
    intro U
    refine ⟨[(A, true), (U, true), (U, false), (A, false)], [(F, true)], ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [(A, true), (U, true), (U, false), (A, false)]) ≫
        Slice.eval id boxMap ⟨[(A, true)], .coupon (legBox j true U),
          [(A, false)]⟩ ≫
        𝟙 (endsObject id [(A, true), (F, true), (A, false)]) ≫
        Slice.eval id boxMap ⟨[], .coupon f, []⟩ ≫ 𝟙 (endsObject id [(F, true)]) =
      𝟙 (endsObject id [(A, true), (U, true), (U, false), (A, false)]) ≫
        Slice.eval id boxMap ⟨[], .coupon (mergeUp A U), [(U, false), (A, false)]⟩ ≫
        𝟙 (endsObject id [(A ⊗ U, true), (U, false), (A, false)]) ≫
        Slice.eval id boxMap ⟨[(A ⊗ U, true)], .coupon (mergeDown A U), []⟩ ≫
        𝟙 (endsObject id [(A ⊗ U, true), (A ⊗ U, false)]) ≫
        Slice.eval id boxMap (legS j [] [] true (A ⊗ U)) ≫
        𝟙 (endsObject id [(F, true)])
    simp only [legS, legBox, pairIso, mergeUp, mergeDown, f, boxMap, Slice.eval,
      padEnds, Generator.eval, Generator.src, Generator.tgt, Slice.tgt,
      List.nil_append, List.cons_append, Canon.tensorList_cons, Canon.tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    simp only [whiskerLeftIso_hom, whiskerRightIso_hom]
    trans 𝟙 _ ⊗≫ A ◁ (((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫
      j U) ▷ (Aᘁ : C)) ≫ Ψ ≫ (ρ_ F).inv
    · monoidal
    · rw [reassoc_of% hΨ U]
      monoidal
  have s₂ : Same
      [⟨[(A, true)], .coupon (show Box C [] [(F, true)] from Λ ≫ (ρ_ F).inv), [(A, false)]⟩,
        ⟨[], .coupon f, []⟩]
      [⟨[], .cap (A, true), []⟩, pointS [] [] Λ] := by
    refine ⟨[(A, true), (A, false)], [(F, true)], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    change 𝟙 (endsObject id [(A, true), (A, false)]) ≫
        Slice.eval id boxMap ⟨[(A, true)],
          .coupon (show Box C [] [(F, true)] from Λ ≫ (ρ_ F).inv), [(A, false)]⟩ ≫
        𝟙 (endsObject id [(A, true), (F, true), (A, false)]) ≫
        Slice.eval id boxMap ⟨[], .coupon f, []⟩ ≫ 𝟙 (endsObject id [(F, true)]) =
      𝟙 (endsObject id [(A, true), (A, false)]) ≫
        Slice.eval id boxMap ⟨[], .cap (A, true), []⟩ ≫ 𝟙 (endsObject id []) ≫
        Slice.eval id boxMap (pointS [] [] Λ) ≫ 𝟙 (endsObject id [(F, true)])
    simp only [pointS, f, boxMap, Slice.eval, padEnds, Generator.eval, capMap,
      Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
      Canon.tensorList_cons, Canon.tensorList_nil, tensorListAppendIso_cons,
      tensorListAppendIso_nil,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    dsimp [endObject, TangleEnd.flip]
    trans 𝟙 _ ⊗≫ A ◁ ((λ_ (Aᘁ : C)).inv ≫ Λ ▷ (Aᘁ : C)) ≫ Ψ ≫ (ρ_ F).inv
    · monoidal
    · rw [reassoc_of% hΨΛ]
      monoidal
  have hlift : IsLift j (l ++ [(A, true)]) ((A, false) :: r) true K₂
      (pullW [⟨l, .coupon f, r⟩] H) := by
    intro U
    rw [pullW_run]
    refine eq_of_line_eq (show l ++ [(A, true)] ++ (pairLine true U U ++ (A, false) :: r) =
      l ++ (A, true) :: (U, true) :: (U, false) :: (A, false) :: r by simp) ?_
    have e := pullW_eq_of_evalEq (s₁ U) l r
      (L := l ++ (A, true) :: (U, true) :: (U, false) :: (A, false) :: r)
      (t := l ++ (F, true) :: r) (t' := l ++ (F, true) :: r)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath, legS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) H
    rw [hK₂ U]
    refine Eq.trans (by simpa [legS, Slice.whisker] using e) ?_
    refine Eq.trans ?_ (pullW_congr (isPath_mergeW l r A U) (hH (A ⊗ U)))
    rw [pullW_run]
    rfl
  have hc : closeV j Λ (l.length + 1) true K₂
      (l ++ (A, true) :: (A, false) :: r) =
      pullW [pointS (l ++ [(A, true)]) ((A, false) :: r) Λ, ⟨l, .coupon f, r⟩] H
        (l ++ (A, true) :: (A, false) :: r) := by
    rw [show l.length + 1 = (l ++ [(A, true)]).length by simp]
    exact eq_of_line_eq (show l ++ (A, true) :: (A, false) :: r =
      l ++ [(A, true)] ++ (A, false) :: r by simp)
      ((closeV_eq hj hlift).trans (pullW_run _ _ _ _))
  have e := pullW_eq_of_evalEq s₂ l r (L := l ++ (A, true) :: (A, false) :: r)
    (t := l ++ (F, true) :: r) (t' := l ++ (F, true) :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath, pointS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
      TangleEnd.flip]) H
  refine hc.trans (Eq.trans (by simpa [pointS, Slice.whisker] using e) ?_)
  exact (pullW_run [_] [_] H _).symm.trans (pullW_congr
    (show IsPath (l ++ (A, true) :: (A, false) :: r) [(⟨l, .cap (A, true), r⟩ : Sl C)] (l ++ r)
      from ⟨rfl, rfl⟩) (closeV_eq hj hH).symm)

end Absorber

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

omit [BraidedCategory C] in
/-- The evaluation of a product, read through `(A ⊗ U)ᘁ ≅ Uᘁ ⊗ Aᘁ`, is the nested evaluation. -/
theorem rightDualTensorIso_inv_whiskerRight_evaluation (A U : C) :
    (rightDualTensorIso A U).inv ▷ (A ⊗ U) ≫ ε_ (A ⊗ U) ((A ⊗ U)ᘁ : C) =
      𝟙 _ ⊗≫ (Uᘁ : C) ◁ ε_ A (Aᘁ : C) ▷ U ⊗≫ ε_ U (Uᘁ : C) := by
  have := @rightAdjointMate_comp_evaluation C _ _ (A ⊗ U) (A ⊗ U) _ ⟨(Uᘁ : C) ⊗ (Aᘁ : C)⟩ (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
  exact this

/-- The identifications `Xᘁ ≅ ᘁX` of a ribbon category: the turned leg goes through the antipode
and the turned evaluation is the evaluation. -/
theorem exists_turningIso (hθ : IsRibbon θ) (hi : IsDualCoend (𝟭 C) F i) {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) :
    letI := toOtherRibbonCategory θ hθ
    ∃ d : ∀ X : C, (Xᘁ : C) ≅ (ᘁX : C),
      (∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X) ∧
      ∀ X : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ toRightCoendLeg i X =
        X ◁ (d X).hom ≫ i X ≫ γ := by
  let _ := toOtherRibbonCategory θ hθ
  choose d hd using exists_turnedLeg_eq hθ hi.1 hγ
  refine ⟨d, fun X => ?_, hd⟩
  have hγε : γ ≫ ε = ε :=
    hγ.comp_eq_of_natEndo (f := fun X => 𝟙 X) (fun X => by simp) fun X => by simp [he]
  have hj : toRightCoendLeg i X ≫ ε = ε_ X (Xᘁ : C) := by
    rw [toRightCoendLeg, Category.assoc, he,
      ← whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have h := congrArg (· ≫ ε) (hd X)
  simp only [Category.assoc, hγε, he, hj] at h
  exact h.symm

variable [Canon.RibbonCategory C] {d : ∀ X : C, (Xᘁ : C) ≅ (ᘁX : C)}

/-- The identifications `Xᘁ ≅ ᘁX` are natural. -/
theorem turningIso_naturality (hd : ∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X)
    {X Y : C} (f : X ⟶ Y) : (fᘁ) ≫ (d X).hom = (d Y).hom ≫ (ᘁf) := by
  apply hom_ext_whiskerLeft_comp_evaluation
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, hd, leftAdjointMate_comp_evaluation, whisker_exchange_assoc, hd,
    leftEvaluation_naturality]

/-- The identification of the duals of a product is the product of the identifications. -/
theorem turningIso_tensor (hd : ∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X)
    (A U : C) :
    (rightDualTensorIso A U).inv ≫ (d (A ⊗ U)).hom =
      ((d U).hom ⊗ₘ (d A).hom) ≫ (leftDualTensorIso A U).inv := by
  apply hom_ext_whiskerLeft_comp_evaluation
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, hd, leftDualTensorIso_inv_comp_evaluation, leftEvaluation,
    whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation,
    tensor_twistedEvaluation (twist_tensor A U)]
  calc _ = 𝟙 _ ⊗≫ A ◁ leftEvaluation U ▷ (Aᘁ : C) ⊗≫ leftEvaluation A := rfl
    _ = 𝟙 _ ⊗≫ A ◁ (U ◁ (d U).hom ≫ ε_ (ᘁU : C) U) ▷ (Aᘁ : C) ⊗≫
          A ◁ (d A).hom ⊗≫ ε_ (ᘁA : C) A := by
      simp only [← hd]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (U ◁ (d U).hom) ▷ (Aᘁ : C) ⊗≫
          (A ◁ (ε_ (ᘁU : C) U ▷ (Aᘁ : C) ≫ 𝟙_ C ◁ (d A).hom)) ⊗≫ ε_ (ᘁA : C) A := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange, MonoidalCategory.tensorHom_def]
      monoidal

/-- The antipode is invertible, as turning a pair round is. -/
theorem exists_antipode_inverse (hi : IsDualCoend (𝟭 C) F i)
    (hd : ∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X) {γ : F ⟶ F}
    (hl : ∀ X : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ toRightCoendLeg i X =
      X ◁ (d X).hom ≫ i X ≫ γ) :
    ∃ g : F ⟶ F, γ ≫ g = 𝟙 F ∧ g ≫ γ = 𝟙 F := by
  have hj := isRightDualCoend_toRightCoendLeg hi
  obtain ⟨g, hg, -⟩ := hj.universal
    (fun X => (β_ X (Xᘁ : C)).inv ≫ (twist X).inv ▷ (Xᘁ : C) ≫ X ◁ (d X).hom ≫ i X)
    fun X Y f => by
      have ht : (twist X).inv ≫ f = f ≫ (twist Y).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← twist_naturality f, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hdin : f ▷ (ᘁY : C) ≫ i Y = X ◁ (ᘁf) ≫ i X := hi.1 f
      rw [BraidedCategory.braiding_inv_naturality_right_assoc,
        BraidedCategory.braiding_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, turningIso_naturality hd f,
        MonoidalCategory.whiskerLeft_comp_assoc, ← hdin, whisker_exchange_assoc,
        ← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc]
  refine ⟨g, hi.hom_ext fun X => ?_,
    (hj.universal (toRightCoendLeg i) hj.dinatural).unique (fun X => ?_)
      fun X => Category.comp_id _⟩
  · rw [← cancel_epi (X ◁ (d X).hom)]
    change X ◁ (d X).hom ≫ i X ≫ γ ≫ g = X ◁ (d X).hom ≫ i X ≫ 𝟙 F
    rw [← reassoc_of% hl X, hg, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
      Category.comp_id]
  · rw [reassoc_of% hg X, ← hl X, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- Two strands beside a leg, as the leg of the product. -/
theorem exists_absorber (hi : IsDualCoend (𝟭 C) F i)
    (hd : ∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X) {γ : F ⟶ F}
    (hl : ∀ X : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ toRightCoendLeg i X =
      X ◁ (d X).hom ≫ i X ≫ γ)
    {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hi m) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
    (hΛ : IsTwoSidedIntegral m ε Λ) (hΛγ : Λ ≫ γ = Λ) (A : C) :
    ∃ Ψ : A ⊗ (F ⊗ (Aᘁ : C)) ⟶ F,
      (∀ U : C, A ◁ ((((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ toRightCoendLeg i U))
          ▷ (Aᘁ : C)) ≫ Ψ = 𝟙 _ ⊗≫ (A ⊗ U) ◁ (rightDualTensorIso A U).inv ≫
            (twist (A ⊗ U)).hom ▷ ((A ⊗ U : C)ᘁ : C) ≫ (β_ (A ⊗ U) ((A ⊗ U : C)ᘁ : C)).hom ≫
              toRightCoendLeg i (A ⊗ U)) ∧
      A ◁ ((λ_ (Aᘁ : C)).inv ≫ Λ ▷ (Aᘁ : C)) ≫ Ψ = leftEvaluation A ≫ Λ := by
  obtain ⟨g, hg, -⟩ := exists_antipode_inverse hi hd hl
  let Ψ' : (A ⊗ F) ⊗ (ᘁA : C) ⟶ F :=
    (β_ F A).inv ▷ (ᘁA : C) ≫ (α_ _ _ _).hom ≫ F ◁ i A ≫ m
  refine ⟨A ◁ (g ⊗ₘ (d A).hom) ≫ (α_ A F (ᘁA : C)).inv ≫ Ψ' ≫ γ, fun U => ?_, ?_⟩
  · have hprod : 𝟙 _ ⊗≫ A ◁ i U ▷ (ᘁA : C) ≫ (α_ A F (ᘁA : C)).inv ≫ Ψ' =
        (A ⊗ U) ◁ (leftDualTensorIso A U).inv ≫ i (A ⊗ U) := by
      have hML : (i U ⊗ₘ i A) ≫ m = dualCoendBraidML U A ≫ i (A ⊗ U) := by
        simpa using (hm U A).2
      calc _ = 𝟙 _ ⊗≫ (A ◁ i U ≫ (β_ F A).inv) ▷ (ᘁA : C) ⊗≫ F ◁ i A ≫ m := by monoidal
        _ = 𝟙 _ ⊗≫ (β_ (U ⊗ (ᘁU : C)) A).inv ▷ (ᘁA : C) ⊗≫ (i U ⊗ₘ i A) ≫ m := by
          rw [BraidedCategory.braiding_inv_naturality_right, MonoidalCategory.tensorHom_def]
          monoidal
        _ = 𝟙 _ ⊗≫ ((β_ (U ⊗ (ᘁU : C)) A).inv ≫ (β_ (U ⊗ (ᘁU : C)) A).hom) ▷ (ᘁA : C) ⊗≫
            (A ⊗ U) ◁ (leftDualTensorIso A U).inv ≫ i (A ⊗ U) := by
          rw [hML, dualCoendBraidML]
          monoidal
        _ = _ := by
          rw [Iso.inv_hom_id]
          monoidal
    rw [hl U, hl (A ⊗ U)]
    calc _ = A ◁ ((U ◁ (d U).hom ≫ i U) ▷ (Aᘁ : C) ≫ F ◁ (d A).hom) ≫
          (α_ A F (ᘁA : C)).inv ≫ Ψ' ≫ γ := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_comp_tensorHom,
            Category.assoc, Category.assoc, hg, Category.comp_id, MonoidalCategory.tensorHom_def]
      _ = 𝟙 _ ⊗≫ (A ⊗ U) ◁ ((d U).hom ⊗ₘ (d A).hom) ≫
          (𝟙 _ ⊗≫ A ◁ i U ▷ (ᘁA : C) ≫ (α_ A F (ᘁA : C)).inv ≫ Ψ') ≫ γ := by
          rw [← whisker_exchange, MonoidalCategory.tensorHom_def']
          monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ U) ◁ (((d U).hom ⊗ₘ (d A).hom) ≫ (leftDualTensorIso A U).inv) ≫
          i (A ⊗ U) ≫ γ := by
          rw [hprod]
          monoidal
      _ = _ := by
          rw [← turningIso_tensor hd]
          monoidal
  · have hg' : Λ ≫ g = Λ := by
      conv_lhs => rw [← hΛγ]
      rw [Category.assoc, hg, Category.comp_id]
    have hΨ' : A ◁ ((λ_ (ᘁA : C)).inv ≫ Λ ▷ (ᘁA : C)) ≫ (α_ A F (ᘁA : C)).inv ≫ Ψ' =
        ε_ (ᘁA : C) A ≫ Λ := by
      calc _ = 𝟙 _ ⊗≫ (A ◁ Λ ≫ (β_ F A).inv) ▷ (ᘁA : C) ⊗≫ F ◁ i A ≫ m := by monoidal
        _ = 𝟙 _ ⊗≫ (Λ ▷ (A ⊗ (ᘁA : C)) ≫ F ◁ i A) ≫ m := by
          rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
          monoidal
        _ = i A ≫ (λ_ F).inv ≫ Λ ▷ F ≫ m := by
          rw [← whisker_exchange]
          monoidal
        _ = _ := by rw [hΛ.1, reassoc_of% he A]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    have e : ((λ_ (Aᘁ : C)).inv ≫ Λ ▷ (Aᘁ : C)) ≫ (g ⊗ₘ (d A).hom) =
        (d A).hom ≫ (λ_ (ᘁA : C)).inv ≫ Λ ▷ (ᘁA : C) := by
      rw [Category.assoc, whiskerRight_comp_tensorHom, hg', MonoidalCategory.tensorHom_def',
        leftUnitor_inv_naturality_assoc]
    rw [e, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hΨ', hΛγ, ← Category.assoc,
      hd]

variable [HasZeroMorphisms C]

/-- A two-sided integral fixed by the antipode absorbs a parallel strand. -/
theorem isAbsorbing_of_turningIso (hi : IsDualCoend (𝟭 C) F i)
    (hd : ∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X) {γ : F ⟶ F}
    (hl : ∀ X : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ toRightCoendLeg i X =
      X ◁ (d X).hom ≫ i X ≫ γ)
    {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hi m) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
    (hΛ : IsTwoSidedIntegral m ε Λ) (hΛγ : Λ ≫ γ = Λ) :
    IsAbsorbing (toRightCoendLeg i) Λ :=
  isAbsorbing_of_absorber (isRightDualCoend_toRightCoendLeg hi)
    fun A => exists_absorber hi hd hl hm he hΛ hΛγ A

omit [HasZeroMorphisms C] in
/-- An element fixed by the antipode is fixed by the reversals of the legs. -/
theorem isReversalFixed_of_turningIso (hi : IsDualCoend (𝟭 C) F i)
    (hd : ∀ X : C, X ◁ (d X).hom ≫ ε_ (ᘁX : C) X = leftEvaluation X) {γ : F ⟶ F}
    (hl : ∀ X : C, (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ toRightCoendLeg i X =
      X ◁ (d X).hom ≫ i X ≫ γ) {Λ : 𝟙_ C ⟶ F} (hΛγ : Λ ≫ γ = Λ) :
    IsReversalFixed (toRightCoendLeg i) Λ := by
  obtain ⟨g, hg, -⟩ := exists_antipode_inverse hi hd hl
  refine ⟨γ, g, hΛγ, ?_, fun X => ?_, fun X => ?_⟩
  · conv_lhs => rw [← hΛγ]
    rw [Category.assoc, hg, Category.comp_id]
  · have e : (doubleDualBackIso X).hom ≫ (leftDualOfRightDualIso X).inv = (d (Xᘁ : C)).hom := by
      apply hom_ext_whiskerLeft_comp_evaluation
      rw [hd, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← doubleDualBackIso_leftEvaluation,
        ← whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
        ← MonoidalCategory.whiskerLeft_comp_assoc ((Xᘁ : C)) (leftDualOfRightDualIso X).inv,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [hl, toRightCoendLeg, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, e]
  · have e : (d X).hom ≫ (ᘁ(doubleDualBackIso X).hom) =
        (leftDualOfRightDualIso (Xᘁ : C)).inv := by
      apply hom_ext_whiskerLeft_comp_evaluation
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftAdjointMate_comp_evaluation,
        whisker_exchange_assoc, hd, doubleDualBackIso_evaluation,
        ← whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have hdin : (doubleDualBackIso X).hom ▷ (ᘁX : C) ≫ i X =
        ((Xᘁ : C)ᘁ : C) ◁ (ᘁ(doubleDualBackIso X).hom) ≫ i ((Xᘁ : C)ᘁ : C) :=
      hi.1 (doubleDualBackIso X).hom
    rw [reassoc_of% hl X, hg, Category.comp_id, ← whisker_exchange_assoc, hdin,
      ← MonoidalCategory.whiskerLeft_comp_assoc, e]
    rfl

end Lyubashenko.Contraction

namespace Lyubashenko.Contraction

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- A two-sided integral fixed by the antipode absorbs a parallel strand. -/
theorem isAbsorbing_integral [HasZeroMorphisms C] (hθ : IsRibbon θ)
    (hi : IsDualCoend (𝟭 C) F i) {γ : F ⟶ F} (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hi m) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
    (hΛ : IsTwoSidedIntegral m ε Λ) (hΛγ : Λ ≫ γ = Λ) :
    letI := toOtherRibbonCategory θ hθ
    IsAbsorbing (toRightCoendLeg i) Λ := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨d, hd, hl⟩ := exists_turningIso hθ hi hγ he
  exact isAbsorbing_of_turningIso hi hd hl hm he hΛ hΛγ

/-- An element fixed by the antipode is fixed by the reversals of the legs. -/
theorem isReversalFixed_integral (hθ : IsRibbon θ) (hi : IsDualCoend (𝟭 C) F i) {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F} (hΛγ : Λ ≫ γ = Λ) :
    letI := toOtherRibbonCategory θ hθ
    IsReversalFixed (toRightCoendLeg i) Λ := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨d, hd, hl⟩ := exists_turningIso hθ hi hγ he
  exact isReversalFixed_of_turningIso hi hd hl hΛγ

end Lyubashenko.Contraction
