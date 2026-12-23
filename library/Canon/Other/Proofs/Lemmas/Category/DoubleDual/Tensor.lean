import Canon.Other.Proofs.Lemmas.Category.Pivotal

/-!
# Naturality of the monoidal structure of the double dual
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- The comparison of the dual of a tensor product with the tensor product of the duals is
natural. -/
theorem rightAdjointMate_tensor {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g)ᘁ ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X' Y').hom ≫ (gᘁ ⊗ₘ fᘁ) := by
  let : ExactPairing (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := ExactPairing.tensor
  have key : (gᘁ ⊗ₘ fᘁ) ▷ (X ⊗ Y) ≫
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      ((Y'ᘁ : C) ⊗ (X'ᘁ : C)) ◁ (f ⊗ₘ g) ≫
      @ExactPairing.evaluation C _ _ (X' ⊗ Y') (Y'ᘁ ⊗ X'ᘁ) ExactPairing.tensor := by
    rw [tensor_evaluation, tensor_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ gᘁ ▷ (((X'ᘁ : C) ⊗ X) ⊗ Y) ⊗≫ (Yᘁ : C) ◁ (fᘁ ▷ X) ▷ Y ⊗≫
          (Yᘁ : C) ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']
        calc
          _ = 𝟙 _ ⊗≫ (((Y'ᘁ : C) ◁ fᘁ ≫ gᘁ ▷ (Xᘁ : C)) ▷ (X ⊗ Y)) ⊗≫
              (Yᘁ : C) ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ ε_ Y Yᘁ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ gᘁ ▷ ((X'ᘁ : C) ⊗ X ⊗ Y) ⊗≫
          (Yᘁ : C) ◁ ((fᘁ ▷ X ≫ ε_ X Xᘁ) ▷ Y) ⊗≫ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (gᘁ ▷ (((X'ᘁ : C) ⊗ X) ⊗ Y) ≫
          (Yᘁ : C) ◁ ((((X'ᘁ : C) ◁ f) ≫ ε_ X' X'ᘁ) ▷ Y)) ⊗≫ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by
        rw [rightAdjointMate_comp_evaluation f]
        monoidal
      _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ ((((X'ᘁ : C) ◁ f) ≫ ε_ X' X'ᘁ) ▷ Y) ⊗≫
          (gᘁ ▷ Y ≫ ε_ Y Yᘁ) := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ ((((X'ᘁ : C) ◁ f) ≫ ε_ X' X'ᘁ) ▷ Y) ⊗≫
          ((Y'ᘁ : C) ◁ g ≫ ε_ Y' Y'ᘁ) := by
        rw [rightAdjointMate_comp_evaluation g]
      _ = 𝟙 _ ⊗≫ (Y'ᘁ : C) ◁ ((((X'ᘁ : C) ◁ f) ≫ ε_ X' X'ᘁ) ▷ Y ≫ 𝟙_ C ◁ g) ⊗≫
          ε_ Y' Y'ᘁ := by monoidal
      _ = _ := by
        rw [← whisker_exchange, tensorHom_def']
        monoidal
  apply hom_rightDual_ext (X := X ⊗ Y)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation, key,
    ← whisker_exchange_assoc, rightDualTensorIso_hom_comp_evaluation]

/-- The monoidal structure of the double dual is natural. -/
theorem doubleDualTensorIso_naturality {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ g)ᘁ)ᘁ ≫ (doubleDualTensorIso X' Y').hom =
      (doubleDualTensorIso X Y).hom ≫ ((fᘁ)ᘁ ⊗ₘ (gᘁ)ᘁ) := by
  have h : (rightDualTensorIso X' Y').inv ≫ (f ⊗ₘ g)ᘁ =
      (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso X Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← rightAdjointMate_tensor f g, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [doubleDualTensorIso, rightDualMapIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (((f ⊗ₘ g)ᘁ)ᘁ), ← comp_rightAdjointMate, h, comp_rightAdjointMate,
    Category.assoc, rightAdjointMate_tensor]

/-- The left trace of the comparison of the unit with its double dual is one. -/
theorem leftQuantumTrace_unitDoubleDualIso :
    leftQuantumTrace (unitDoubleDualIso (C := C)).inv = 𝟙 (𝟙_ C) := by
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  rw [leftQuantumTrace]
  simp only [unitDoubleDualIso, rightDualMapIso, Iso.trans_inv, Iso.symm_inv, comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc, reassoc_of% hη, evaluation_unit, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The right trace of the comparison of the unit with its double dual is one. -/
theorem rightQuantumTrace_unitDoubleDualIso :
    rightQuantumTrace (unitDoubleDualIso (C := C)).hom = 𝟙 (𝟙_ C) := by
  have hη : η_ (𝟙_ C) (𝟙_ C)ᘁ ≫ (𝟙_ C) ◁ (unitRightDualIso C).hom = (ρ_ (𝟙_ C)).inv := by
    have := @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
      hasRightDualUnit (RightRigidCategory.rightDual _) (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at this
    exact this
  rw [rightQuantumTrace]
  simp only [unitDoubleDualIso, rightDualMapIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange_assoc, reassoc_of% hη,
    evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]

omit [RightRigidCategory C] in
/-- The evaluation of a tensor product of two pairings. -/
theorem exactPairingTensor_evaluation {V V' W W' : C} (P : ExactPairing V V')
    (P' : ExactPairing W W') :
    @ExactPairing.evaluation C _ _ (V ⊗ W) (W' ⊗ V')
        (@ExactPairing.tensor C _ _ V W V' W' P P') =
      (𝟙 ((W' ⊗ V') ⊗ V ⊗ W) ⊗≫ W' ◁ (@ExactPairing.evaluation C _ _ V V' P ▷ W) ⊗≫
        @ExactPairing.evaluation C _ _ W W' P') :=
  rfl

/-- The comparison of duals of tensor products is associative. -/
theorem rightAdjointMate_associator (X Y Z : C) :
    (α_ X Y Z).homᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫
        (Zᘁ : C) ◁ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).hom := by
  let P : ExactPairing (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := ExactPairing.tensor
  let Q : ExactPairing ((X ⊗ Y) ⊗ Z) ((Zᘁ : C) ⊗ ((Yᘁ : C) ⊗ (Xᘁ : C))) :=
    @ExactPairing.tensor C _ _ (X ⊗ Y) Z ((Yᘁ : C) ⊗ (Xᘁ : C)) Zᘁ P _
  have hQ : @ExactPairing.evaluation C _ _ ((X ⊗ Y) ⊗ Z) _ Q =
      (𝟙 ((Zᘁ ⊗ (Yᘁ ⊗ Xᘁ)) ⊗ (X ⊗ Y) ⊗ Z) ⊗≫ (Zᘁ : C) ◁
        (@ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) P ▷ Z) ⊗≫ ε_ Z Zᘁ) :=
    (exactPairingTensor_evaluation P _).trans (by monoidal)
  have h1 : ((Zᘁ : C) ◁ (rightDualTensorIso X Y).hom) ▷ ((X ⊗ Y) ⊗ Z) ≫
      @ExactPairing.evaluation C _ _ ((X ⊗ Y) ⊗ Z) _ Q =
      @ExactPairing.evaluation C _ _ ((X ⊗ Y) ⊗ Z) (Zᘁ ⊗ (X ⊗ Y)ᘁ) ExactPairing.tensor := by
    rw [hQ, tensor_evaluation (X ⊗ Y) Z, ← rightDualTensorIso_hom_comp_evaluation X Y]
    monoidal
  have h2 : ((rightDualTensorIso Y Z).hom ▷ (Xᘁ : C) ≫
        (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).hom) ▷ ((X ⊗ Y) ⊗ Z) ≫
      @ExactPairing.evaluation C _ _ ((X ⊗ Y) ⊗ Z) _ Q =
      (((Y ⊗ Z)ᘁ : C) ⊗ (Xᘁ : C)) ◁ (α_ X Y Z).hom ≫
        @ExactPairing.evaluation C _ _ (X ⊗ Y ⊗ Z) ((Y ⊗ Z)ᘁ ⊗ Xᘁ) ExactPairing.tensor := by
    rw [hQ, tensor_evaluation X (Y ⊗ Z), tensor_evaluation X Y,
      ← rightDualTensorIso_hom_comp_evaluation Y Z, tensor_evaluation Y Z]
    calc
      _ = 𝟙 _ ⊗≫ ((rightDualTensorIso Y Z).hom ▷ (((Xᘁ : C) ⊗ X) ⊗ (Y ⊗ Z)) ≫
          ((Zᘁ : C) ⊗ (Yᘁ : C)) ◁ (ε_ X Xᘁ ▷ (Y ⊗ Z))) ⊗≫
          (Zᘁ : C) ◁ (ε_ Y Yᘁ ▷ Z) ⊗≫ ε_ Z Zᘁ := by monoidal
      _ = 𝟙 _ ⊗≫ (((Y ⊗ Z)ᘁ : C) ◁ (ε_ X Xᘁ ▷ (Y ⊗ Z)) ≫
          (rightDualTensorIso Y Z).hom ▷ (𝟙_ C ⊗ (Y ⊗ Z))) ⊗≫
          (Zᘁ : C) ◁ (ε_ Y Yᘁ ▷ Z) ⊗≫ ε_ Z Zᘁ := by rw [whisker_exchange]
      _ = _ := by monoidal
  apply hom_rightDual_ext (X := (X ⊗ Y) ⊗ Z)
  simp only [comp_whiskerRight, Category.assoc] at h2 ⊢
  rw [h1, rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation,
    h2, ← whisker_exchange_assoc,
    rightDualTensorIso_hom_comp_evaluation]

/-- The comparison of duals of tensor products is left unital. -/
theorem rightAdjointMate_leftUnitor (X : C) :
    (λ_ X).homᘁ ≫ (rightDualTensorIso (𝟙_ C) X).hom ≫ (Xᘁ : C) ◁ (unitRightDualIso C).hom =
      (ρ_ (Xᘁ : C)).inv := by
  let Q : ExactPairing (𝟙_ C ⊗ X) ((Xᘁ : C) ⊗ 𝟙_ C) :=
    @ExactPairing.tensor C _ _ (𝟙_ C) X (𝟙_ C) Xᘁ exactPairingUnit _
  have hQ : @ExactPairing.evaluation C _ _ (𝟙_ C ⊗ X) _ Q =
      (𝟙 ((Xᘁ ⊗ 𝟙_ C) ⊗ 𝟙_ C ⊗ X) ⊗≫ (Xᘁ : C) ◁
        (@ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit ▷ X) ⊗≫ ε_ X Xᘁ) :=
    (exactPairingTensor_evaluation exactPairingUnit _).trans (by monoidal)
  have hu : @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit = (ρ_ (𝟙_ C)).hom := rfl
  have h1 : ((Xᘁ : C) ◁ (unitRightDualIso C).hom) ▷ (𝟙_ C ⊗ X) ≫
      @ExactPairing.evaluation C _ _ (𝟙_ C ⊗ X) _ Q =
      @ExactPairing.evaluation C _ _ (𝟙_ C ⊗ X) (Xᘁ ⊗ (𝟙_ C)ᘁ) ExactPairing.tensor := by
    rw [hQ, hu, tensor_evaluation (𝟙_ C) X, evaluation_unit]
    monoidal
  apply hom_rightDual_ext (X := 𝟙_ C ⊗ X)
  simp only [comp_whiskerRight, Category.assoc]
  rw [h1, rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation, hQ, hu]
  monoidal

/-- The comparison of duals of tensor products is right unital. -/
theorem rightAdjointMate_rightUnitor (X : C) :
    (ρ_ X).homᘁ ≫ (rightDualTensorIso X (𝟙_ C)).hom ≫ (unitRightDualIso C).hom ▷ (Xᘁ : C) =
      (λ_ (Xᘁ : C)).inv := by
  let Q : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ (Xᘁ : C)) :=
    @ExactPairing.tensor C _ _ X (𝟙_ C) Xᘁ (𝟙_ C) _ exactPairingUnit
  have hQ : @ExactPairing.evaluation C _ _ (X ⊗ 𝟙_ C) _ Q =
      (𝟙 ((𝟙_ C ⊗ Xᘁ) ⊗ X ⊗ 𝟙_ C) ⊗≫ (𝟙_ C) ◁ (ε_ X Xᘁ ▷ 𝟙_ C) ⊗≫
        @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit) :=
    (exactPairingTensor_evaluation _ exactPairingUnit).trans (by monoidal)
  have hu : @ExactPairing.evaluation C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit = (ρ_ (𝟙_ C)).hom := rfl
  have h1 : ((unitRightDualIso C).hom ▷ (Xᘁ : C)) ▷ (X ⊗ 𝟙_ C) ≫
      @ExactPairing.evaluation C _ _ (X ⊗ 𝟙_ C) _ Q =
      @ExactPairing.evaluation C _ _ (X ⊗ 𝟙_ C) ((𝟙_ C)ᘁ ⊗ Xᘁ) ExactPairing.tensor := by
    rw [hQ, hu, tensor_evaluation X (𝟙_ C), evaluation_unit]
    calc
      _ = 𝟙 _ ⊗≫ ((unitRightDualIso C).hom ▷ (((Xᘁ : C) ⊗ X) ⊗ 𝟙_ C) ≫
          𝟙_ C ◁ (ε_ X Xᘁ ▷ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  apply hom_rightDual_ext (X := X ⊗ 𝟙_ C)
  simp only [comp_whiskerRight, Category.assoc]
  rw [h1, rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation, hQ, hu]
  monoidal

/-- The monoidal structure of the double dual is associative. -/
theorem doubleDualTensorIso_associativity (X Y Z : C) :
    ((α_ X Y Z).homᘁ)ᘁ ≫ (doubleDualTensorIso X (Y ⊗ Z)).hom ≫
        ((Xᘁ)ᘁ : C) ◁ (doubleDualTensorIso Y Z).hom =
      (doubleDualTensorIso (X ⊗ Y) Z).hom ≫ (doubleDualTensorIso X Y).hom ▷ ((Zᘁ)ᘁ : C) ≫
        (α_ _ _ _).hom := by
  have n1 := rightAdjointMate_tensor (rightDualTensorIso Y Z).inv (𝟙 (Xᘁ : C))
  have n2 := rightAdjointMate_tensor (𝟙 (Zᘁ : C)) (rightDualTensorIso X Y).inv
  rw [rightAdjointMate_id, tensorHom_id, id_tensorHom] at n1
  rw [rightAdjointMate_id, id_tensorHom, tensorHom_id] at n2
  have hP : (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫ (rightDualTensorIso X (Y ⊗ Z)).inv ≫
      (α_ X Y Z).homᘁ = (α_ (Zᘁ : C) (Yᘁ : C) (Xᘁ : C)).hom ≫
        (Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (X ⊗ Y) Z).inv := by
    have h := congrArg (fun t => (rightDualTensorIso Y Z).inv ▷ (Xᘁ : C) ≫
      (rightDualTensorIso X (Y ⊗ Z)).inv ≫ t ≫ (Zᘁ : C) ◁ (rightDualTensorIso X Y).inv ≫
        (rightDualTensorIso (X ⊗ Y) Z).inv) (rightAdjointMate_associator X Y Z)
    simpa using h
  simp only [doubleDualTensorIso, rightDualMapIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% n1.symm, reassoc_of% n2.symm, ← comp_rightAdjointMate_assoc,
    ← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate_assoc, hP]
  simp only [comp_rightAdjointMate, Category.assoc]
  rw [rightAdjointMate_associator]

/-- The monoidal structure of the double dual is left unital. -/
theorem doubleDualTensorIso_leftUnitality (X : C) :
    (doubleDualTensorIso (𝟙_ C) X).hom ≫ (unitDoubleDualIso (C := C)).hom ▷ ((Xᘁ)ᘁ : C) ≫
        (λ_ _).hom = ((λ_ X).homᘁ)ᘁ := by
  have n := rightAdjointMate_tensor (𝟙 (Xᘁ : C)) (unitRightDualIso C).inv
  rw [rightAdjointMate_id, id_tensorHom, tensorHom_id] at n
  have hC : (rightDualTensorIso (Xᘁ : C) (𝟙_ C)).hom ≫
      (unitRightDualIso C).hom ▷ ((Xᘁ)ᘁ : C) ≫ (λ_ _).hom = ((ρ_ (Xᘁ : C)).inv)ᘁ := by
    have h := congrArg (fun t => ((ρ_ (Xᘁ : C)).inv)ᘁ ≫ t ≫ (λ_ _).hom)
      (rightAdjointMate_rightUnitor (Xᘁ : C))
    simpa [← comp_rightAdjointMate_assoc] using h
  have hB : (ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ (unitRightDualIso C).inv ≫
      (rightDualTensorIso (𝟙_ C) X).inv = (λ_ X).homᘁ := by
    rw [← rightAdjointMate_leftUnitor X]
    simp
  simp only [doubleDualTensorIso, unitDoubleDualIso, rightDualMapIso, Iso.trans_hom,
    Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% n.symm, hC]
  simp only [← comp_rightAdjointMate, Category.assoc, hB]

/-- The monoidal structure of the double dual is right unital. -/
theorem doubleDualTensorIso_rightUnitality (X : C) :
    (doubleDualTensorIso X (𝟙_ C)).hom ≫ ((Xᘁ)ᘁ : C) ◁ (unitDoubleDualIso (C := C)).hom ≫
        (ρ_ _).hom = ((ρ_ X).homᘁ)ᘁ := by
  have n := rightAdjointMate_tensor (unitRightDualIso C).inv (𝟙 (Xᘁ : C))
  rw [rightAdjointMate_id, id_tensorHom, tensorHom_id] at n
  have hB : (rightDualTensorIso (𝟙_ C) (Xᘁ : C)).hom ≫
      ((Xᘁ)ᘁ : C) ◁ (unitRightDualIso C).hom ≫ (ρ_ _).hom = ((λ_ (Xᘁ : C)).inv)ᘁ := by
    have h := congrArg (fun t => ((λ_ (Xᘁ : C)).inv)ᘁ ≫ t ≫ (ρ_ _).hom)
      (rightAdjointMate_leftUnitor (Xᘁ : C))
    simpa [← comp_rightAdjointMate_assoc] using h
  have hC : (λ_ (Xᘁ : C)).inv ≫ (unitRightDualIso C).inv ▷ (Xᘁ : C) ≫
      (rightDualTensorIso X (𝟙_ C)).inv = (ρ_ X).homᘁ := by
    rw [← rightAdjointMate_rightUnitor X]
    simp
  simp only [doubleDualTensorIso, unitDoubleDualIso, rightDualMapIso, Iso.trans_hom,
    Iso.symm_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% n.symm, hB]
  simp only [← comp_rightAdjointMate, Category.assoc, hC]

/-- The double dual of an evaluation is the evaluation of the double duals. -/
theorem doubleDual_evaluation (X : C) :
    (doubleDualTensorIso Xᘁ X).inv ≫ ((ε_ X Xᘁ)ᘁ)ᘁ ≫ (unitDoubleDualIso (C := C)).hom =
      ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ := by
  rw [doubleDual_pairing (ε_ X Xᘁ) (η_ Xᘁ (Xᘁ)ᘁ)]
  · rw [tensor_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ (((Xᘁ)ᘁ)ᘁ : C) ◁ (((Xᘁ)ᘁ : C) ◁ η_ Xᘁ (Xᘁ)ᘁ ⊗≫
          ε_ Xᘁ (Xᘁ)ᘁ ▷ ((Xᘁ)ᘁ : C)) ⊗≫
          ε_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ := by monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  · rw [tensor_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ (η_ Xᘁ (Xᘁ)ᘁ ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ Xᘁ (Xᘁ)ᘁ) ▷ X ⊗≫
          ε_ X Xᘁ := by
        monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The transpose of an evaluation is the coevaluation of the dual. -/
theorem rightAdjointMate_evaluation (X : C) :
    (unitRightDualIso C).inv ≫ (ε_ X Xᘁ)ᘁ ≫ (rightDualTensorIso Xᘁ X).hom =
      η_ Xᘁ (Xᘁ)ᘁ := by
  let : ExactPairing ((Xᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ ((Xᘁ)ᘁ : C)) := ExactPairing.tensor
  apply hom_rightDual_ext (X := (Xᘁ : C) ⊗ X)
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightDualTensorIso_hom_comp_evaluation, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, evaluation_unit, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ ε_ X Xᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ Xᘁ (Xᘁ)ᘁ ▷ (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ ε_ Xᘁ (Xᘁ)ᘁ) ▷ X ⊗≫ ε_ X Xᘁ := by
      rw [evaluation_coevaluation'']; monoidal
    _ = _ := by monoidal

/-- The double dual of a coevaluation is the coevaluation of the double duals. -/
theorem doubleDual_coevaluation (X : C) :
    ((η_ X Xᘁ)ᘁ)ᘁ ≫ (doubleDualTensorIso X Xᘁ).hom =
      (unitDoubleDualIso (C := C)).hom ≫ η_ (Xᘁ)ᘁ ((Xᘁ)ᘁ)ᘁ := by
  have hq : (rightDualTensorIso X Xᘁ).inv ≫ (η_ X Xᘁ)ᘁ =
      ε_ Xᘁ (Xᘁ)ᘁ ≫ (unitRightDualIso C).inv := by
    rw [← cancel_mono (unitRightDualIso C).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, rightAdjointMate_state, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, rightDualTensorIso_inv_comp_evaluation, tensor_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ ((Xᘁ)ᘁ : C) ◁ ((Xᘁ : C) ◁ η_ X Xᘁ ⊗≫ ε_ X Xᘁ ▷ (Xᘁ : C)) ⊗≫
          ε_ Xᘁ (Xᘁ)ᘁ ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  simp only [doubleDualTensorIso, unitDoubleDualIso, rightDualMapIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc]
  rw [← comp_rightAdjointMate_assoc, hq, comp_rightAdjointMate, Category.assoc,
    ← rightAdjointMate_evaluation (Xᘁ : C), Iso.hom_inv_id_assoc]

end Canon
