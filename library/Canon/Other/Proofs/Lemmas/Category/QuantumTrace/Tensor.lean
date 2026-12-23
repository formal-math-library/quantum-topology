import Canon.Other.Proofs.Lemmas.Category.Pivotal

/-!
# Quantum traces on tensor products

A quantum trace on a tensor product is computed by closing up one factor after the other.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Close up the second factor of a morphism `X ⊗ Y ⟶ A ⊗ Yᘁᘁ` on the right. -/
def closeRight {X A Y : C} (w : X ⊗ Y ⟶ A ⊗ (Yᘁ)ᘁ) : X ⟶ A :=
  (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ _ _ _).inv ≫ w ▷ (Yᘁ : C) ≫ (α_ _ _ _).hom ≫
    A ◁ ε_ Yᘁ (Yᘁ)ᘁ ≫ (ρ_ A).hom

/-- Close up the first factor of a morphism `Aᘁᘁ ⊗ Y ⟶ A ⊗ B` on the left. -/
def closeLeft {A Y B : C} (w : (Aᘁ)ᘁ ⊗ Y ⟶ A ⊗ B) : Y ⟶ B :=
  (λ_ Y).inv ≫ η_ Aᘁ (Aᘁ)ᘁ ▷ Y ≫ (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ w ≫ (α_ _ _ _).inv ≫
    ε_ A Aᘁ ▷ B ≫ (λ_ B).hom

theorem comp_closeRight {X' X A Y : C} (u : X' ⟶ X) (w : X ⊗ Y ⟶ A ⊗ (Yᘁ)ᘁ) :
    u ≫ closeRight w = closeRight (u ▷ Y ≫ w) := by
  simp only [closeRight, comp_whiskerRight, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp

theorem comp_closeLeft {A Y' Y B : C} (u : Y' ⟶ Y) (w : (Aᘁ)ᘁ ⊗ Y ⟶ A ⊗ B) :
    u ≫ closeLeft w = closeLeft (((Aᘁ)ᘁ : C) ◁ u ≫ w) := by
  simp only [closeLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp

/-- Closing up the left factor on the left and the right factor on the right in either order. -/
theorem rightQuantumTrace_closeRight {A Y : C} (w : (Aᘁ)ᘁ ⊗ Y ⟶ A ⊗ (Yᘁ)ᘁ) :
    rightQuantumTrace (closeRight w) = leftQuantumTrace (closeLeft w) := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ Aᘁ (Aᘁ)ᘁ ▷ 𝟙_ C ≫ ((Aᘁ : C) ⊗ ((Aᘁ)ᘁ : C)) ◁ η_ Y Yᘁ) ⊗≫
        ((Aᘁ : C) ◁ w) ▷ (Yᘁ : C) ⊗≫
        (((Aᘁ : C) ⊗ A) ◁ ε_ Yᘁ (Yᘁ)ᘁ ≫ ε_ A Aᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [rightQuantumTrace, closeRight]
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Y Yᘁ ≫ η_ Aᘁ (Aᘁ)ᘁ ▷ (Y ⊗ (Yᘁ : C))) ⊗≫
        ((Aᘁ : C) ◁ w) ▷ (Yᘁ : C) ⊗≫
        (ε_ A Aᘁ ▷ (((Yᘁ)ᘁ : C) ⊗ (Yᘁ : C)) ≫ 𝟙_ C ◁ ε_ Yᘁ (Yᘁ)ᘁ) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = _ := by
      rw [leftQuantumTrace, closeLeft]
      monoidal

theorem coevaluation_comp_rightDualTensorIso (X Y : C) :
    η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
      @ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor := by
  let : ExactPairing (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) := ExactPairing.tensor
  have := @coevaluation_comp_rightAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y)
    ⟨(Yᘁ : C) ⊗ (Xᘁ : C)⟩ (RightRigidCategory.rightDual _) (𝟙 _)
  simp only [id_whiskerRight, Category.comp_id] at this
  exact this

/-- The left trace on a tensor product closes up the right factor first. -/
theorem leftQuantumTrace_tensor {X Y : C} (w : X ⊗ Y ⟶ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) :
    leftQuantumTrace (w ≫ (doubleDualTensorIso X Y).inv) = leftQuantumTrace (closeRight w) := by
  calc
    _ = (η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom) ≫
          w ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
          @ExactPairing.evaluation C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C))
            (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) ExactPairing.tensor := by
      simp only [leftQuantumTrace, doubleDualTensorIso, rightDualMapIso, Iso.trans_inv,
        Iso.symm_inv, comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
        rightDualTensorIso_inv_comp_evaluation]
    _ = (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ (Xᘁ : C) ⊗≫ 𝟙 _) ≫
          w ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
          @ExactPairing.evaluation C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C))
            (((Xᘁ)ᘁ : C) ⊗ ((Yᘁ)ᘁ : C)) ExactPairing.tensor := by
      rw [coevaluation_comp_rightDualTensorIso]
      rfl
    _ = _ := by
      rw [leftQuantumTrace, closeRight, tensor_evaluation]
      monoidal

/-- The right trace on a tensor product closes up the left factor first. -/
theorem rightQuantumTrace_tensor {A B : C} (w : (Aᘁ)ᘁ ⊗ (Bᘁ)ᘁ ⟶ A ⊗ B) :
    rightQuantumTrace ((doubleDualTensorIso A B).hom ≫ w) = rightQuantumTrace (closeLeft w) := by
  calc
    _ = (η_ ((Bᘁ : C) ⊗ (Aᘁ : C)) ((Bᘁ : C) ⊗ (Aᘁ : C))ᘁ ≫
          ((Bᘁ : C) ⊗ (Aᘁ : C)) ◁ (rightDualTensorIso (Bᘁ) (Aᘁ)).hom) ≫
          ((Bᘁ : C) ⊗ (Aᘁ : C)) ◁ w ≫
          @ExactPairing.evaluation C _ _ (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) ExactPairing.tensor := by
      simp only [rightQuantumTrace, doubleDualTensorIso, rightDualMapIso, Iso.trans_hom,
        Iso.symm_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, rightDualTensorIso_inv_comp_evaluation]
    _ = (η_ Bᘁ (Bᘁ)ᘁ ⊗≫ ((Bᘁ : C) ◁ η_ Aᘁ (Aᘁ)ᘁ) ▷ ((Bᘁ)ᘁ : C) ⊗≫ 𝟙 _) ≫
          ((Bᘁ : C) ⊗ (Aᘁ : C)) ◁ w ≫
          @ExactPairing.evaluation C _ _ (A ⊗ B) ((Bᘁ : C) ⊗ (Aᘁ : C)) ExactPairing.tensor := by
      rw [coevaluation_comp_rightDualTensorIso]
      rfl
    _ = _ := by
      rw [rightQuantumTrace, closeLeft, tensor_evaluation]
      monoidal

end Canon
