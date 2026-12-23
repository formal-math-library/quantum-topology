import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The traces of a pivotal category, closed by the dual of the coevaluation

Barrett and Westbury close the two traces of an endomorphism of a strict pivotal category with the
dual of the coevaluation `𝟙 ⟶ X ⊗ Xᘁ`, the library with the evaluation `Xᘁ ⊗ X ⟶ 𝟙`.  The two
agree: the dual of the coevaluation of `X`, read through the identification of the dual of a tensor
product with the product of the duals, is the evaluation of `Xᘁ`.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of the coevaluation of `X` is the evaluation of `Xᘁ`, up to the identification of
`(X ⊗ Xᘁ)ᘁ` with `Xᘁᘁ ⊗ Xᘁ`. -/
theorem rightDualTensorIso_inv_comp_coevaluation_rightAdjointMate (X : C) :
    (rightDualTensorIso X (Xᘁ : C)).inv ≫ (η_ X (Xᘁ : C))ᘁ = ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  have h1 : (η_ X (Xᘁ : C))ᘁ = (ρ_ _).inv ≫ _ ◁ η_ X (Xᘁ : C) ≫ ε_ (X ⊗ (Xᘁ : C)) _ := by
    rw [← rightAdjointMate_comp_evaluation]
    exact ((Iso.inv_comp_eq _).2 (rightUnitor_naturality _)).symm
  have h2 : (rightDualTensorIso X (Xᘁ : C)).inv ▷ (X ⊗ (Xᘁ : C)) ≫ ε_ (X ⊗ (Xᘁ : C)) _ =
      nestEval (ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) (ε_ X (Xᘁ : C)) := by
    rw [← rightDualTensorIso_comp_nestEval, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  rw [h1, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h2]
  dsimp only [nestEval]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ExactPairing.coevaluation_evaluation_assoc]
  simp

variable [PivotalCategoryB C] {X : C}

/-- The right trace as Barrett and Westbury define it: the coevaluation of `X`, then `f ⊗ 1`, then
the dual of the coevaluation of `X`, where `X ⊗ Xᘁ` is identified with its own dual. -/
theorem rightTrace_eq_comp_coevaluation_dual (f : X ⟶ X) :
    rightTrace f = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ (pivotalIso X).hom ▷ (Xᘁ : C) ≫
      (rightDualTensorIso X (Xᘁ : C)).inv ≫ (η_ X (Xᘁ : C))ᘁ := by
  rw [rightDualTensorIso_inv_comp_coevaluation_rightAdjointMate, ← comp_whiskerRight_assoc]
  rfl

/-- The left trace as Barrett and Westbury define it: the coevaluation of `Xᘁ`, then `1 ⊗ f`, then
the dual of the coevaluation of `Xᘁ`, where `Xᘁᘁ` is identified with `X`, and `Xᘁ ⊗ X` with the dual
of `Xᘁ ⊗ Xᘁᘁ`. -/
theorem leftTrace_eq_comp_coevaluation_dual (f : X ⟶ X) :
    leftTrace f = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv ≫ (Xᘁ : C) ◁ f ≫
      ((pivotalIso (Xᘁ : C)).hom ⊗ₘ (pivotalIso X).hom) ≫
        (rightDualTensorIso (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))ᘁ := by
  rw [rightDualTensorIso_inv_comp_coevaluation_rightAdjointMate, MonoidalCategory.tensorHom_def,
    Category.assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    pivotalIso_rightDual_hom_comp, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp_assoc]
  rfl

end CategoryTheory.PivotalCategoryB
