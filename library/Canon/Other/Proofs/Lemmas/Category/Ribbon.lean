import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Lemmas on the Drinfeld morphism and on twists

The Drinfeld morphism is a natural isomorphism whose value at a tensor product differs from the
tensor product of its values by the double braiding, and the twist of the unit is the identity.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The Drinfeld morphism compares `X`, a right dual of `Xᘁ` by the braiding, with `Xᘁᘁ`. -/
lemma drinfeldMorphism_eq (X : C) :
    drinfeldMorphism X =
      (rightDualIso (BraidedCategory.exactPairing_swap X Xᘁ)
        (HasRightDual.exact : ExactPairing Xᘁ (Xᘁ)ᘁ)).hom := by
  let := BraidedCategory.exactPairing_swap X Xᘁ
  change _ = (ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ X ◁ 𝟙 Xᘁ ▷ (Xᘁ)ᘁ ≫ (α_ _ _ _).inv ≫
    ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ▷ (Xᘁ)ᘁ ≫ (λ_ _).hom
  simp [drinfeldMorphism]

instance isIso_drinfeldMorphism (X : C) : IsIso (drinfeldMorphism X) := by
  rw [drinfeldMorphism_eq]; infer_instance

@[reassoc]
lemma drinfeldMorphism_whiskerRight_comp_evaluation (X : C) :
    drinfeldMorphism X ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ⊗≫ (((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ▷ ((Xᘁ)ᘁ ⊗ Xᘁ) ≫
        𝟙_ C ◁ ε_ Xᘁ (Xᘁ)ᘁ) ⊗≫ 𝟙 _ := by
      rw [drinfeldMorphism]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ⊗≫ Xᘁ ◁ ε_ Xᘁ (Xᘁ)ᘁ) ⊗≫
        ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

@[reassoc]
lemma drinfeldMorphism_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ drinfeldMorphism Y = drinfeldMorphism X ≫ (fᘁ)ᘁ := by
  apply whiskerRight_comp_evaluation_injective (X := Yᘁ)
  simp only [comp_whiskerRight, Category.assoc, drinfeldMorphism_whiskerRight_comp_evaluation,
    rightAdjointMate_comp_evaluation]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← rightAdjointMate_comp_evaluation,
    ← BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
    drinfeldMorphism_whiskerRight_comp_evaluation]

/-- The behaviour of the Drinfeld morphism on a tensor product, after evaluation. -/
lemma drinfeldMorphism_tensor_evaluation (X Y : C) :
    (drinfeldMorphism X ⊗ₘ drinfeldMorphism Y) ▷ (Yᘁ ⊗ Xᘁ) ≫
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) =
    ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ (Yᘁ ⊗ Xᘁ) ≫ (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
      ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
  set eX := (β_ X Xᘁ).hom ≫ ε_ X Xᘁ with heX
  set eY := (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ with heY
  have lhs : (drinfeldMorphism X ⊗ₘ drinfeldMorphism Y) ▷ (Yᘁ ⊗ Xᘁ) ≫
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) = 𝟙 _ ⊗≫ X ◁ eY ▷ Xᘁ ⊗≫ eX := by
    rw [ExactPairing.tensor_evaluation, heX, heY,
      ← drinfeldMorphism_whiskerRight_comp_evaluation X,
      ← drinfeldMorphism_whiskerRight_comp_evaluation Y, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (drinfeldMorphism X ▷ (Y ⊗ Yᘁ ⊗ Xᘁ) ≫ (Xᘁ)ᘁ ◁
            ((drinfeldMorphism Y ▷ (Yᘁ ⊗ Xᘁ)) ⊗≫ ε_ Yᘁ (Yᘁ)ᘁ ▷ Xᘁ)) ⊗≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        monoidal
      _ = _ := by
        rw [← whisker_exchange]; monoidal
  have slide {A B Z : C} (e : A ⊗ B ⟶ 𝟙_ C) :
      (β_ Z A).hom ▷ B ⊗≫ A ◁ (β_ Z B).hom ⊗≫ e ▷ Z = 𝟙 _ ⊗≫ Z ◁ e ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ ((β_ Z (A ⊗ B)).hom ≫ e ▷ Z) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ (Z ◁ e ≫ (β_ Z (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
      _ = _ := by
        rw [braiding_tensorUnit_right]; monoidal
  rw [lhs, ExactPairing.tensor_evaluation, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom X Y Xᘁ]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ▷ Yᘁ ▷ Xᘁ) ⊗≫
          ((β_ Y X).hom ▷ Yᘁ ≫ (β_ (X ⊗ Y) Yᘁ).hom) ▷ Xᘁ ⊗≫
          Yᘁ ◁ X ◁ (β_ Y Xᘁ).hom ⊗≫ Yᘁ ◁ eX ▷ Y ⊗≫ ε_ Y Yᘁ := by
      rw [heX]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ▷ Yᘁ ▷ Xᘁ) ⊗≫ (β_ (Y ⊗ X) Yᘁ).hom ▷ Xᘁ ⊗≫
          Yᘁ ◁ ((β_ Y X).hom ▷ Xᘁ ⊗≫ X ◁ (β_ Y Xᘁ).hom ⊗≫ eX ▷ Y) ⊗≫ ε_ Y Yᘁ := by
      rw [BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ▷ Yᘁ ▷ Xᘁ) ⊗≫ Y ◁ (β_ X Yᘁ).hom ▷ Xᘁ ⊗≫
          (β_ Y Yᘁ).hom ▷ (X ⊗ Xᘁ) ⊗≫ ((Yᘁ ⊗ Y) ◁ eX ≫ ε_ Y Yᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [slide eX, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ▷ Yᘁ ⊗≫ Y ◁ (β_ X Yᘁ).hom ⊗≫ eY ▷ X) ▷ Xᘁ ⊗≫ eX := by
      rw [whisker_exchange, heY]; monoidal
    _ = _ := by
      rw [slide eY]; monoidal

/-- On a tensor product the Drinfeld morphism changes by the double braiding. -/
lemma drinfeldMorphism_tensor (X Y : C) :
    drinfeldMorphism X ⊗ₘ drinfeldMorphism Y =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ drinfeldMorphism (X ⊗ Y) ≫
        (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom := by
  apply whiskerRight_comp_evaluation_injective (X := Yᘁ ⊗ Xᘁ)
  have inv_eval : (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ =
      ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) :=
    rightDualIso_hom_whiskerRight_comp_evaluation ExactPairing.tensor HasRightDual.exact
  have hom_eval : (rightDualTensorIso Yᘁ Xᘁ).hom ▷ (Yᘁ ⊗ Xᘁ) ≫
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) = ε_ (Yᘁ ⊗ Xᘁ) (Yᘁ ⊗ Xᘁ)ᘁ :=
    rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor
  rw [drinfeldMorphism_tensor_evaluation, ← inv_eval,
    ← BraidedCategory.braiding_naturality_right_assoc,
    ← drinfeldMorphism_whiskerRight_comp_evaluation]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hom_eval, rightAdjointMate_comp_evaluation]
  simp only [← whisker_exchange_assoc]

namespace RibbonCategory

variable [RibbonCategory C]

/-- The twist of the tensor unit is the identity. -/
lemma twist_tensorUnit : twist (𝟙_ C) = Iso.refl _ := by
  ext
  have h := twist_tensor (𝟙_ C) (𝟙_ C)
  have n := twist_naturality (λ_ (𝟙_ C)).hom
  rw [h] at n
  have e : (twist (𝟙_ C)).hom = (twist (𝟙_ C)).hom ≫ (twist (𝟙_ C)).hom := by
    simpa [tensorHom_def, ← unitors_equal, ← unitors_inv_equal] using n
  exact ((cancel_epi (twist (𝟙_ C)).hom).1 (e.symm.trans (Category.comp_id _).symm))

end RibbonCategory

end Canon
