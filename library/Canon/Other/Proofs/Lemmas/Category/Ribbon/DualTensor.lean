import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Tensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Twists compatible with duality are closed under tensor products

A natural automorphism of the identity that satisfies the balancing equation and is compatible with
duality on two objects is compatible with duality on their tensor product: under the nested
evaluations the mate of a braiding is the braiding of the duals.

## Main statements

* `Canon.braiding_whiskerRight_comp_tensor_evaluation`
* `Canon.twist_rightDual_tensor`
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A strand slides under a pairing from the left. -/
lemma braiding_slide_left {A B Z : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    (β_ Z A).hom ▷ B ⊗≫ A ◁ (β_ Z B).hom ⊗≫ e ▷ Z = 𝟙 _ ⊗≫ Z ◁ e ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ Z (A ⊗ B)).hom ≫ e ▷ Z) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ e ≫ (β_ Z (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by
      rw [braiding_tensorUnit_right]; monoidal

/-- A strand slides under a pairing from the right. -/
lemma braiding_slide_right {A B Z : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    A ◁ (β_ B Z).hom ⊗≫ (β_ A Z).hom ▷ B ⊗≫ Z ◁ e = 𝟙 _ ⊗≫ e ▷ Z ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ ((β_ (A ⊗ B) Z).hom ≫ Z ◁ e) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (e ▷ Z ≫ (β_ (𝟙_ C) Z).hom) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left]
    _ = _ := by
      rw [braiding_tensorUnit_left]; monoidal

/-- Under the nested evaluations of two pairings the mate of a braiding is the braiding of the
duals. -/
theorem braiding_whiskerRight_comp_tensor_evaluation {X Y X' Y' : C} (eX : X' ⊗ X ⟶ 𝟙_ C)
    (eY : Y' ⊗ Y ⟶ 𝟙_ C) :
    (β_ X' Y').hom ▷ (X ⊗ Y) ⊗≫ Y' ◁ eX ▷ Y ⊗≫ eY =
      (X' ⊗ Y') ◁ (β_ X Y).hom ⊗≫ X' ◁ eY ▷ X ⊗≫ eX := by
  have h₁ : (β_ X' Y').hom ▷ X ⊗≫ Y' ◁ eX =
      𝟙 _ ⊗≫ X' ◁ (β_ X Y').inv ⊗≫ eX ▷ Y' ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ X' ◁ ((β_ X Y').inv ≫ (β_ X Y').hom) ⊗≫ (β_ X' Y').hom ▷ X ⊗≫ Y' ◁ eX := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Y').inv ⊗≫
          (X' ◁ (β_ X Y').hom ⊗≫ (β_ X' Y').hom ▷ X ⊗≫ Y' ◁ eX) := by monoidal
      _ = _ := by rw [braiding_slide_right eX]; monoidal
  have h₂ : Y' ◁ (β_ X Y).hom ⊗≫ eY ▷ X =
      𝟙 _ ⊗≫ (β_ X Y').inv ▷ Y ⊗≫ X ◁ eY ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ ((β_ X Y').inv ≫ (β_ X Y').hom) ▷ Y ⊗≫ Y' ◁ (β_ X Y).hom ⊗≫ eY ▷ X := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ X Y').inv ▷ Y ⊗≫
          ((β_ X Y').hom ▷ Y ⊗≫ Y' ◁ (β_ X Y).hom ⊗≫ eY ▷ X) := by monoidal
      _ = _ := by rw [braiding_slide_left eY]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ ((β_ X' Y').hom ▷ X ⊗≫ Y' ◁ eX) ▷ Y ⊗≫ eY := by monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Y').inv ▷ Y ⊗≫ (eX ▷ (Y' ⊗ Y) ≫ 𝟙_ C ◁ eY) ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (𝟙 (Y' ⊗ X ⊗ Y) ⊗≫ (β_ X Y').inv ▷ Y ⊗≫ X ◁ eY ⊗≫ 𝟙 (𝟙_ C ⊗ X)) ⊗≫ eX := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← h₂]; monoidal

variable [RightRigidCategory C]

/-- A natural automorphism with the balancing equation that is compatible with duality on two
objects is so on their tensor product. -/
theorem twist_rightDual_tensor (θ : ∀ X : C, X ≅ X)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (θ Y).hom = (θ X).hom ≫ f)
    (hten : ∀ X Y : C, (θ (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((θ X).hom ⊗ₘ (θ Y).hom))
    {X Y : C} (hX : (θ Xᘁ).hom = (θ X).homᘁ) (hY : (θ Yᘁ).hom = (θ Y).homᘁ) :
    (θ (X ⊗ Y)ᘁ).hom = (θ (X ⊗ Y)).homᘁ := by
  -- the twists of both factors may be moved from one side of the braidings to the other
  have hswap : ∀ A B : C,
      (β_ A B).hom ≫ (β_ B A).hom ≫ ((θ A).hom ⊗ₘ (θ B).hom) =
        ((θ A).hom ⊗ₘ (θ B).hom) ≫ (β_ A B).hom ≫ (β_ B A).hom := fun A B => by
    rw [← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc]
  have hev : ∀ A B : C, (rightDualTensorIso A B).hom ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (Bᘁ : C) ◁ ε_ A Aᘁ ▷ B ⊗≫ ε_ B Bᘁ) = ε_ (A ⊗ B) (A ⊗ B)ᘁ := fun A B => by
    rw [← rightDualTensorIso_hom_comp_evaluation A B, tensor_evaluation]
  have hbraid : ∀ A B : C, (β_ (Aᘁ : C) (Bᘁ : C)).hom ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (Bᘁ : C) ◁ ε_ A Aᘁ ▷ B ⊗≫ ε_ B Bᘁ) =
        ((Aᘁ : C) ⊗ (Bᘁ : C)) ◁ (β_ A B).hom ≫
          (𝟙 _ ⊗≫ (Aᘁ : C) ◁ ε_ B Bᘁ ▷ A ⊗≫ ε_ A Aᘁ) := fun A B => by
    have h := braiding_whiskerRight_comp_tensor_evaluation (ε_ A Aᘁ) (ε_ B Bᘁ)
    calc
      _ = (β_ (Aᘁ : C) (Bᘁ : C)).hom ▷ (A ⊗ B) ⊗≫ (Bᘁ : C) ◁ ε_ A Aᘁ ▷ B ⊗≫ ε_ B Bᘁ := by
        monoidal
      _ = _ := by rw [h]; monoidal
  -- the mates of the twists of the factors
  have hmate : (((θ Y).homᘁ : (Yᘁ : C) ⟶ Yᘁ) ⊗ₘ ((θ X).homᘁ : (Xᘁ : C) ⟶ Xᘁ)) ▷ (X ⊗ Y) ≫
      (𝟙 _ ⊗≫ (Yᘁ : C) ◁ ε_ X Xᘁ ▷ Y ⊗≫ ε_ Y Yᘁ) =
      ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ ((θ X).hom ⊗ₘ (θ Y).hom) ≫
        (𝟙 _ ⊗≫ (Yᘁ : C) ◁ ε_ X Xᘁ ▷ Y ⊗≫ ε_ Y Yᘁ) := by
    have h := congrArg (fun m => m ▷ (X ⊗ Y) ≫ (𝟙 _ ⊗≫ (Yᘁ : C) ◁ ε_ X Xᘁ ▷ Y ⊗≫ ε_ Y Yᘁ))
      (rightAdjointMate_tensor (θ X).hom (θ Y).hom)
    simp only [comp_whiskerRight, Category.assoc] at h
    rw [hev, rightAdjointMate_comp_evaluation, ← hev, whisker_exchange_assoc] at h
    exact ((cancel_epi ((rightDualTensorIso X Y).hom ▷ (X ⊗ Y))).1 h).symm
  apply hom_rightDual_ext (X := X ⊗ Y)
  rw [rightAdjointMate_comp_evaluation, ← hev, ← comp_whiskerRight_assoc, ← hnat,
    comp_whiskerRight_assoc, whisker_exchange_assoc]
  congr 1
  rw [hten, hten, hY, hX, hswap X Y]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hmate, ← whisker_exchange_assoc, ← whisker_exchange_assoc, hbraid,
    ← whisker_exchange_assoc, hbraid]

end Canon
