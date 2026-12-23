import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Braidings and evaluations

A braiding of duals, followed by the evaluations, is the braiding of the objects themselves
followed by the evaluations; so for a balanced family compatibility with duals passes to tensor
products.
-/

open CategoryTheory MonoidalCategory ExactPairing BraidedCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A crossing with a dual slides off the evaluation. -/
lemma braiding_evaluation_slide {X X' : C} [ExactPairing X X'] (Z : C) :
    (β_ X' Z).hom ▷ X ⊗≫ Z ◁ ε_ X X' =
      𝟙 _ ⊗≫ X' ◁ (β_ X Z).inv ⊗≫ ε_ X X' ▷ Z ⊗≫ 𝟙 _ := by
  have n := BraidedCategory.braiding_naturality_left (ε_ X X') Z
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
  calc
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Z).inv ⊗≫ (X' ◁ (β_ X Z).hom ⊗≫ (β_ X' Z).hom ▷ X ⊗≫
        Z ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ X' ◁ ((β_ X Z).inv ≫ (β_ X Z).hom) ⊗≫ (β_ X' Z).hom ▷ X ⊗≫
            Z ◁ ε_ X X' := by
          simp [monoidalComp]
        _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Z).inv ⊗≫ (ε_ X X' ▷ Z ≫ ((λ_ Z).hom ≫ (ρ_ Z).inv)) ⊗≫ 𝟙 _ := by
      rw [n]; monoidal
    _ = _ := by monoidal

/-- An inverse crossing with a dual slides off the evaluation. -/
lemma braiding_inv_evaluation_slide {Y Y' : C} [ExactPairing Y Y'] (X : C) :
    (β_ X Y').inv ▷ Y ≫ (α_ X Y' Y).hom ≫ X ◁ ε_ Y Y' =
      𝟙 _ ⊗≫ Y' ◁ (β_ X Y).hom ⊗≫ ε_ Y Y' ▷ X ⊗≫ 𝟙 _ := by
  have n := BraidedCategory.braiding_naturality_right X (ε_ Y Y')
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
  calc
    _ = 𝟙 _ ⊗≫ (β_ X Y').inv ▷ Y ⊗≫ (X ◁ ε_ Y Y' ≫ ((ρ_ X).hom ≫ (λ_ X).inv)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X Y').inv ≫ (β_ X Y').hom) ▷ Y ⊗≫ Y' ◁ (β_ X Y).hom ⊗≫
        ε_ Y Y' ▷ X ⊗≫ 𝟙 _ := by
      rw [n]; monoidal
    _ = _ := by
      rw [Iso.inv_hom_id]; monoidal

/-- The braiding of two duals is the mate of the braiding, read through the evaluations. -/
lemma braiding_comp_evaluation {X Y X' Y' : C} [ExactPairing X X'] [ExactPairing Y Y'] :
    (β_ X' Y').hom ▷ (X ⊗ Y) ⊗≫ Y' ◁ ε_ X X' ▷ Y ⊗≫ ε_ Y Y' =
      (X' ⊗ Y') ◁ (β_ X Y).hom ⊗≫ X' ◁ ε_ Y Y' ▷ X ⊗≫ ε_ X X' := by
  have b : (β_ X Y').inv ▷ Y ⊗≫ X ◁ ε_ Y Y' =
      𝟙 _ ⊗≫ Y' ◁ (β_ X Y).hom ⊗≫ ε_ Y Y' ▷ X ⊗≫ 𝟙 _ := by
    rw [← braiding_inv_evaluation_slide]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ ((β_ X' Y').hom ▷ X ⊗≫ Y' ◁ ε_ X X') ▷ Y ⊗≫ ε_ Y Y' := by monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ (β_ X Y').inv ▷ Y ⊗≫ (ε_ X X' ▷ (Y' ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
      rw [braiding_evaluation_slide]; monoidal
    _ = 𝟙 _ ⊗≫ X' ◁ ((β_ X Y').inv ▷ Y ⊗≫ X ◁ ε_ Y Y') ⊗≫ ε_ X X' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [b]; monoidal

/-- For a natural family satisfying the balancing equation, compatibility with duals passes to
tensor products. -/
lemma rightDual_tensor_of_balanced [RightRigidCategory C] (θ : ∀ X : C, X ⟶ X)
    (θ_naturality : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f)
    (θ_tensor : ∀ X Y : C, θ (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y))
    {X Y : C} (hX : θ Xᘁ = (θ X)ᘁ) (hY : θ Yᘁ = (θ Y)ᘁ) :
    θ (X ⊗ Y)ᘁ = (θ (X ⊗ Y))ᘁ := by
  apply whiskerRight_comp_evaluation_injective (X := X ⊗ Y)
  rw [rightAdjointMate_comp_evaluation]
  have eX : θ Xᘁ ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ θ X ≫ ε_ X Xᘁ := by
    rw [hX, rightAdjointMate_comp_evaluation]
  have eY : θ Yᘁ ▷ Y ≫ ε_ Y Yᘁ = Yᘁ ◁ θ Y ≫ ε_ Y Yᘁ := by
    rw [hY, rightAdjointMate_comp_evaluation]
  set εT : (HasRightDual.rightDual Y ⊗ HasRightDual.rightDual X) ⊗ (X ⊗ Y) ⟶ 𝟙_ C :=
    𝟙 _ ⊗≫ Yᘁ ◁ (ε_ X Xᘁ ▷ Y) ⊗≫ ε_ Y Yᘁ with hεT
  have hε : ε_ (X ⊗ Y) (X ⊗ Y)ᘁ = (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ εT :=
    (rightDualIso_hom_whiskerRight_comp_evaluation HasRightDual.exact ExactPairing.tensor).symm
  have twists : (θ Yᘁ ⊗ₘ θ Xᘁ) ▷ (X ⊗ Y) ≫ εT =
      (Yᘁ ⊗ Xᘁ) ◁ (θ X ⊗ₘ θ Y) ≫ εT := by
    calc
      _ = 𝟙 _ ⊗≫ (θ (HasRightDual.rightDual Y) ▷ ((HasRightDual.rightDual X ⊗ X) ⊗ Y) ≫
        HasRightDual.rightDual Y ◁ (θ (HasRightDual.rightDual X) ▷ X ≫ ε_ X Xᘁ) ▷ Y)
          ⊗≫ ε_ Y Yᘁ := by
        rw [hεT, tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ HasRightDual.rightDual Y ◁ (HasRightDual.rightDual X ◁ θ X ≫ ε_ X Xᘁ) ▷ Y ⊗≫
          (θ (HasRightDual.rightDual Y) ▷ Y ≫ ε_ Y Yᘁ) := by
        rw [← whisker_exchange, eX]; monoidal
      _ = 𝟙 _ ⊗≫ HasRightDual.rightDual Y ◁ HasRightDual.rightDual X ◁ θ X ▷ Y ⊗≫
          HasRightDual.rightDual Y ◁ ((ε_ X Xᘁ ▷ Y) ≫ 𝟙_ _ ◁ θ Y)
          ⊗≫ ε_ Y Yᘁ := by
        rw [eY]; monoidal
      _ = _ := by
        rw [← whisker_exchange, hεT, tensorHom_def]; monoidal
  have swap : ((β_ Yᘁ Xᘁ).hom ≫ (β_ Xᘁ Yᘁ).hom) ▷ (X ⊗ Y) ≫ εT =
      (Yᘁ ⊗ Xᘁ) ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ εT := by
    calc
      _ = (β_ Yᘁ Xᘁ).hom ▷ (X ⊗ Y) ≫
          ((β_ Xᘁ Yᘁ).hom ▷ (X ⊗ Y) ⊗≫ HasRightDual.rightDual Y ◁ ε_ X Xᘁ ▷ Y ⊗≫ ε_ Y Yᘁ) := by
        rw [hεT]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ Yᘁ Xᘁ).hom ▷ (X ⊗ Y) ≫ (HasRightDual.rightDual X ⊗
        HasRightDual.rightDual Y) ◁ (β_ X Y).hom) ⊗≫
          HasRightDual.rightDual X ◁ ε_ Y Yᘁ ▷ X ⊗≫ ε_ X Xᘁ := by
        rw [braiding_comp_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ (HasRightDual.rightDual Y ⊗ HasRightDual.rightDual X) ◁ (β_ X Y).hom ⊗≫
          ((β_ Yᘁ Xᘁ).hom ▷ (Y ⊗ X) ⊗≫ HasRightDual.rightDual X ◁ ε_ Y Yᘁ ▷ X ⊗≫ ε_ X Xᘁ) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [braiding_comp_evaluation, hεT]; monoidal
  rw [hε, ← comp_whiskerRight_assoc, ← θ_naturality, comp_whiskerRight_assoc,
    whisker_exchange_assoc]
  congr 1
  rw [θ_tensor, θ_tensor, ← Category.assoc (β_ Yᘁ Xᘁ).hom,
    ← Category.assoc (β_ X Y).hom, comp_whiskerRight_assoc, twists, ← whisker_exchange_assoc,
    swap]
  have natural : (θ X ⊗ₘ θ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (θ X ⊗ₘ θ Y) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, natural]

end Canon
