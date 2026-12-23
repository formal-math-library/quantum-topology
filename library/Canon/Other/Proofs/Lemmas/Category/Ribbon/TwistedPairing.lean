import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Lemmas.Category.ExactPairing
import Canon.Other.Proofs.Lemmas.Category.Ribbon.DualTensor

/-!
# Pairings twisted by the braiding and the twist

In a ribbon category a pairing `e : B ⊗ A ⟶ 𝟙_ C` gives one of the opposite order,
`twist ▷ B ≫ braiding ≫ e`. The construction is natural for mates, and the curls made of a
pairing and its twisted partner are the twist.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.RibbonCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable [RightRigidCategory C] [RibbonCategory C]

/-- A pairing, twisted and braided into the opposite order. -/
abbrev twistedPairing {A B : C} (e : B ⊗ A ⟶ 𝟙_ C) : A ⊗ B ⟶ 𝟙_ C :=
  (twist A).hom ▷ B ≫ (β_ A B).hom ≫ e

/-- Twisting is natural for mates. -/
lemma twistedPairing_naturality {A A' B B' : C} (f : A ⟶ A') (g : B' ⟶ B)
    {e : B ⊗ A ⟶ 𝟙_ C} {e' : B' ⊗ A' ⟶ 𝟙_ C} (h : g ▷ A ≫ e = B' ◁ f ≫ e') :
    f ▷ B' ≫ twistedPairing e' = A ◁ g ≫ twistedPairing e := by
  unfold twistedPairing
  rw [← comp_whiskerRight_assoc, twist_naturality, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← h,
    ← BraidedCategory.braiding_naturality_right_assoc, whisker_exchange_assoc]

/-- A curl to the right made of a pairing and its twisted partner is the twist. -/
lemma curl_right (A B : C) [ExactPairing A B] :
    𝟙 _ ⊗≫ A ◁ η_ A B ⊗≫ (β_ A A).hom ▷ B ⊗≫ A ◁ twistedPairing (ε_ A B) ⊗≫ 𝟙 _ =
      (twist A).hom := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ η_ A B ⊗≫
          ((β_ A A).hom ≫ A ◁ (twist A).hom) ▷ B ⊗≫
          A ◁ ((β_ A B).hom ≫ ε_ A B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ A B ≫ (twist A).hom ▷ (A ⊗ B)) ⊗≫
          (β_ A A).hom ▷ B ⊗≫ A ◁ (β_ A B).hom ⊗≫ A ◁ ε_ A B ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (twist A).hom ⊗≫ (A ◁ η_ A B ≫ (β_ A (A ⊗ B)).hom) ⊗≫
          A ◁ ε_ A B ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (twist A).hom ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

/-- A curl to the left made of a pairing and its twisted partner is the twist. -/
lemma curl_left (A B : C) [ExactPairing A B] :
    𝟙 _ ⊗≫ (η_ A B ≫ (β_ A B).hom ≫ B ◁ (twist A).hom) ▷ A ⊗≫ B ◁ (β_ A A).hom ⊗≫
      ε_ A B ▷ A ⊗≫ 𝟙 _ = (twist A).hom := by
  calc
    _ = 𝟙 _ ⊗≫ η_ A B ▷ A ⊗≫ (β_ A B).hom ▷ A ⊗≫
          B ◁ ((twist A).hom ▷ A ≫ (β_ A A).hom) ⊗≫ ε_ A B ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ A B ▷ A ⊗≫ ((β_ A B).hom ▷ A ⊗≫ B ◁ (β_ A A).hom) ⊗≫
          ((B ⊗ A) ◁ (twist A).hom ≫ ε_ A B ▷ A) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ η_ A B ▷ A ⊗≫ ((β_ A B).hom ▷ A ⊗≫ B ◁ (β_ A A).hom ⊗≫ ε_ A B ▷ A) ⊗≫
          (twist A).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ⊗≫ (twist A).hom ⊗≫ 𝟙 _ := by
      rw [braiding_slide_left]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

/-- A negative curl to the right made of a pairing and its oppositely twisted partner is the
inverse twist. -/
lemma curl_right_inv (A B : C) [ExactPairing A B] :
    𝟙 _ ⊗≫ A ◁ η_ A B ⊗≫ (β_ A A).inv ▷ B ⊗≫
      A ◁ ((twist A).inv ▷ B ≫ (β_ B A).inv ≫ ε_ A B) ⊗≫ 𝟙 _ = (twist A).inv := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ η_ A B ⊗≫ ((β_ A A).inv ≫ A ◁ (twist A).inv) ▷ B ⊗≫
          A ◁ ((β_ B A).inv ≫ ε_ A B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ A B ≫ (twist A).inv ▷ (A ⊗ B)) ⊗≫
          (β_ A A).inv ▷ B ⊗≫ A ◁ (β_ B A).inv ⊗≫ A ◁ ε_ A B ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (twist A).inv ⊗≫ (A ◁ η_ A B ≫ (β_ (A ⊗ B) A).inv) ⊗≫
          A ◁ ε_ A B ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (twist A).inv ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

/-- A negative curl to the left made of a pairing and its oppositely twisted partner is the
inverse twist. -/
lemma curl_left_inv (A B : C) [ExactPairing A B] :
    𝟙 _ ⊗≫ (η_ A B ≫ (β_ B A).inv ≫ B ◁ (twist A).inv) ▷ A ⊗≫ B ◁ (β_ A A).inv ⊗≫
      ε_ A B ▷ A ⊗≫ 𝟙 _ = (twist A).inv := by
  have slide : (β_ B A).inv ▷ A ⊗≫ B ◁ (β_ A A).inv ⊗≫ ε_ A B ▷ A =
      𝟙 _ ⊗≫ A ◁ ε_ A B ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ ((β_ (B ⊗ A) A).inv ≫ ε_ A B ▷ A) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ ε_ A B ≫ (β_ (𝟙_ C) A).inv) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_inv_naturality_right]
      _ = _ := by
        rw [braiding_inv_tensorUnit_left]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ η_ A B ▷ A ⊗≫ (β_ B A).inv ▷ A ⊗≫
          B ◁ ((twist A).inv ▷ A ≫ (β_ A A).inv) ⊗≫ ε_ A B ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ A B ▷ A ⊗≫ ((β_ B A).inv ▷ A ⊗≫ B ◁ (β_ A A).inv) ⊗≫
          ((B ⊗ A) ◁ (twist A).inv ≫ ε_ A B ▷ A) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ η_ A B ▷ A ⊗≫ ((β_ B A).inv ▷ A ⊗≫ B ◁ (β_ A A).inv ⊗≫ ε_ A B ▷ A) ⊗≫
          (twist A).inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ A B ▷ A ⊗≫ A ◁ ε_ A B) ⊗≫ (twist A).inv ⊗≫ 𝟙 _ := by
      rw [slide]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

end Canon.RibbonCategory
