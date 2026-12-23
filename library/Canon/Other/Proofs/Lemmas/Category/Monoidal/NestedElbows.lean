import Canon.Other.Proofs.Lemmas.Category.Monoidal.Elbows
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Two nested elbows

Four equal letters may be removed nested: the two inner ones and then the outer ones. By the
braiding this is removing two pairs separately behind an exchange, and by the zigzag equations a
pair inserted behind two letters and removed nested is one elbow.

## Main definitions

* `MonoidalElbows.nested`, `MonoidalElbows.unnest`.

## Main results

* `MonoidalElbows.nested_eq`, `MonoidalElbows.evaluation_tensor`,
  `MonoidalElbows.IsZigzag.inserted_nested`.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}

/-- The two inner letters are removed and then the outer ones. -/
def nested (e : A ⊗ A ⟶ 𝟙_ C) : (A ⊗ A) ⊗ (A ⊗ A) ⟶ 𝟙_ C :=
  (α_ A A (A ⊗ A)).hom ≫ A ◁ (α_ A A A).inv ≫ A ◁ e ▷ A ≫ A ◁ (λ_ A).hom ≫ e

/-- The last of four letters is moved behind the first. -/
def unnest (A : C) : (A ⊗ A) ⊗ (A ⊗ A) ≅ (A ⊗ A) ⊗ (A ⊗ A) :=
  α_ A A (A ⊗ A) ≪≫ whiskerLeftIso A ((α_ A A A).symm ≪≫ β_ (A ⊗ A) A) ≪≫ (α_ A A (A ⊗ A)).symm

/-- Nested elbows are separate ones behind the exchange. -/
theorem nested_eq (e : A ⊗ A ⟶ 𝟙_ C) :
    nested e = (unnest A).hom ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
  have h : e ▷ A ≫ (λ_ A).hom = (β_ (A ⊗ A) A).hom ≫ A ◁ e ≫ (ρ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc]
    simp [braiding_tensorUnit_left]
  rw [nested, unnest, ← whiskerLeft_comp_assoc A (e ▷ A), h, tensorHom_def']
  simp [unitors_equal]

omit [SymmetricCategory C] in
/-- The evaluation of the tensor square of a self-dual object is the nested removal. -/
theorem evaluation_tensor [ExactPairing A A] :
    (ExactPairing.tensor (X₁ := A) (X₂ := A) (Y₁ := A) (Y₂ := A)).evaluation' =
      nested (ε_ A A) := by
  change 𝟙 _ ⊗≫ A ◁ (ε_ A A ▷ A) ⊗≫ ε_ A A = _
  rw [nested]
  monoidal

/-- An elbow behind two letters, inserted and then removed nested, is the elbow. -/
theorem IsZigzag.inserted_nested {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A} (h : IsZigzag e c)
    (hc : c ≫ (β_ A A).hom = c) : (A ⊗ A) ◁ c ≫ nested e = (ρ_ (A ⊗ A)).hom ≫ e := by
  calc (A ⊗ A) ◁ c ≫ nested e
      = 𝟙 _ ⊗≫ A ◁ ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A A).hom) ≫ (α_ A A A).inv ≫ e ▷ A ≫
          (λ_ A).hom) ⊗≫ e := by rw [hc, nested]; monoidal
    _ = _ := by rw [h.fst]; monoidal

/-- Removing nested after a turn of the second pair is removing the pairs separately. -/
theorem IsZigzag.turned_nested {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A} (h : IsZigzag e c)
    (hc : c ≫ (β_ A A).hom = c) :
    (A ⊗ A) ◁ (e ≫ c) ≫ nested e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
  rw [whiskerLeft_comp_assoc, h.inserted_nested hc, tensorHom_def']
  simp [unitors_equal]

end Canon.MonoidalElbows
