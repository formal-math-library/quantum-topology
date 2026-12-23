import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Lemmas on exact pairings

A morphism into the second object of an exact pairing is determined by its composite with the
evaluation, and the comparison of two duals commutes with the evaluations.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into the second object of an exact pairing is determined by its evaluation. -/
lemma whiskerRight_comp_evaluation_injective {X Y Z : C} [ExactPairing X Y] {g h : Z ⟶ Y}
    (w : g ▷ X ≫ ε_ X Y = h ▷ X ≫ ε_ X Y) : g = h := by
  have key (f : Z ⟶ Y) : f = 𝟙 _ ⊗≫ Z ◁ η_ X Y ⊗≫ (f ▷ X ≫ ε_ X Y) ▷ Y ⊗≫ 𝟙 _ :=
    Eq.symm <| calc
      _ = 𝟙 _ ⊗≫ (Z ◁ η_ X Y ≫ f ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ f ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  rw [key g, key h, w]

/-- The comparison of two duals commutes with the two evaluations. -/
lemma rightDualIso_hom_whiskerRight_comp_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ ε_ X Y₂ = ε_ X Y₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
  exact this

end Canon
