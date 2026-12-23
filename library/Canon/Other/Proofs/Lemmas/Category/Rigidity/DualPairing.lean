import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Morphisms into and out of duals are determined by their pairings
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms into a right dual are equal if they pair equally with the object. -/
theorem hom_rightDual_ext {Z X Y : C} [ExactPairing X Y] {f g : Z ⟶ Y}
    (h : f ▷ X ≫ ε_ X Y = g ▷ X ≫ ε_ X Y) : f = g := by
  have key : ∀ φ : Z ⟶ Y, φ = 𝟙 _ ⊗≫ Z ◁ η_ X Y ⊗≫ (φ ▷ X ≫ ε_ X Y) ▷ Y ⊗≫ 𝟙 _ := by
    intro φ
    calc φ = φ ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by
          rw [coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (φ ▷ (𝟙_ C) ≫ Y ◁ η_ X Y) ⊗≫ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [key f, key g, h]

variable {X Y : C}

/-- The comparison of two right duals respects the evaluations. -/
theorem rightDualIso_hom_comp_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation C _ _ X Y₂ p₂ =
      @ExactPairing.evaluation C _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simpa [rightDualIso] using this

end Canon
