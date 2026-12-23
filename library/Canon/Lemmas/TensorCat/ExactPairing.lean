import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings: uniqueness of the coevaluation, and duals of the unit object

Two exact pairings of the same pair of objects with the same evaluation have the same
coevaluation. Any dual of the unit object, on either side, is isomorphic to the unit object,
and the evaluation and coevaluation of such a pairing are isomorphisms.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two exact pairings of the same two objects with the same evaluation have the same
coevaluation. -/
theorem coevaluation_eq_of_evaluation_eq {A B : C} (p p' : ExactPairing A B)
    (h : @ExactPairing.evaluation _ _ _ A B p = @ExactPairing.evaluation _ _ _ A B p') :
    @ExactPairing.coevaluation _ _ _ A B p = @ExactPairing.coevaluation _ _ _ A B p' := by
  have z := @ExactPairing.coevaluation_evaluation'' C _ _ A B p'
  have z' := @ExactPairing.evaluation_coevaluation'' C _ _ A B p
  rw [h] at z'
  generalize @ExactPairing.coevaluation _ _ _ A B p = η at *
  generalize @ExactPairing.coevaluation _ _ _ A B p' = η' at *
  generalize @ExactPairing.evaluation _ _ _ A B p' = ε at *
  calc
    η = η ⊗≫ A ◁ (B ◁ η' ⊗≫ ε ▷ B) ⊗≫ 𝟙 _ := by rw [z]; monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (A ⊗ B) ◁ η') ⊗≫ A ◁ ε ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η' ≫ η ▷ (A ⊗ B)) ⊗≫ A ◁ ε ▷ B ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = η' ⊗≫ (η ▷ A ⊗≫ A ◁ ε) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = η' := by rw [z']; monoidal

/-- A right dual of the unit object is isomorphic to the unit object. -/
def unitRightDualIso (Y : C) [ExactPairing (𝟙_ C) Y] : Y ≅ 𝟙_ C where
  hom := (ρ_ Y).inv ≫ ε_ (𝟙_ C) Y
  inv := η_ (𝟙_ C) Y ≫ (λ_ Y).hom
  hom_inv_id := by
    calc
      _ = 𝟙 _ ⊗≫ (ε_ (𝟙_ C) Y ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ (𝟙_ C) Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((Y ⊗ 𝟙_ C) ◁ η_ (𝟙_ C) Y ≫ ε_ (𝟙_ C) Y ▷ (𝟙_ C ⊗ Y)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (Y ◁ η_ (𝟙_ C) Y ⊗≫ ε_ (𝟙_ C) Y ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 Y := by rw [coevaluation_evaluation'']; monoidal
  inv_hom_id := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ (𝟙_ C) Y ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ (𝟙_ C) Y) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 (𝟙_ C) := by rw [evaluation_coevaluation]; monoidal

theorem isIso_evaluation_unit_left (Y : C) [ExactPairing (𝟙_ C) Y] : IsIso (ε_ (𝟙_ C) Y) := by
  have : ε_ (𝟙_ C) Y = (ρ_ Y).hom ≫ (unitRightDualIso Y).hom := by simp [unitRightDualIso]
  rw [this]
  infer_instance

/-- A left dual of the unit object is isomorphic to the unit object. -/
def unitLeftDualIso (Y : C) [ExactPairing Y (𝟙_ C)] : Y ≅ 𝟙_ C where
  hom := (λ_ Y).inv ≫ ε_ Y (𝟙_ C)
  inv := η_ Y (𝟙_ C) ≫ (ρ_ Y).hom
  hom_inv_id := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ε_ Y (𝟙_ C) ≫ η_ Y (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ Y (𝟙_ C) ▷ (𝟙_ C ⊗ Y) ≫ (Y ⊗ 𝟙_ C) ◁ ε_ Y (𝟙_ C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η_ Y (𝟙_ C) ▷ Y ⊗≫ Y ◁ ε_ Y (𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 Y := by rw [evaluation_coevaluation'']; monoidal
  inv_hom_id := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Y (𝟙_ C) ≫ (α_ _ _ _).inv ≫ ε_ Y (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 (𝟙_ C) := by rw [coevaluation_evaluation]; monoidal

theorem isIso_coevaluation_unit_right (Y : C) [ExactPairing Y (𝟙_ C)] :
    IsIso (η_ Y (𝟙_ C)) := by
  have : η_ Y (𝟙_ C) = (unitLeftDualIso Y).inv ≫ (ρ_ Y).inv := by simp [unitLeftDualIso]
  rw [this]
  infer_instance

end ExactPairing

end CategoryTheory
