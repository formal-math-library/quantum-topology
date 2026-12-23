/-
Mates of morphisms with respect to arbitrary exact pairings, and the condition that the
two mates of a morphism between objects with two-sided duals agree.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Mates for arbitrary exact pairings

Mathlib defines adjoint mates only for the chosen duals of `HasRightDual` / `HasLeftDual`.
Here the dual objects are explicit, so that an object `X'` may serve as a dual of `X` on both
sides: `ExactPairing X X'` (coevaluation `𝟙 ⟶ X ⊗ X'`, evaluation `X' ⊗ X ⟶ 𝟙`) and
`ExactPairing X' X` (coevaluation `𝟙 ⟶ X' ⊗ X`, evaluation `X ⊗ X' ⟶ 𝟙`).

A morphism `f : X ⟶ Y` between objects with such two-sided duals has two mates `Y' ⟶ X'`;
`Pivotal.MatesAgree` says that they coincide. In a pivotal category (two-sided duals chosen
for all objects, as in Turaev–Virelizier) this holds for every morphism.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate `Y' ⟶ X'` of `f : X ⟶ Y` built from the pairings `(X, X')` and `(Y, Y')`
(coevaluation of `X`, evaluation of `Y`). For Mathlib's chosen right duals this is
`rightAdjointMate`. -/
def rightMate (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) : Y' ⟶ X' :=
  (ρ_ Y').inv ≫ Y' ◁ η_ X X' ≫ Y' ◁ f ▷ X' ≫ (α_ Y' Y X').inv ≫ ε_ Y Y' ▷ X' ≫ (λ_ X').hom

/-- The mate `Y' ⟶ X'` of `f : X ⟶ Y` built from the pairings `(X', X)` and `(Y', Y)`
(coevaluation `𝟙 ⟶ X' ⊗ X`, evaluation `Y ⊗ Y' ⟶ 𝟙`). -/
def leftMate (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y] (f : X ⟶ Y) : Y' ⟶ X' :=
  (λ_ Y').inv ≫ η_ X' X ▷ Y' ≫ (X' ◁ f) ▷ Y' ≫ (α_ X' Y Y').hom ≫ X' ◁ ε_ Y' Y ≫ (ρ_ X').hom

/-- The two mates of `f : X ⟶ Y`, with respect to two-sided duals `X'` of `X` and `Y'` of `Y`,
coincide. -/
def MatesAgree (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
    [ExactPairing Y' Y] (f : X ⟶ Y) : Prop :=
  rightMate X X' Y Y' f = leftMate X X' Y Y' f

section

variable (X X' Y Y' : C)

/-- Sliding `f` through the coevaluation `𝟙 ⟶ X ⊗ X'` turns it into its right mate. -/
theorem coevaluation_rightMate [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) :
    η_ Y Y' ≫ Y ◁ rightMate X X' Y Y' f = η_ X X' ≫ f ▷ X' := by
  dsimp only [rightMate]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y Y' ▷ 𝟙_ C ≫ (Y ⊗ Y') ◁ η_ X X') ⊗≫ Y ◁ Y' ◁ f ▷ X' ⊗≫
          Y ◁ ε_ Y Y' ▷ X' ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ X X' ⊗≫ (η_ Y Y' ▷ (X ⊗ X') ≫ (Y ⊗ Y') ◁ f ▷ X') ⊗≫ Y ◁ ε_ Y Y' ▷ X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = η_ X X' ⊗≫ f ▷ X' ⊗≫ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ▷ X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Sliding `f` through the evaluation `Y' ⊗ Y ⟶ 𝟙` turns it into its right mate. -/
theorem rightMate_evaluation [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) :
    rightMate X X' Y Y' f ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' := by
  dsimp only [rightMate]
  calc
    _ = 𝟙 _ ⊗≫ Y' ◁ η_ X X' ▷ X ⊗≫ Y' ◁ f ▷ X' ▷ X ⊗≫
          (ε_ Y Y' ▷ (X' ⊗ X) ≫ 𝟙_ C ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ η_ X X' ▷ X ⊗≫ Y' ◁ (f ▷ (X' ⊗ X) ≫ Y ◁ ε_ X X') ⊗≫ ε_ Y Y' := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ Y' ◁ f ⊗≫ ε_ Y Y' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Sliding `f` through the coevaluation `𝟙 ⟶ X' ⊗ X` turns it into its left mate. -/
theorem coevaluation_leftMate [ExactPairing X' X] [ExactPairing Y' Y] (f : X ⟶ Y) :
    η_ Y' Y ≫ leftMate X X' Y Y' f ▷ Y = η_ X' X ≫ X' ◁ f := by
  dsimp only [leftMate]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ Y' Y ≫ η_ X' X ▷ (Y' ⊗ Y)) ⊗≫ (X' ◁ f) ▷ Y' ▷ Y ⊗≫
          X' ◁ ε_ Y' Y ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ X' X ⊗≫ ((X' ⊗ X) ◁ η_ Y' Y ≫ (X' ◁ f) ▷ (Y' ⊗ Y)) ⊗≫ X' ◁ ε_ Y' Y ▷ Y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = η_ X' X ⊗≫ X' ◁ f ⊗≫ X' ◁ (Y ◁ η_ Y' Y ⊗≫ ε_ Y' Y ▷ Y) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Sliding `f` through the evaluation `Y ⊗ Y' ⟶ 𝟙` turns it into its left mate. -/
theorem leftMate_evaluation [ExactPairing X' X] [ExactPairing Y' Y] (f : X ⟶ Y) :
    X ◁ leftMate X X' Y Y' f ≫ ε_ X' X = f ▷ Y' ≫ ε_ Y' Y := by
  dsimp only [leftMate]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ X' X ▷ Y' ⊗≫ X ◁ X' ◁ f ▷ Y' ⊗≫
          ((X ⊗ X') ◁ ε_ Y' Y ≫ ε_ X' X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ X' X ▷ Y' ⊗≫ ((X ⊗ X') ◁ f ≫ ε_ X' X ▷ Y) ▷ Y' ⊗≫ ε_ Y' Y := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ X' X ⊗≫ ε_ X' X ▷ X) ▷ Y' ⊗≫ f ▷ Y' ⊗≫ ε_ Y' Y := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end

end Pivotal
