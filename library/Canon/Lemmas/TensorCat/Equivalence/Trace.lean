/-
Traces with respect to a two-sided dual under a monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.Trace

/-!
# Traces under a monoidal functor

A monoidal functor carries a two-sided dual of an object to a two-sided dual of its image
(`CategoryTheory.Functor.Monoidal.mapExactPairing`), and the traces with respect to the image
pairings are the images of the traces, between the unit comparisons of the functor
(`CategoryTheory.Functor.Monoidal.rightTrace_map`,
`CategoryTheory.Functor.Monoidal.leftTrace_map`).
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries the right trace with respect to a two-sided dual to the right
trace with respect to the image pairings, between the unit comparisons of the functor. -/
theorem rightTrace_map (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (f : X ⟶ X) :
    @Pivotal.rightTrace D _ _ (F.obj X) (F.obj X') (mapExactPairing F X X')
      (mapExactPairing F X' X) (F.map f) = ε F ≫ F.map (Pivotal.rightTrace X X' f) ≫ η F := by
  let := mapExactPairing F X X'
  let := mapExactPairing F X' X
  unfold Pivotal.rightTrace
  change (ε F ≫ F.map (η_ X X') ≫ δ F X X') ≫ F.map f ▷ F.obj X' ≫
    μ F X X' ≫ F.map (ε_ X' X) ≫ η F = _
  simp only [Category.assoc, Functor.map_comp]
  rw [δ_natural_left_assoc, δ_μ_assoc]

/-- A monoidal functor carries the left trace with respect to a two-sided dual to the left
trace with respect to the image pairings, between the unit comparisons of the functor. -/
theorem leftTrace_map (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (f : X ⟶ X) :
    @Pivotal.leftTrace D _ _ (F.obj X) (F.obj X') (mapExactPairing F X X')
      (mapExactPairing F X' X) (F.map f) = ε F ≫ F.map (Pivotal.leftTrace X X' f) ≫ η F := by
  let := mapExactPairing F X X'
  let := mapExactPairing F X' X
  unfold Pivotal.leftTrace
  change (ε F ≫ F.map (η_ X' X) ≫ δ F X' X) ≫ F.obj X' ◁ F.map f ≫
    μ F X' X ≫ F.map (ε_ X X') ≫ η F = _
  simp only [Category.assoc, Functor.map_comp]
  rw [δ_natural_right_assoc, δ_μ_assoc]

end CategoryTheory.Functor.Monoidal
