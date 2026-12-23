/-
The opposite of a bimodule category over left rigid monoidal categories, twisted by left duals.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The dual opposite of a bimodule category

Let `A` and `B` be left rigid monoidal categories and `M` a category with a left action of `A`
and a right action of `B`. The opposite category `Mᵒᵖ` carries a right action of `A` and a
left action of `B`, by the left duals:
`op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)` and `b ⊙ₗ op m = op (m ⊙ᵣ ᘁb)`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Actions

attribute [local instance] endofunctorMonoidalCategory

variable (A B M : Type u) [Category.{v} A] [MonoidalCategory A] [LeftRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] [Category.{v} M]

/-- The right action of a left rigid monoidal category `A` on the opposite of a category `M`
on which `A` acts on the left: `op m ⊙ᵣ a = op (ᘁa ⊙ₗ m)`. -/
@[reducible]
def dualOpRightAction [MonoidalLeftAction A M] : MonoidalRightAction A Mᵒᵖ :=
  letI := leftDualMonoidal A
  letI := MonoidalLeftAction.oppositeLeftAction (C := A) (D := M)
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := Aᵒᵖ) (D := Mᵒᵖ)
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (leftDualFunctor A ⋙ MonoidalRightAction.curriedAction (Aᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

/-- The left action of a left rigid monoidal category `B` on the opposite of a category `M`
on which `B` acts on the right: `b ⊙ₗ op m = op (m ⊙ᵣ ᘁb)`. -/
@[reducible]
def dualOpLeftAction [MonoidalRightAction B M] : MonoidalLeftAction B Mᵒᵖ :=
  letI := leftDualMonoidal B
  letI := MonoidalRightAction.oppositeRightAction (C := B) (D := M)
  letI := MonoidalLeftAction.monoidalOppositeLeftAction (C := Bᵒᵖ) (D := Mᵒᵖ)
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (leftDualFunctor B ⋙ MonoidalLeftAction.curriedActionMop (Bᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

end Actions

end TensorCat
