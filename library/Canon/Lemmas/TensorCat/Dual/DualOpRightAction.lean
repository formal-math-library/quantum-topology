/-
The opposite of a bimodule category over right rigid monoidal categories, twisted by right
duals.
-/
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The opposite of a bimodule category, twisted by right duals

Let `A` and `B` be right rigid monoidal categories and `M` a category with a left action of
`A` and a right action of `B`. The opposite category `Mᵒᵖ` carries a right action of `A` and a
left action of `B`, by the right duals:
`op m ⊙ᵣ a = op (aᘁ ⊙ₗ m)` and `b ⊙ₗ op m = op (m ⊙ᵣ bᘁ)`.

These are the mirrors of the actions `TensorCat.dualOpRightAction` and
`TensorCat.dualOpLeftAction`, which use the left duals; the primes in the names stand for the
other side of the duals.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section Actions

attribute [local instance] endofunctorMonoidalCategory

variable (A B M : Type u) [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A]
  [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] [Category.{v} M]

/-- The right action of a right rigid monoidal category `A` on the opposite of a category `M`
on which `A` acts on the left: `op m ⊙ᵣ a = op (aᘁ ⊙ₗ m)`. The prime distinguishes it from
`TensorCat.dualOpRightAction`, which uses the left duals. -/
@[reducible]
def dualOpRightAction' [MonoidalLeftAction A M] : MonoidalRightAction A Mᵒᵖ :=
  letI := rightDualMonoidal A
  letI := MonoidalLeftAction.oppositeLeftAction (C := A) (D := M)
  letI := MonoidalRightAction.monoidalOppositeRightAction (C := Aᵒᵖ) (D := Mᵒᵖ)
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (rightDualFunctor A ⋙ MonoidalRightAction.curriedAction (Aᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

/-- The left action of a right rigid monoidal category `B` on the opposite of a category `M`
on which `B` acts on the right: `b ⊙ₗ op m = op (m ⊙ᵣ bᘁ)`. The prime distinguishes it from
`TensorCat.dualOpLeftAction`, which uses the left duals. -/
@[reducible]
def dualOpLeftAction' [MonoidalRightAction B M] : MonoidalLeftAction B Mᵒᵖ :=
  letI := rightDualMonoidal B
  letI := MonoidalRightAction.oppositeRightAction (C := B) (D := M)
  letI := MonoidalLeftAction.monoidalOppositeLeftAction (C := Bᵒᵖ) (D := Mᵒᵖ)
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (rightDualFunctor B ⋙ MonoidalLeftAction.curriedActionMop (Bᵒᵖ)ᴹᵒᵖ Mᵒᵖ)

end Actions

end TensorCat
