/-
The value of a functor as a definition.
-/
import Mathlib.CategoryTheory.Functor.Basic

/-!
# The value of a functor as a definition

`Functor.obj` is a projection: two values that differ in the spelling of the functor or of the
object are compared by evaluating both, which takes seconds for functors between derived categories.
The definition `functorValue` is compared argument by argument.

## Main definitions

* `KernelCalculus.StatementNotions.functorValue`: the value `F.obj X`.

## Main results

* `KernelCalculus.StatementNotions.functorValue_eq`: it is the value.
* `KernelCalculus.StatementNotions.obj_eq_of_functorValue_eq`: the equality of two values.
-/

open CategoryTheory

namespace KernelCalculus.StatementNotions

variable {C D : Type*} [Category* C] [Category* D]

/-- The value `F.obj X`. -/
def functorValue (F : C ⥤ D) (X : C) : D := F.obj X

/-- It is the value. -/
theorem functorValue_eq (F : C ⥤ D) (X : C) : functorValue F X = F.obj X := rfl

/-- Two values are equal if their definitions are. -/
theorem obj_eq_of_functorValue_eq {F G : C ⥤ D} {X Y : C}
    (h : functorValue F X = functorValue G Y) :
    F.obj X = G.obj Y := h

end KernelCalculus.StatementNotions
