import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Monoids as monoid objects of the category of types

A monoid `A` is a monoid object of the cartesian monoidal category of types, with unit the map
`PUnit → A` of value `1` and multiplication `(a, b) ↦ a * b`.  This file names that structure and
evaluates its unit and its multiplication, for use in examples.
-/

namespace CategoryTheory

universe u

open MonoidalCategory MonObj

/-- The monoid object structure of a monoid in the cartesian monoidal category of types. -/
@[instance_reducible]
noncomputable def typeMonObj (A : Type u) [Monoid A] : MonObj A :=
  (MonTypeEquivalenceMon.inverse.obj (MonCat.of A)).mon

/-- The unit of the monoid object of a monoid is the map of value `1`. -/
theorem typeMonObj_one (A : Type u) [Monoid A] :
    (typeMonObj A).one = ↾fun _ => (1 : A) :=
  rfl

/-- The multiplication of the monoid object of a monoid is `(a, b) ↦ a * b`. -/
theorem typeMonObj_mul (A : Type u) [Monoid A] :
    (typeMonObj A).mul = ↾fun p : A × A => p.1 * p.2 :=
  rfl

end CategoryTheory
