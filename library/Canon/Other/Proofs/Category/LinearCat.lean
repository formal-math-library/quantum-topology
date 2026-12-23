import Mathlib.CategoryTheory.Linear.Basic

/-!
# Bundled linear categories

A category linear over a ring, bundled with its structures, for constructions whose value is a
linear category.

## Main definitions

* `Canon.LinearCat`: a type with a category structure that is preadditive and linear over a ring.
-/

open CategoryTheory

namespace Canon

universe v u w

set_option linter.checkUnivs false in
/-- A category that is linear over `k`, bundled with its structures: the spaces of morphisms are
`k`-modules and composition is `k`-bilinear.


-/
structure LinearCat (k : Type w) [CommRing k] where
  /-- The type of objects. -/
  carrier : Type u
  /-- The category structure. -/
  [category : Category.{v} carrier]
  /-- The additive structure on the spaces of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- The scalars, acting compatibly with composition. -/
  [linear : Linear k carrier]

instance {k : Type w} [CommRing k] : CoeSort (LinearCat.{v, u} k) (Type u) :=
  ⟨LinearCat.carrier⟩

end Canon
