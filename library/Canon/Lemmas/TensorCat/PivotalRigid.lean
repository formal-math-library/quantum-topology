import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# A pivotal category is rigid

A pivotal category is a right rigid monoidal category with a monoidal isomorphism from the
identity functor to the double right dual.  That isomorphism makes the right dual `Xᘁ` a left
dual of `X` as well (`CategoryTheory.PivotalCategoryB.leftDualPairing`), so the category has left
duals: `CategoryTheory.PivotalCategoryB.rigidCategory` is the rigid structure whose right duals
are the given ones and whose left duals are the right duals with these pairings.  It carries
results stated for rigid pivotal categories to a category given with right duals only.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.PivotalCategoryB

/-- The rigid structure of a pivotal category: the right duals are the given ones, and the left
dual of `X` is `Xᘁ`, with the pairing `PivotalCategoryB.leftDualPairing` that the pivotal
structure gives. -/
@[reducible]
def rigidCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] : RigidCategory C :=
  { toRightRigidCategory := ‹RightRigidCategory C›
    toLeftRigidCategory :=
      { leftDual := fun X => { leftDual := (Xᘁ : C), exact := leftDualPairing X } } }

end CategoryTheory.PivotalCategoryB
