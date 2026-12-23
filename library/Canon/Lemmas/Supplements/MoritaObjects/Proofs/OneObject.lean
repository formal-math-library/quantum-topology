import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories

/-!
# Rigid braided categories with one object

## Main definition

* `Supplements.hasOneObject`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace Supplements

/-- The rigid braided categories with one object, up to isomorphism. -/
def hasOneObject : ObjectProperty RigidBraided := fun C =>
  Subsingleton (SSet.π₀ (C.diagram.obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])))

end Supplements
