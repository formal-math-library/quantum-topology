import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftDiscs

/-!
# The underlying arrows of inert lifts

An inert lift over a partial grid `Y` has an underlying arrow to `Y` and an underlying pointed map,
over the same partial grid.

## Main definitions

* `Canon.PartialGrid.liftUnder`, `Canon.PartialGrid.liftPointed`
-/

open CategoryTheory Opposite

namespace Canon.PartialGrid

variable {n : ℕ} (m : SegalGamma) (Y : PartialGrid n)

/-- The arrow to `Y` of a lift, in the opposite category. -/
noncomputable def liftUnder : (InertLift m Y)ᵒᵖ ⥤ Under (op Y) where
  obj w := Under.mk w.unop.obj.right.hom.op
  map u := Under.homMk u.unop.hom.right.left.op (congrArg Quiver.Hom.op (Over.w u.unop.hom.right))

/-- The pointed map of a lift. -/
noncomputable def liftPointed : (InertLift m Y)ᵒᵖ ⥤ PointedMaps n m :=
  ((isInertLift m Y).ι ⋙ StructuredArrow.pre m (Over.forget Y) (occupied n)).op

end Canon.PartialGrid
