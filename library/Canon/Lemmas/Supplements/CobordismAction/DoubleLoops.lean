import Canon.CobordismProgram.Realisation
import Canon.Lemmas.HigherCat.PointedSpaces
import Canon.Lemmas.Supplements.CobordismAction.BoxShapes

/-!
# The double loops of a pointed space

The double loops of a pointed space can be composed in two directions.  Grids of them form a 3-uple
simplicial space that is constant in the third direction up to equivalence: a grid is a map out of
the product of three simplices that is the base point wherever one of the first two directions is
constant.

## Main definition

* `Supplements.doubleLoops`: the double loops of a pointed space.
-/

open CategoryTheory CobordismProgram HigherCat

noncomputable section

namespace Supplements

/-- The *double loops* of a pointed space: the maps out of the product of the simplices of a
multi-index that are the base point where one of the first two directions is constant. -/
def doubleLoops : PointedSpace ⥤ NUpleSimplicialSpace.{0} 3 :=
  pointedMaps (Functor.whiskerRight loopedCell.ι
    ((Functor.whiskeringLeft _ _ (Type)).obj (diagonalIndex 3).op) :)

end Supplements

end
