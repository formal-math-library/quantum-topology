import Canon.Lemmas.Port.Notions.Category.Frobenius.Basic
import Canon.Lemmas.Port.Notions.TQFT.BordismCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.Lemmas.Port.Notions.TQFT.Circle
import Canon.Lemmas.Port.Notions.Manifold.Morse
import Canon.Lemmas.Port.Notions.TQFT.Bordism

/-!
# The Frobenius algebra of a two-dimensional theory

A two-dimensional theory gives the space of the circle four maps, by the pair of pants in its two
directions and the disc in its two directions.

## Main definitions

* `Port.Bord.circle`: the circle as an object of `Bord 1`.
* `Port.TQFT.IsInducedFrobenius Z A φ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Port

/-- The circle as an object of the bordism category.
-/
@[reducible]
def Bord.circle : Bord 1 := ⟨TQFT.circle⟩

end Port
