import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Blocks
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueMap

/-!
# The value of a zigzag

The regrouping of three strands, closed by a cup on the first two below, a cap on the last two
above and one outer arc, as a series of chord diagrams on the circle.

## Main definitions

* `Canon.FiniteType.zigzagValue`: this series.
-/

noncomputable section

namespace Canon.FiniteType

open StrandBlocks

/-- The loop of a zigzag: up the third strand, down the second, up the first. -/
def zigzagLoop : StrandLoop 3 where
  strands := [2, 1, 0]
  nodup := by decide
  mem := by decide
  isUp := ![true, false, true]

variable {R : Type*} [CommRing R]

/-- The series of a zigzag: the regrouping glued along its loop. -/
def zigzagValue (Φ : FreeSeries R (Fin 2)) : UnframedCircleSeries R :=
  zigzagLoop.glueSeries (assoc {0} {1} {2} Φ)

end Canon.FiniteType
