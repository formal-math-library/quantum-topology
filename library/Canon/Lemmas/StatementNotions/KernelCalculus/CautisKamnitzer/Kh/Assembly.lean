/-
The comparison with Khovanov homology from the comparison with the bracket of the code.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CrossingSigns
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# The comparison with Khovanov homology from that with the bracket of the code

The regrading is `(i, j) ↦ (i - j, -j)`: weights here are the source's with the sign reversed, and
the source's bidegree `(i, j)` is Khovanov's `(i + j, j)`.  Suppose that for every diagram without
ends the part `(i, j)` of the cohomology of its kernel is the homology of the bracket of the code
of its rows in height `i - j + n₋` and degree `-j - n₊ + 2 n₋`, with the numbers `n₊`, `n₋` of
right- and left-handed crossings.  These numbers are those of the code as directed by the diagram,
so this is Khovanov homology of that code; every other diagram of the link has the same.  This
includes independence of the diagram and of the numbering of the components.

## Main results

* `KernelCalculus.CautisKamnitzer.regrading`
-/

open scoped Manifold

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Diagram

/-- The change of gradings `(i, j) ↦ (i - j, -j)`. -/
def regrading : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun p := (p.1 - p.2, -p.2)
  invFun p := (p.1 - p.2, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' a p := Prod.ext (by simp; ring) (by simp)

@[simp]
theorem regrading_apply (i j : ℤ) : regrading (i, j) = (i - j, -j) :=
  rfl

/-- The bracket of the code of a diagram without ends, in the bidegree that the cohomology of
its kernel in bidegree `(i, j)` has to match. -/
@[reducible] def shiftedBracket (D : TangleDiagram [] []) (i j : ℤ) : Type :=
  KhovanovB.bracketHomology ℂ (Sliced.toPD D.toSliced) (i - j + numNegative D)
    (-j - numPositive D + 2 * numNegative D)

end KernelCalculus.CautisKamnitzer
