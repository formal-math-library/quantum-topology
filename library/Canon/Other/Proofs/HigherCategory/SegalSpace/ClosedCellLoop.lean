import Canon.Other.Proofs.HigherCategory.SegalSpace.ClosedCell
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation

/-!
# Closed cells as objects of the loops at the unit

A closed `n`-cell of an `n`-uple Gamma space, read in the extension by a further direction, gives
a point of the iterated homotopy fibre at the unit, and so an object of the `n`-fold loops.

## Main definitions

* `Canon.GammaSpace.IsClosedCell`, `Canon.GammaSpace.IsLoopOfClosedCell`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

namespace MultiSimplex

/-- The first `n` indices of the index of `n`-fold loops are all `[1]`. -/
theorem firstIndices_innerIncl_ones (j : MultiSimplex 1) :
    (firstIndices n).obj ((innerIncl fun _ : Fin n ↦ ⦋1⦌).obj j) = ones n := by
  funext i
  dsimp [innerIncl, firstIndices, Functor.pi']
  erw [Fin.addCases_left]
  rfl

end MultiSimplex

namespace GammaSpace

/-- An `n`-cell is closed: every face of it is a unit.


-/
def IsClosedCell (A : GammaSpace.{u} n) (c : (A.obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌) :
    Prop :=
  c ∈ A.closedCells.obj (op ⦋0⦌)

/-- The closed `n`-cell `c` determines the object `b` of the `n`-fold loops at the unit, as a
closed manifold determines a morphism from the empty one to itself and so an element of the
`n`-fold loops of bordisms: a path through cells with boundary at the unit moves `c` to `b`.


-/
def IsLoopOfClosedCell (A : GammaSpace.{u} n)
    (e : (A.extend.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    (c : (A.obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌)
    (b : (symmetricMonoidalLoops (k := n) (n := 1) A.extend e).Object) : Prop :=
  ∃ H, IsLoopAlong (k := n) (n := 1) (InjectiveReplacement.unit A.extend) e
      (((A.level 1).map (eqToHom
        (MultiSimplex.firstIndices_innerIncl_ones fun _ ↦ ⦋0⦌)).op).app (op ⦋0⦌) c) b H

end GammaSpace

end Canon
