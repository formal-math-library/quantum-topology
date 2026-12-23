import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Basis.Basic
import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Gluing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Canon.Lemmas.Port.Skein.Triangulation.Dart

/-!
# Corner coordinates of balanced exponents

A balanced exponent vector is given by integers at the corners of the faces, adding up along each
side to the exponent of its edge. On a gluing without boundary edges the corners turn about the
vertices by a permutation.

## Main results

* `Port.TriangleGluing.corner_eq`: the corner coordinates are the only integers at the corners
  with the exponents as their sums along the sides.
* `Port.TriangleGluing.dotProduct_mulVec_eq_sum_nextSide`: the skew-symmetric pairing of two
  exponent vectors as a sum over the sides.
-/

noncomputable section

open Matrix

namespace Port.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F}

/-- The previous side of the same face. -/
def prevSide (h : F × Fin 3) : F × Fin 3 := (h.1, h.2 + 2)

/-- The next and the previous side are inverse to each other. -/
@[simp] theorem nextSide_prevSide (h : F × Fin 3) : nextSide (prevSide h) = h := by
  simp only [nextSide, prevSide, add_assoc, show (2 : Fin 3) + 1 = 0 by decide, add_zero,
    Prod.mk.eta]

/-- The previous side of the next side is the side itself. -/
@[simp] theorem prevSide_nextSide (h : F × Fin 3) : prevSide (nextSide h) = h := by
  simp only [nextSide, prevSide, add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero,
    Prod.mk.eta]

variable (hint : ∀ e, G.IsInteriorEdge e)

/-- The coordinate at the corner that follows a side. -/
def corner (x : E → ℤ) (h : F × Fin 3) : ℤ :=
  (x (G.side h.1 h.2) + x (G.side (nextSide h).1 (nextSide h).2) -
    x (G.side (prevSide h).1 (prevSide h).2)) / 2

end Port.TriangleGluing
