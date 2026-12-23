import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Gluing
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Sides of faces of a triangle gluing

A side of a face, or dart, is directed anticlockwise round its face. Given a set `M` of edges,
the other edges are treated as walls along which the surface is cut: two faces are linked when
they are joined across edges of `M`, a labelling gives the tail of a dart the label of its vertex,
and a height increases as one turns anticlockwise about a vertex, which is possible when all
vertices lie on the boundary.

## Main definitions

* `Port.TriangleGluing.IsHeight`, `IsLabelling`: heights and vertex labellings.
* `Port.TriangleGluing.Linked`: faces joined across edges of `M`.
* `Port.TriangleGluing.HasTwoWalls`: every part of the cut surface has two sides on walls.
-/

namespace Port.TriangleGluing

variable {E F : Type*}

/-- The next side of the same face, anticlockwise. -/
def nextSide (d : F × Fin 3) : F × Fin 3 :=
  (d.1, d.2 + 1)

@[simp] theorem nextSide_fst (d : F × Fin 3) : (nextSide d).1 = d.1 := rfl

@[simp] theorem nextSide_snd (d : F × Fin 3) : (nextSide d).2 = d.2 + 1 := rfl

/-- Going round a face three times returns to the first side. -/
@[simp] theorem nextSide_nextSide_nextSide (d : F × Fin 3) :
    nextSide (nextSide (nextSide d)) = d := by
  simp only [nextSide, add_assoc, show (1 : Fin 3) + (1 + 1) = 0 by decide, add_zero, Prod.mk.eta]

end Port.TriangleGluing
