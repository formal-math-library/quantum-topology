/-
The clauses of one-cusped triangulations, flattenings and complete shapes.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# One cusp, flattenings and complete shapes

A one-cusped triangulation is oriented and ideal, has one class of vertices and as many edges as
tetrahedra; a combinatorial flattening is given by its sums in the tetrahedra, around the edges and
along the loop; complete shapes are non-degenerate shapes of an oriented ideal triangulation at
which all cusp loops have holonomy one.

## Main results

* `SpineCalculus.isOrientedIdeal_of_isOneCusped`,
  `SpineCalculus.exists_eqvGen_of_isOneCusped`, `SpineCalculus.card_edge_of_isOneCusped`:
  what one cusp gives.
* `SpineCalculus.isOneCusped_of_eqvGen`: one class of vertices with that count gives one cusp.
* `SpineCalculus.isCombinatorialFlattening_of_sums`: the sums give a flattening.
* `SpineCalculus.sum_eq_one_of_flattening`, `SpineCalculus.edgeSum_eq_two_of_flattening`: the sums
  of a flattening.
* `SpineCalculus.shape_ne_of_isCompleteShape`, `SpineCalculus.holonomy_eq_one_of_isCompleteShape`:
  what complete shapes give.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A one-cusped triangulation is oriented and ideal. -/
theorem isOrientedIdeal_of_isOneCusped (h : T.IsOneCusped) : T.IsOrientedIdeal :=
  h.1

/-- A one-cusped triangulation has as many edges as tetrahedra. -/
theorem card_edge_of_isOneCusped (h : T.IsOneCusped) :
    Fintype.card T.Edge = Fintype.card T.Tet :=
  h.2.2.1

/-- All vertices of a one-cusped triangulation are glued to one of them. -/
theorem exists_eqvGen_of_isOneCusped (h : T.IsOneCusped) :
    ∃ x, ∀ y, Relation.EqvGen T.VertexStep x y :=
  h.2.1

/-- An oriented ideal triangulation with one class of vertices and as many edges as tetrahedra is
one-cusped. -/
theorem isOneCusped_of_eqvGen (hT : T.IsOrientedIdeal) {x : T.Tet × Fin 4}
    (hx : ∀ y, Relation.EqvGen T.VertexStep x y)
    (hcard : Fintype.card T.Edge = Fintype.card T.Tet) : T.IsOneCusped :=
  ⟨hT, ⟨x, hx⟩, hcard, hT.not_hasReversedEdge⟩

/-- The sums of a combinatorial flattening. -/
theorem isCombinatorialFlattening_of_sums (hT : T.IsOrientedIdeal) {L : T.CuspLoop}
    {f : T.Tet → Fin 3 → ℤ} (htet : ∀ t, ∑ j, f t j = 1)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2)
    (hloop : ∑ t, ∑ j, L.cornerCount t j * f t j = 0) : T.IsCombinatorialFlattening L f :=
  ⟨hT, htet, hedge, hloop⟩

variable {z : T.Tet → ℂ}

/-- Complete shapes live on ideal triangulations. -/
theorem isOrientedIdeal_of_isCompleteShape (hz : T.IsCompleteShape z) : T.IsOrientedIdeal :=
  hz.1

/-- Complete shapes are non-degenerate. -/
theorem shape_ne_of_isCompleteShape (hz : T.IsCompleteShape z) (t : T.Tet) :
    z t ≠ 0 ∧ z t ≠ 1 :=
  hz.2.1 t

/-- At complete shapes every cusp loop has holonomy one. -/
theorem holonomy_eq_one_of_isCompleteShape (hz : T.IsCompleteShape z) (L : T.CuspLoop) :
    L.holonomy z = 1 :=
  hz.2.2.2 L

variable {L : T.CuspLoop} {f : T.Tet → Fin 3 → ℤ}

/-- A flattening sums to one in each tetrahedron. -/
theorem sum_eq_one_of_flattening (hf : T.IsCombinatorialFlattening L f) (t : T.Tet) :
    ∑ j, f t j = 1 :=
  hf.2.1 t

/-- A flattening sums to two around each edge. -/
theorem edgeSum_eq_two_of_flattening (hf : T.IsCombinatorialFlattening L f) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2 :=
  hf.2.2.1 e

end SpineCalculus

end
