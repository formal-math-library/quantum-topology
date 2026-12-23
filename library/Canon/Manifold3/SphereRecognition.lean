/-
Finite simplicial complexes given by lists of tetrahedra.
-/
import Canon.TopManifold.Closed
import Canon.Triangulation.Basic

/-!
# Lists of tetrahedra

An input of the 3-sphere recognition problem is a number `n` together with a finite list of
4-element sets of labels among `1, …, n`.  These are the tetrahedra; the complex consists of them
and their faces, so its vertices are the labels that occur.

## Main definitions

* `Manifold3.IsTetrahedronList c`: every listed tetrahedron consists of four distinct labels
  among `1, …, n`.
* `Manifold3.tetrahedraSpace c`: the realisation of the complex that `c` encodes.
* `Manifold3.IsTriangulatedClosedManifold c`: `c` is an encoding whose realisation is a closed
  topological 3-manifold.
-/

open AbstractSimplicialComplex

namespace Manifold3

/-- The pair `c = (n, L)` has the form of an input: every member of the list `L` lists four
distinct labels among `1, …, n`. -/
def IsTetrahedronList (c : ℕ × List (List ℕ)) : Prop :=
  ∀ l ∈ c.2, l.length = 4 ∧ l.Nodup ∧ ∀ v ∈ l, 1 ≤ v ∧ v ≤ c.1

/-- The realisation of the complex given by the number `n = c.1` of labels and the list `c.2` of
tetrahedra: the union of the closed faces of the standard simplex on the labels `0, …, n` that
the listed tetrahedra span.  A label that occurs in no tetrahedron contributes no point.

See more: standard textbooks
Convention: the realisation is the standard one in `ℝ^(n+1)`, coordinate 0 being unused when the labels lie in `1, …, n`; order and repetition in the lists are immaterial. -/
def tetrahedraSpace (c : ℕ × List (List ℕ)) : Set (Fin (c.1 + 1) → ℝ) :=
  ⋃ l ∈ c.2, closedFace (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l)

/-- The pair `c` encodes a triangulated closed 3-manifold: its tetrahedra are 4-element sets of
labels among `1, …, c.1` and the realisation is a compact 3-manifold without boundary.  Neither
connectedness nor orientability is asked.

See more: scharlemann-thin-position p.35
Convention: manifolds are topological; the empty list encodes the empty manifold. -/
def IsTriangulatedClosedManifold (c : ℕ × List (List ℕ)) : Prop :=
  IsTetrahedronList c ∧ TopManifold.IsClosedManifold 3 (tetrahedraSpace c)

end Manifold3
