/-
Normal surfaces in a triangulated space, after Hass–Lagarias–Pippenger, Section 5.
-/
import Canon.Triangulation.Basic
import Canon.Manifold3.ProperSurface
import Canon.NormalSurface.Cone
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Set.Card

/-!
# Normal surfaces

Let `T` be a triangulation of a space `X`.  Its tetrahedra are the faces of `T.complex` with four
vertices.  A normal surface of `T` is a properly embedded compact surface that meets every
tetrahedron in finitely many elementary discs: curvilinear triangles cutting off one vertex, and
curvilinear quadrilaterals separating two vertices from the other two.

An elementary disc is described here through a flat model.  In the closed tetrahedron spanned by
`s`, with barycentric coordinates `x`, a linear form `∑ c i * x i` that is negative at the
vertices on one side and positive at the others vanishes on a flat triangle or quadrilateral
whose corners lie inside the edges that join the two sides.  An elementary disc is the image of
such a flat piece under a homeomorphism of the closed tetrahedron onto itself that maps each
closed face onto itself.

Everything is said in the topological category.  The source works in the piecewise linear one; up
to isotopies that preserve every simplex both have the same normal surfaces.

## Main definitions

* `TriangulationB.IsElementaryDisc T s k δ`: `δ` is an elementary disc of type `k` in the
  tetrahedron `s`.
* `TriangulationB.IsNormalSurface T S`: `S` is a normal surface of `T`.
* `TriangulationB.normalCoord T S`: the normal coordinates of `S`.
-/

open AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- `δ` is an elementary disc of type `k` in the tetrahedron `s` of the triangulation `T`: there
are a continuous injective map `φ` of the closed tetrahedron into itself that maps every closed
face onto itself, and coefficients `c`, negative at the vertices on the marked side of type `k`
and positive at the other vertices of `s`, such that `δ` is the image in `X` of the set of the
`φ x`, for `x` in the closed tetrahedron with `∑ c i * x i = 0`.  For `k < 4` this is a
curvilinear triangle around the vertex of rank `k`, for `k ≥ 4` a curvilinear quadrilateral; its
corners lie inside the edges of `s` that join the two sides, one on each.

The disc may be curved in any way, as `φ` need not be piecewise linear.  The source works in the
piecewise linear category: its elementary discs are the piecewise linear ones among these, and an
isotopy that preserves every simplex carries each elementary disc to a flat one.

See more: hass-lagarias-pippenger-complexity p.11
Convention: a disc of a given type is the image of a flat section of that type under a self-homeomorphism of the closed tetrahedron that preserves each face; types are numbered by the table `NormalSurface.cutRanks`. -/
def IsElementaryDisc (T : TriangulationB X)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) (k : Fin 7)
    (δ : Set X) : Prop :=
  ∃ (φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ) (c : Fin T.numVertices → ℝ),
    ContinuousOn φ (closedFace s.1) ∧ Set.InjOn φ (closedFace s.1) ∧
    (∀ t : Finset (Fin T.numVertices), t ⊆ s.1 → φ '' closedFace t = closedFace t) ∧
    (∀ v ∈ NormalSurface.discCut s.1 k, c v < 0) ∧
    (∀ v ∈ s.1 \ NormalSurface.discCut s.1 k, 0 < c v) ∧
    δ = T.toHomeomorph ''
      (Subtype.val ⁻¹' (φ '' {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0}))

/-- The pieces of a subset `A` of `X`: its connected components, as subsets of `X`. -/
def pieces (A : Set X) : Set (Set X) :=
  {δ | ∃ x ∈ A, δ = connectedComponentIn A x}

/-- `S` is a normal surface of the triangulation `T`: it is a compact surface properly embedded
in `X`; it lies in the union of the tetrahedra; and it meets each tetrahedron in finitely many
connected components, each of which is an elementary disc of that tetrahedron.  The surface may
be disconnected, non-orientable or empty.

Like its elementary discs, the surface need not be piecewise linear, which it is in the source.  An
isotopy that preserves every simplex carries it to a surface that is flat in each tetrahedron.

See more: hass-lagarias-pippenger-complexity p.11 -/
def IsNormalSurface (T : TriangulationB X) (S : Set X) : Prop :=
  Manifold3.IsProperSurface S ∧
    (S ⊆ ⋃ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}, T.simplex s.1) ∧
    ∀ s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4},
      (pieces (S ∩ T.simplex s.1)).Finite ∧
        ∀ δ ∈ pieces (S ∩ T.simplex s.1), ∃ k : Fin 7, T.IsElementaryDisc s k δ

/-- The normal coordinates of the set `S` with respect to the triangulation `T`: for a tetrahedron
`s` and a disc type `k`, the number of connected components of `S ∩ T.simplex s` that are
elementary discs of type `k` in `s`.

See more: hass-lagarias-pippenger-complexity p.11
Convention: defined for every subset `S`, normal or not; a count of infinitely many components is `0`, which does not happen for a normal surface. -/
noncomputable def normalCoord (T : TriangulationB X) (S : Set X)
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) : ℕ :=
  {δ | δ ∈ pieces (S ∩ T.simplex i.1.1) ∧ T.IsElementaryDisc i.1 i.2 δ}.ncard

end TriangulationB
