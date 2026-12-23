/-
Normal and almost normal surfaces in a space glued from tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.Data.Set.Card
import Mathlib.Topology.UnitInterval

/-!
# Normal and almost normal surfaces in generalised triangulations

A generalised triangulation is given by a `TetrahedralGluing`: tetrahedra with their faces glued
in pairs by affine maps, self-identifications allowed.  A subset `S` of the glued space is looked
at through its preimages in the tetrahedra.

Pieces of surface in one tetrahedron are described up to homeomorphisms of the tetrahedron that
preserve each of its faces.  A normal disc is then the zero set of an affine function that takes
both signs on the vertices; an octagon is the zero set of a quadratic saddle; a tubed piece is
made of the zero sets of two affine functions joined by a thin straight tube near an edge.

## Main definitions

* `NormalSurface.IsNormalDisc`, `NormalSurface.IsOctagon`, `NormalSurface.IsTubedPiece`: the
  pieces in one tetrahedron.
* `TetrahedralGluing.IsNormalSurface`, `TetrahedralGluing.IsAlmostNormalSurface`,
  `TetrahedralGluing.IsOctagonalAlmostNormalSurface`: the surfaces made of them.
* `TetrahedralGluing.HasParallelTube`: a tube between two discs of one type.
* `TetrahedralGluing.IsVertexLink`: the vertex-linking surface of a vertex.
* `TetrahedralGluing.surfaceWeight`: the number of points on the 1-skeleton.
* `TetrahedralGluing.HasPieceCoordinates`: the numbers of pieces of the ten types.
* `TetrahedralGluing.IsNormallyIsotopic`: isotopy preserving every simplex.
-/

namespace NormalSurface

/-- A self-homeomorphism of the tetrahedron that maps each face onto itself: it keeps the set of
the vanishing barycentric coordinates of every point. -/
def IsFacePreserving (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) : Prop :=
  ∀ x a, (φ x : Fin 4 → ℝ) a = 0 ↔ (x : Fin 4 → ℝ) a = 0

/-- The affine function on the tetrahedron with the values `c` at the vertices. -/
def affineValue (c : Fin 4 → ℝ) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  ∑ i, c i * (x : Fin 4 → ℝ) i

/-- `D` is a normal disc of the tetrahedron: a properly embedded disc that misses the vertices and
is either a triangle, cutting one vertex off from the other three, or a square, separating two
vertices from the other two.  Its boundary consists of three, respectively four, normal arcs.

See more: lackenby-algorithms-3-manifold-theory p.11
Convention: discs are taken up to face-preserving homeomorphisms of the tetrahedron: image of the zero set of an affine function that is nonzero at every vertex and takes both signs, so arcs may be curved and discs are tame. -/
def IsNormalDisc (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) (c : Fin 4 → ℝ),
    IsFacePreserving φ ∧ (∀ i, c i ≠ 0) ∧ (∃ i, c i < 0) ∧ (∃ i, 0 < c i) ∧
      D = φ '' {x | affineValue c x = 0}

/-- `D` is a normal disc that separates the vertices in `P` from the other vertices. -/
def IsDiscSeparating (P : Finset (Fin 4)) (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) (c : Fin 4 → ℝ),
    IsFacePreserving φ ∧ (∀ i ∈ P, c i < 0) ∧ (∀ i ∉ P, 0 < c i) ∧
      D = φ '' {x | affineValue c x = 0}

/-- The saddle function of the octagon that meets the edges `π 0 π 1` and `π 2 π 3` twice. -/
def octagonValue (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  (x : Fin 4 → ℝ) (π 0) ^ 2 + (x : Fin 4 → ℝ) (π 1) ^ 2
    - (x : Fin 4 → ℝ) (π 2) ^ 2 - (x : Fin 4 → ℝ) (π 3) ^ 2
    - 3 * ((x : Fin 4 → ℝ) (π 0) * (x : Fin 4 → ℝ) (π 1)
      - (x : Fin 4 → ℝ) (π 2) * (x : Fin 4 → ℝ) (π 3))

/-- `D` is an octagon of the type `π`: it meets the opposite edges `π 0 π 1` and `π 2 π 3` twice
each. -/
def IsOctagonOfType (π : Equiv.Perm (Fin 4)) (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4),
    IsFacePreserving φ ∧ D = φ '' {x | octagonValue π x = 0}

/-- `D` is an octagon of the tetrahedron: a properly embedded disc whose boundary consists of
eight normal arcs, so that it meets two opposite edges twice each and the other four edges once
each.

See more: lackenby-algorithms-3-manifold-theory p.34
See more: scharlemann-thin-position p.34
Convention: octagons are taken up to face-preserving homeomorphisms of the tetrahedron, from the zero set of one quadratic saddle for each ordering of the vertices. -/
def IsOctagon (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ π, IsOctagonOfType π D

/-- The squared distance to the axis of the tube, in the coordinates of the two vertices off the
edge `π 0 π 1`. -/
def tubeRadiusSq (π : Equiv.Perm (Fin 4)) (r : ℝ) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  ((x : Fin 4 → ℝ) (π 2) - 2 * r) ^ 2 + ((x : Fin 4 → ℝ) (π 3) - 2 * r) ^ 2

/-- The data of a tube: affine functions `c` and `d` whose zero sets are disjoint normal discs
crossing the edge `π 0 π 1`, and a radius `r` so small that the solid tube parallel to that edge
runs into both discs before it would reach a face opposite an end of the edge. -/
def IsTubeData (π : Equiv.Perm (Fin 4)) (c d : Fin 4 → ℝ) (r : ℝ) : Prop :=
  (∀ i, c i ≠ 0 ∧ d i ≠ 0) ∧
    c (π 0) < 0 ∧ 0 < c (π 1) ∧ d (π 0) < 0 ∧ 0 < d (π 1) ∧
    (∀ x, affineValue c x = 0 → affineValue d x ≠ 0) ∧
    0 < r ∧ 6 * r < 1 ∧
    ∀ x : stdSimplex ℝ (Fin 4), tubeRadiusSq π r x ≤ r ^ 2 →
      ((x : Fin 4 → ℝ) (π 0) = 0 → 0 < affineValue c x ∧ 0 < affineValue d x) ∧
      ((x : Fin 4 → ℝ) (π 1) = 0 → affineValue c x < 0 ∧ affineValue d x < 0)

/-- The two flat discs with their holes, together with the tube between them. -/
def tubedModel (π : Equiv.Perm (Fin 4)) (c d : Fin 4 → ℝ) (r : ℝ) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (affineValue c x = 0 ∨ affineValue d x = 0) ∧ r ^ 2 ≤ tubeRadiusSq π r x} ∪
    {x | tubeRadiusSq π r x = r ^ 2 ∧ affineValue c x * affineValue d x ≤ 0}

/-- `A` is a tubed piece of the tetrahedron: two normal discs that do not meet and both cross one
edge are each punctured near that edge, and the two punctures are connected by a straight tube
alongside the edge, which gives an annulus.  The discs may be of one type or of two.

See more: lackenby-algorithms-3-manifold-theory p.34
Convention: flat discs with round holes and a straight, hence unknotted, tube beside the edge, taken up to face-preserving homeomorphisms of the tetrahedron. -/
def IsTubedPiece (A : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) (π : Equiv.Perm (Fin 4))
    (c d : Fin 4 → ℝ) (r : ℝ),
    IsFacePreserving φ ∧ IsTubeData π c d r ∧ A = φ '' tubedModel π c d r

/-- A tubed piece whose two discs are parallel: they separate the corners of the tetrahedron in
the same way. -/
def IsParallelTubedPiece (A : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) (π : Equiv.Perm (Fin 4))
    (c d : Fin 4 → ℝ) (r : ℝ),
    IsFacePreserving φ ∧ IsTubeData π c d r ∧ (∀ i, 0 < c i ↔ 0 < d i) ∧
      A = φ '' tubedModel π c d r

/-- A finite union of pairwise disjoint normal discs of the tetrahedron. -/
def IsNormalPieces (A : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ F : Set (Set (stdSimplex ℝ (Fin 4))),
    F.Finite ∧ F.PairwiseDisjoint id ∧ (∀ D ∈ F, IsNormalDisc D) ∧ ⋃₀ F = A

/-- The ten types of pieces: the triangles at the four vertices, the three squares, the three
octagons. -/
def IsPieceOfType : Fin 10 → Set (stdSimplex ℝ (Fin 4)) → Prop :=
  ![IsDiscSeparating {0}, IsDiscSeparating {1}, IsDiscSeparating {2}, IsDiscSeparating {3},
    IsDiscSeparating {0, 1}, IsDiscSeparating {0, 2}, IsDiscSeparating {0, 3},
    IsOctagonOfType 1, IsOctagonOfType (Equiv.swap 1 2), IsOctagonOfType (Equiv.swap 1 3)]

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The part of the subset `S` of the glued space in the tetrahedron `t`: its preimage there. -/
def tetrahedronPart (t : τ) (S : Set g.space) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | Quot.mk g.Glued ⟨t, x⟩ ∈ S}

/-- `S` is a normal surface with respect to the triangulation: it meets every tetrahedron in a
finite union of pairwise disjoint normal discs, triangles and squares.  In particular it misses
the vertices and is transverse to the edges and faces, and for finitely many tetrahedra it is a
closed subset.  The surface may be empty, disconnected or one-sided.

See more: lackenby-algorithms-3-manifold-theory p.11
Convention: a gluing pairs every face, so a manifold triangulated by one is closed, and a surface properly embedded in it has no boundary; `S` is a subset, read in each tetrahedron before gluing. For free faces on the boundary see `TriangulationB.IsNormalSurface`. -/
def IsNormalSurface (S : Set g.space) : Prop :=
  ∀ t, IsNormalPieces (g.tetrahedronPart t S)

/-- `S` is almost normal with respect to the triangulation: one tetrahedron is special, and in it
`S` is a single octagon or tubed piece together with any number of normal discs, no two of these
meeting; in every other tetrahedron `S` is a disjoint union of normal discs only.

See more: lackenby-algorithms-3-manifold-theory p.34
Convention: a condition on a subset `S`, read in each tetrahedron before gluing and so for any gluing; when the glued space is a closed 3-manifold these sets are the closed surfaces in that position. -/
def IsAlmostNormalSurface (S : Set g.space) : Prop :=
  ∃ (t₀ : τ) (A B : Set (stdSimplex ℝ (Fin 4))),
    (IsOctagon A ∨ IsTubedPiece A) ∧ IsNormalPieces B ∧ Disjoint A B ∧
      g.tetrahedronPart t₀ S = A ∪ B ∧ ∀ t, t ≠ t₀ → IsNormalPieces (g.tetrahedronPart t S)

/-- `S` has a tube between parallel discs: in some tetrahedron a tubed piece whose two discs are
of the same type is a separate piece of `S`, with whatever else of `S` lies there closed and away
from it.  Two nearby copies of any normal surface, joined by such a tube, form an almost normal
surface with one.

See more: standard textbooks
Convention: parallel normal discs are discs of the same type, that is, cutting the corners in the same way; the piece is a whole component of the trace of `S` in that tetrahedron, and nothing is asked of the rest. -/
def HasParallelTube (S : Set g.space) : Prop :=
  ∃ (t : τ) (A : Set (stdSimplex ℝ (Fin 4))), IsParallelTubedPiece A ∧
    A ⊆ g.tetrahedronPart t S ∧ IsClosed (g.tetrahedronPart t S \ A)

/-- `S` is almost normal in the octagon-only sense: it meets each tetrahedron in pairwise disjoint
triangles and squares, except that in exactly one tetrahedron there is, besides such discs,
exactly one octagon.

See more: scharlemann-thin-position p.34
Convention: tubed pieces are not allowed; as for normal surfaces, a condition on a subset read in the tetrahedra before gluing. -/
def IsOctagonalAlmostNormalSurface (S : Set g.space) : Prop :=
  ∃ (t₀ : τ) (A B : Set (stdSimplex ℝ (Fin 4))),
    IsOctagon A ∧ IsNormalPieces B ∧ Disjoint A B ∧
      g.tetrahedronPart t₀ S = A ∪ B ∧ ∀ t, t ≠ t₀ → IsNormalPieces (g.tetrahedronPart t S)

/-- `S` is the vertex-linking surface of the vertex `v`: it is made up of one normal triangle
cutting off each corner of a tetrahedron that lies at `v`, and of nothing else.  In a closed
3-manifold it is, up to normal isotopy, the boundary sphere of a small regular neighbourhood
of `v`.

See more: lackenby-algorithms-3-manifold-theory p.34
Convention: determined up to normal isotopy; several corners of one tetrahedron may lie at `v`, and each gets its own triangle, pairwise disjoint. -/
def IsVertexLink (v : g.space) (S : Set g.space) : Prop :=
  (∃ t a, g.vertex t a = v) ∧ ∀ t, ∃ D : Fin 4 → Set (stdSimplex ℝ (Fin 4)),
    (∀ a, g.vertex t a = v → IsDiscSeparating {a} (D a)) ∧
      (∀ a, g.vertex t a ≠ v → D a = ∅) ∧ Pairwise (fun a b => Disjoint (D a) (D b)) ∧
        g.tetrahedronPart t S = ⋃ a, D a

/-- The image in the glued space of the face of the tetrahedron `t` spanned by the corners in
`F`. -/
def simplexSet (t : τ) (F : Finset (Fin 4)) : Set g.space :=
  (fun x => Quot.mk g.Glued ⟨t, x⟩) '' {x | ∀ i ∉ F, (x : Fin 4 → ℝ) i = 0}

/-- The weight of a surface: the number of its points on the 1-skeleton of the triangulation, the
union of the edges.

See more: scharlemann-thin-position p.34
Convention: a cardinality in `ℕ∞`, infinite when the points are infinitely many, which happens for no normal or almost normal surface of finitely many tetrahedra. -/
noncomputable def surfaceWeight (S : Set g.space) : ℕ∞ :=
  (S ∩ ⋃ (t : τ) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F).encard

/-- `S` has the piece coordinates `x`: in every tetrahedron `t` it consists of pairwise disjoint
pieces, `x (t, k)` of them of the type `k`.  The types are the triangles at the corners 0 to 3,
the squares separating the corners 0 and 1, 0 and 2, 0 and 3 from the others, and the octagons
that meet twice the edge 01, 02, 03.  These are the standard coordinates of octagonal almost
normal surfaces.

See more: standard textbooks
Convention: normal coordinates with three octagon coordinates added; tubed pieces have no coordinate. -/
def HasPieceCoordinates (S : Set g.space) (x : τ × Fin 10 → ℕ) : Prop :=
  ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      g.tetrahedronPart t S = ⋃ p, D p

/-- `S` and `S'` are normally isotopic: an ambient isotopy that preserves each simplex of the
triangulation throughout starts at the identity and carries `S` to `S'`.

See more: lackenby-algorithms-3-manifold-theory p.11
Convention: an isotopy is a continuous family of self-homeomorphisms of the glued space, and each closed simplex is mapped onto itself. -/
def IsNormallyIsotopic (S S' : Set g.space) : Prop :=
  ∃ H : unitInterval → g.space ≃ₜ g.space,
    Continuous (fun p : unitInterval × g.space => H p.1 p.2) ∧
      (∀ p, H 0 p = p) ∧ H 1 '' S = S' ∧
        ∀ s t F, H s '' g.simplexSet t F = g.simplexSet t F

end TetrahedralGluing

/-- The numbers that write a gluing of all faces of the tetrahedra numbered from 0: the number of
tetrahedra and then, face by face in increasing order, a one, the partner tetrahedron, the
partner face and the images of the four corner labels.

See more: standard textbooks
Convention: the list of numbers whose numerals form `PartialGluing.code` of the gluing read as a partial gluing with no free face. -/
def TetrahedralGluing.numberList {n : ℕ} (g : TetrahedralGluing (Fin n)) : List ℕ :=
  n :: (List.finRange n).flatMap fun t =>
    (List.finRange 4).flatMap fun a => PartialGluing.faceEntry (g.toPartialGluing.pairing (t, a))
