/-
The triangles cut out by an ideal triangulation, and its signed adjacency matrix.
-/
import Canon.MarkedSurface.TaggedArc.Arc
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Canon.Manifold.Orientation.Euclidean
import Canon.Topology.OrientationPreserving

/-!
# Triangles and signed adjacency of an ideal triangulation

A realisation of a labelled family of arcs of an oriented surface `(S, M)` is a decomposition of
`S` without its marked points into positively oriented ideal triangles whose interior edges
close up to representatives of the arcs.  The signed adjacency matrix is read off the triangles.

## Main definitions

* `MarkedSurface.IsPositiveFaceMap o φ`: a map of the ideal triangle has local degree one for
  the orientation `o`.
* `MarkedSurface.Realisation o T`: the triangles cut out by the labelled arcs `T`.
* `MarkedSurface.Realisation.IsFolded`: a label is the inner side of a self-folded triangle.
* `MarkedSurface.Realisation.matrix`: the signed adjacency matrix.
* `MarkedSurface.IsSignedAdjacencyMatrix o T B`: `B` is a matrix `B(T)`.
-/

open Set Surface
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S]

/-- The map `φ` of the ideal triangle to the oriented surface is *positively oriented*: at every
point `p` of the open triangle, read in the plane and in the chart of `S` at `φ p` followed by a
linear isomorphism taking the orientation of `S` to the standard one, it has local degree one.
So the vertices `0, 1, 2` of the triangle follow each other counterclockwise. -/
def IsPositiveFaceMap (o : Manifold.Orientation (𝓡∂ 2) S) (φ : idealTriangle → S) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
    (∀ i, 0 < planeToTriangle p i) →
    ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
          ((Manifold.Orientation.euclidean 2).toFun p) = o.toFun (φ ⟨_, hp⟩) ∧
        (∀ᶠ q in 𝓝 p, ∀ hq : planeToTriangle q ∈ idealTriangle,
          g q = A.symm (extChartAt (𝓡∂ 2) (φ ⟨_, hp⟩) (φ ⟨_, hq⟩))) ∧
        IsOrientationPreservingAt g p

/-- The *ideal triangles cut out* by a labelled family `T` of arcs of the surface `(S, M)`
oriented by `o`: finitely many ideal triangles glued to `S` without its marked points, each
positively oriented, the interior edges being labelled by the labels of `T` and closing up to
representatives of the arcs, and the remaining edges being the boundary segments.

See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: the triangles are given by parametrisations; the sides `0, 1, 2` of each follow each other counterclockwise for `o`, and two sides of one triangle may be one arc. -/
structure Realisation (o : Manifold.Orientation (𝓡∂ 2) S) {M : Finset S} {ι : Type*}
    (T : ι → Arc (𝓡∂ 2) M) where
  /-- The number of triangles. -/
  faceCount : ℕ
  /-- The number of boundary segments. -/
  segmentCount : ℕ
  /-- The triangles, glued to the surface without its marked points. -/
  triangulation : Surface.IdealTriangulation {x : S // x ∉ M} (Fin faceCount)
    (ι ⊕ Fin segmentCount)
  /-- The boundary segments are exactly the sides that are glued to no side. -/
  isBoundaryEdge_iff : ∀ e, triangulation.IsBoundaryEdge e ↔ e.isRight
  /-- The edge labelled `i`, with its ends added, represents the arc `T i`. -/
  isRepresentative : ∀ i,
    (T i).IsRepresentative (closure (Subtype.val '' triangulation.edgeSet (Sum.inl i)))
  /-- The triangles are positively oriented. -/
  positive : ∀ f, IsPositiveFaceMap o fun x => (triangulation.faceMap f x).1

namespace Realisation

variable {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} [DecidableEq ι] (R : Realisation o T)

/-- The label `i` is the inner side of a self-folded triangle.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14 -/
def IsFolded (i : ι) : Prop :=
  (foldedCorners R.triangulation.side (Sum.inl i)).Nonempty

/-- The *signed adjacency matrix* `B(T)`, with rows and columns indexed by the labels of the
arcs: the matrix `Surface.IdealTriangulation.signedAdjacency` of the triangles, restricted along
the labelling of their interior edges.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: the matrix is read from a realisation of the triangulation; clockwise is taken for the orientation `o` of the surface. -/
def matrix : Matrix ι ι ℤ :=
  R.triangulation.signedAdjacency.submatrix
    (fun i => ⟨Sum.inl i, fun h => by simpa using (R.isBoundaryEdge_iff _).1 h⟩)
    (fun i => ⟨Sum.inl i, fun h => by simpa using (R.isBoundaryEdge_iff _).1 h⟩)

end Realisation

/-- The matrix `B` is a *signed adjacency matrix* `B(T)` of the labelled arcs `T`: it is the
matrix of some triangles cut out by them.

See more: fomin-shapiro-thurston-triangulated-surfaces p.14
Convention: `B(T)` is a relation between the labelled arcs and the matrix; clockwise is taken for the orientation `o` of the surface. -/
def IsSignedAdjacencyMatrix (o : Manifold.Orientation (𝓡∂ 2) S) {M : Finset S} {ι : Type*}
    [DecidableEq ι] (T : ι → Arc (𝓡∂ 2) M) (B : Matrix ι ι ℤ) : Prop :=
  ∃ R : Realisation o T, R.matrix = B

end MarkedSurface
