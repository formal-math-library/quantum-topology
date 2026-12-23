import Canon.Lemmas.Port.Manifold.IdealTriangulation.IdealArc
import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealArc
import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Gluing
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Ideal triangulations of marked surfaces

An ideal triangulation is a finite indexed family of ideal arcs together with characteristic maps
of the standard triangle, one for each face. Triangulations are compared up to one isotopy of the
surface relative to the marked points.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Port

/-- The vertices `(0, 0)`, `(1, 0)`, `(0, 1)` of the standard triangle, anticlockwise. -/
def stdTriangleVertex : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- The open side of the standard triangle from vertex `k` to vertex `k + 1`. -/
def stdTriangleSide (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openSegment ℝ (stdTriangleVertex k) (stdTriangleVertex (k + 1))

/-- The closed standard triangle. -/
def stdTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}

/-- The open standard triangle. -/
def stdTriangleInterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}

/-- An ideal triangulation of a marked surface: indexed ideal arcs, the edges, and indexed faces,
each given by a continuous map of the standard triangle which is an orientation preserving smooth
embedding of the open triangle and carries each open side bijectively onto an edge. Marked points,
open edges and open faces are pairwise disjoint and cover the surface; a boundary edge is one side
of a face and an interior edge is two, possibly of the same face.

-/
structure IdealTriangulation (S : MarkedSurface) where
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The number of faces. -/
  numFaces : ℕ
  /-- The edges. -/
  edge : Fin numEdges → IdealArc S
  /-- The edge on each side of each face. -/
  side : Fin numFaces → Fin 3 → Fin numEdges
  /-- The characteristic map of each face; only its values on the standard triangle matter. -/
  face : Fin numFaces → EuclideanSpace ℝ (Fin 2) → S.carrier
  face_continuousOn : ∀ f, ContinuousOn (face f) stdTriangle
  face_injOn : ∀ f, InjOn (face f) stdTriangleInterior
  face_contMDiffOn : ∀ f,
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (face f) stdTriangleInterior
  face_positive : ∀ f, ∀ z ∈ stdTriangleInterior, MarkedSurface.IsPositiveFrame (face f z)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (face f) z (EuclideanSpace.single 0 (1 : ℝ)))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (face f) z (EuclideanSpace.single 1 (1 : ℝ)))
  face_side : ∀ f k, BijOn (face f) (stdTriangleSide k) (edge (side f k)).inner
  notMem_marked : ∀ f, ∀ z ∈ stdTriangleInterior, face f z ∉ S.marked
  edge_disjoint : Pairwise fun i j => Disjoint (edge i).inner (edge j).inner
  face_disjoint : Pairwise fun f g =>
    Disjoint (face f '' stdTriangleInterior) (face g '' stdTriangleInterior)
  edge_face_disjoint : ∀ i f, Disjoint (edge i).inner (face f '' stdTriangleInterior)
  cover : ∀ x, x ∈ S.marked ∨ (∃ i, x ∈ (edge i).inner) ∨
    ∃ f, x ∈ face f '' stdTriangleInterior
  ncard_boundary : ∀ i, (edge i).IsBoundary →
    {p : Fin numFaces × Fin 3 | side p.1 p.2 = i}.ncard = 1
  ncard_interior : ∀ i, (edge i).IsInterior →
    {p : Fin numFaces × Fin 3 | side p.1 p.2 = i}.ncard = 2

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- The gluing data of an ideal triangulation: which edge lies on which side of which face.

-/
def gluing (T : IdealTriangulation S) : TriangleGluing (Fin T.numEdges) (Fin T.numFaces) where
  side := T.side
  ncard_incidences i :=
    (T.edge i).isInterior_or_isBoundary.symm.imp (T.ncard_boundary i) (T.ncard_interior i)

lemma gluing_isBoundaryEdge_iff (T : IdealTriangulation S) (i : Fin T.numEdges) :
    T.gluing.IsBoundaryEdge i ↔ (T.edge i).IsBoundary := by
  refine ⟨fun h => ?_, T.ncard_boundary i⟩
  refine (T.edge i).isInterior_or_isBoundary.resolve_left fun hi => ?_
  have h₂ := T.ncard_interior i hi
  rw [TriangleGluing.IsBoundaryEdge, TriangleGluing.incidences] at h
  exact absurd (h.symm.trans h₂) (by norm_num)

end IdealTriangulation

end Port
