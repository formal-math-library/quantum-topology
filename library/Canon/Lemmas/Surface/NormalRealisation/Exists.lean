/-
A normal curve system with given corner numbers.
-/
import Canon.Lemmas.Surface.NormalRealisation.CornerArcs
import Canon.Lemmas.Surface.NormalRealisation.Count
import Canon.Lemmas.Surface.NormalRealisation.Curves
import Canon.Lemmas.Surface.NormalRealisation.Rounding
import Canon.Lemmas.Skein.StripGluing

/-!
# Realisation of corner numbers by a normal curve system

Let `lam` be a smooth ideal triangulation of an oriented surface without boundary, and let
`x f j` be natural numbers, one for every corner `j` of every face `f`.  Suppose that the
numbers `x f j + x f (j + 1)` attached to the sides of the faces only depend on the edge: they
are the values `k e` of a function of the edges.  Then there is a normal curve system which
meets every edge `e` in `k e` points: in every face it consists of `x f j` arcs around the
corner `j`.

The construction has three steps, proved in the other files of this directory.  The straight
chords of the triangles with equally spaced ends form a chord pattern
(`Surface.IdealTriangulation.exists_isChordPattern_cornerArcs`).  The chords are rounded near
the edges to smooth arcs of the surface which cross the edges along common arcs
(`Surface.IdealTriangulation.IsChordPattern.exists_isArcSystem`).  The arcs are joined to closed
curves (`Surface.IdealTriangulation.IsArcSystem.exists_isNormalSystem`).  The points of the
curves on an edge are the ends of the arcs on one side of that edge
(`Surface.IdealTriangulation.IsArcSystem.ncard_iUnion_image_inter_edgeSet`).

## Main results

* `Surface.IdealTriangulation.not_isBoundaryEdge_of_boundaryless`: an ideal triangulation of a
  surface without boundary has no boundary edge.
* `Surface.IdealTriangulation.exists_isNormalCurve_of_cornerNumbers`: the realisation of corner
  numbers which match across the edges by a normal curve system.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {lam : IdealTriangulation S F E}

/-- An ideal triangulation of a surface without boundary has no boundary edge: a boundary edge
is a non-empty subset of the boundary of the surface. -/
theorem not_isBoundaryEdge_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S] (e : E) :
    ¬ lam.IsBoundaryEdge e := by
  intro hb
  obtain ⟨s, hs⟩ := lam.edgeSet_nonempty e
  have := edgeSet_subset_boundary hb hs
  rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at this

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **Realisation of corner numbers.**  Let `lam` be a smooth ideal triangulation of an oriented
surface without boundary, `x f j` a natural number for every corner `j` of every face `f`, and
`k` a function of the edges such that the side `j` of the face `f` lies on an edge `e` with
`k e = x f j + x f (j + 1)`.  Then some subset of the surface is in normal position with the
edge numbers `k`: a normal curve system meets every edge `e` in exactly `k e` points. -/
theorem exists_isNormalCurve_of_cornerNumbers [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {k : E → ℤ}
    (x : F → Fin 3 → ℕ) (hk : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) :
    ∃ C, lam.IsNormalCurve C k := by
  -- the corner numbers match across the edges
  have hx : ∀ f j f' l, lam.side f j = lam.side f' l →
      x f j + x f (j + 1) = x f' l + x f' (l + 1) := by
    intro f j f' l hs
    have h1 := hk f j
    rw [hs, hk f' l] at h1
    exact_mod_cast h1.symm
  -- chords, arcs, closed curves
  obtain ⟨mate, hp⟩ := lam.exists_isChordPattern_cornerArcs
    (fun e => not_isBoundaryEdge_of_boundaryless e) x hx
  have := lam.finite_faces
  obtain ⟨α, y, ρ, hα, h0, h1⟩ := hp.exists_isArcSystem h
  obtain ⟨n, γ, hγ, hC⟩ := hα.exists_isNormalSystem
  refine ⟨⋃ i, range (γ i), n, γ, hγ, rfl, fun e => ?_⟩
  -- the points on an edge are the ends of the chords on one of its sides
  obtain ⟨f, j, rfl⟩ := lam.side_surjective e
  rw [hC, hα.ncard_iUnion_image_inter_edgeSet hp h0 h1 f j, CornerArc.card_chordSide_eq, hk]
  push_cast
  rfl

end IdealTriangulation

end Surface
