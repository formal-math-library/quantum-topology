/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.Cut.Wall

/-!
# The interior edges of a smooth ideal triangulation as one wall

The interior edges of a smooth ideal triangulation `lam` of a surface over the half-plane are
finitely many pairwise disjoint closed connected curves.  Their union is a wall curve
(`Skein.IsWallCurve`), and a stated tangle is transverse to the wall over this union
(`Skein.StatedTangle.IsWallTransverse`) exactly when it is vertically transverse to all the
interior edges at once (`Skein.StatedTangle.IsJointlyVerticallyTransverse`).  So, if every
stated tangle can be moved by an isotopy into a position transverse to the wall over a wall
curve, every stated tangle of a smoothly triangulated surface can be moved into a position
which is vertically transverse to all the interior edges at once: the position in which it is
cut into the faces.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.isWallCurve_iUnion_interiorEdges`: the union of the
  interior edges is a wall curve.
* `Surface.IdealTriangulation.isWallTransverse_iUnion_interiorEdges_iff`: transversality to
  the wall over the union of the interior edges is joint vertical transversality to them.
* `Surface.IdealTriangulation.IsSmooth.exists_isotopicB_isJointlyVerticallyTransverse`: a
  transverse representative for the union of the interior edges is jointly vertically
  transverse to the interior edges.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v w

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E}

/-- **The union of the interior edges of a smooth ideal triangulation is a wall curve.** -/
theorem IsSmooth.isWallCurve_iUnion_interiorEdges (h : lam.IsSmooth (𝓡∂ 2) o) :
    Skein.IsWallCurve (𝓡∂ 2) (⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1) := by
  have := lam.finite_edges
  exact Skein.IsWallCurve.iUnion (fun e => h.isWallCurve_edgeSet e.2)
    fun e e' hee => lam.edgeSet_disjoint fun hval => hee (Subtype.ext hval)

/-- **The interior edges as one wall.**  A stated tangle of a triangulated surface is transverse
to the wall over the union of the interior edges exactly when it is vertically transverse to
all the interior edges at once. -/
theorem isWallTransverse_iUnion_interiorEdges_iff (lam : IdealTriangulation S F E)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) :
    K.IsWallTransverse (⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1) ↔
      K.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1 := by
  have := lam.finite_edges
  exact Skein.StatedTangle.isWallTransverse_iUnion_iff
    (c := fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1)
    (fun e => lam.isClosed_edgeSet e.1)
    (fun e e' hee => lam.edgeSet_disjoint fun hval => hee (Subtype.ext hval))
    (fun e => (lam.isConnected_edgeSet e.1).isPreconnected) K

/-- **A position transverse to all the interior edges.**  Suppose that every stated tangle of
the surface is isotopic to one that is transverse to the wall over any given wall curve.  Then
every stated tangle of a smoothly triangulated surface is isotopic to one that is vertically
transverse to all the interior edges of the triangulation at once. -/
theorem IsSmooth.exists_isotopicB_isJointlyVerticallyTransverse (h : lam.IsSmooth (𝓡∂ 2) o)
    (hrel : ∀ c : Set S, Skein.IsWallCurve (𝓡∂ 2) c →
      ∀ K : Skein.StatedSurfaceTangle (𝓡∂ 2) S,
        ∃ K' : Skein.StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧ K'.IsWallTransverse c)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ K' : Skein.StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧
      K'.IsJointlyVerticallyTransverse
        fun e : {e : E // ¬ lam.IsBoundaryEdge e} => lam.edgeSet e.1 := by
  obtain ⟨K', hK, hK'⟩ := hrel _ h.isWallCurve_iUnion_interiorEdges K
  exact ⟨K', hK, (isWallTransverse_iUnion_interiorEdges_iff lam K').1 hK'⟩

end IdealTriangulation

end Surface
