/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Surface.Cut.InteriorEdges
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.Transverse
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# The interior edges of a triangulation as the wall of successive cuts

The interior edges of a smooth ideal triangulation form a closed wall, and every web is isotopic
to one transverse to it.  If `pr` is an edge gluing that carries the faces of one triangulation to
those of another, then the arc of gluing is a part of this wall, and the preimage of the rest is
the union of the interior edges of the cut triangulation: so the lifts of a web transverse to all
interior edges are transverse to all interior edges of the cut triangulation.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_isotopic_isTransverse`: general position.
* `Surface.IdealTriangulation.preimage_interiorEdgeSet_sdiff`: cutting along one edge.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v w

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  (lam : IdealTriangulation S F E)

/-- The union of the interior edges is closed. -/
theorem isClosed_interiorEdgeSet : IsClosed lam.interiorEdgeSet := by
  have := lam.finite_edges
  exact isClosed_iUnion_of_finite fun e => lam.isClosed_edgeSet e.1

/-- A point of a face lies on an edge exactly when it is a point of one of the sides. -/
theorem exists_faceMap_mem_edgeSet_iff {f : F} {x : idealTriangle} :
    (∃ e, lam.faceMap f x ∈ lam.edgeSet e) ↔ ∃ k : Fin 3, (x : Fin 3 → ℝ) (k + 2) = 0 := by
  refine ⟨?_, fun ⟨k, hk⟩ => ⟨lam.side f k, lam.faceMap_mem_edgeSet hk⟩⟩
  rintro ⟨e, g, l, y, -, hy, he⟩
  rcases lam.faceMap_eq_faceMap_iff.1 he with ⟨rfl, rfl⟩ | ⟨-, k, -, -, -, hk, -, -⟩
  · exact ⟨l, hy⟩
  · exact ⟨k, hk⟩

/-- A disjoint union of triangles has no interior edge. -/
theorem interiorEdgeSet_eq_empty
    (h : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) : lam.interiorEdgeSet = ∅ := by
  refine iUnion_eq_empty.2 fun e => (e.2 ?_).elim
  obtain ⟨f, k, hfk⟩ := lam.side_surjective e.1
  exact ⟨(f, k), hfk, fun q hq => h (hq.trans hfk.symm)⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The interior edges are the edges off the boundary of the surface. -/
theorem mem_interiorEdgeSet_iff {x : S} :
    x ∈ lam.interiorEdgeSet ↔ (∃ e, x ∈ lam.edgeSet e) ∧ x ∉ (𝓡∂ 2).boundary S := by
  constructor
  · intro hx
    obtain ⟨⟨e, he⟩, hxe⟩ := mem_iUnion.1 hx
    refine ⟨⟨e, hxe⟩, fun hb => ?_⟩
    rw [lam.boundary_eq_iUnion_edgeSet] at hb
    obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.1 hb
    have : e = e' := by_contra fun hne =>
      Set.disjoint_left.1 (lam.edgeSet_disjoint hne) hxe hxe'
    exact he (this ▸ he')
  · rintro ⟨⟨e, hxe⟩, hb⟩
    refine mem_iUnion.2 ⟨⟨e, fun he => hb ?_⟩, hxe⟩
    rw [lam.boundary_eq_iUnion_edgeSet]
    exact mem_iUnion₂.2 ⟨e, he, hxe⟩

/-- The interior edges do not meet the boundary of the surface. -/
theorem disjoint_interiorEdgeSet_boundary : Disjoint lam.interiorEdgeSet ((𝓡∂ 2).boundary S) :=
  Set.disjoint_left.2 fun _ hx => (lam.mem_interiorEdgeSet_iff.1 hx).2

variable {lam} [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **General position.**  Every web of a smoothly triangulated surface is isotopic to one
transverse to all interior edges. -/
theorem IsSmooth.exists_isotopic_isTransverse (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    (W : Skein.FramedWeb (𝓡∂ 2) S n) :
    ∃ W', W.Isotopic W' ∧ W'.IsTransverse lam.interiorEdgeSet := by
  have := lam.t2Space
  obtain ⟨nC, nE, c, e, s, W', hi, hp, hf, hv, hs, hT⟩ :=
    Skein.SLnCut.exists_isotopic_isTransverseDrawing (by simp) o lam.isClosed_interiorEdgeSet
      (fun x hx => by
        obtain ⟨e, ψ, hψ, hxe, -⟩ := Skein.KRel.exists_isWallChart (by simp) o
          h.isWallCurve_iUnion_interiorEdges hx Filter.univ_mem
        exact ⟨e, ψ, hψ, hxe⟩) W
  exact ⟨W', hi, nC, nE, c, e, s, hp, hf, hv, hs, hT⟩

section Gluing

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {E₀ : Type*}
  {lam₀ : IdealTriangulation S₀ F E₀} {a b : Set S₀} {pr : S₀ → S}

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S₀] [ChartedSpace (EuclideanHalfSpace 2) S]
  [ChartedSpace (EuclideanHalfSpace 2) S₀] in
/-- A map that carries faces to faces carries exactly the points of edges to points of edges. -/
theorem exists_mem_edgeSet_iff_of_faceMap (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
    (z : S₀) : (∃ e, pr z ∈ lam.edgeSet e) ↔ ∃ e, z ∈ lam₀.edgeSet e := by
  obtain ⟨f, x, rfl⟩ := lam₀.exists_faceMap_eq z
  rw [hpr, lam.exists_faceMap_mem_edgeSet_iff, lam₀.exists_faceMap_mem_edgeSet_iff]

/-- The arc of gluing consists of interior edges. -/
theorem image_subset_interiorEdgeSet (hg : IsEdgeGluing o₀ o a b pr)
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) :
    pr '' a ⊆ lam.interiorEdgeSet := by
  rintro _ ⟨z, hz, rfl⟩
  refine lam.mem_interiorEdgeSet_iff.2 ⟨(exists_mem_edgeSet_iff_of_faceMap hpr z).2 ?_,
    Set.disjoint_left.1 hg.isCutMap.disjoint_wall_boundary ⟨z, hz, rfl⟩⟩
  obtain ⟨⟨x, -, rfl⟩, -⟩ := hg
  have hz' := connectedComponentIn_subset _ _ hz
  rw [lam₀.boundary_eq_iUnion_edgeSet] at hz'
  obtain ⟨e, -, he⟩ := mem_iUnion₂.1 hz'
  exact ⟨e, he⟩

/-- **Cutting along one edge.**  Over the interior edges other than the arc of gluing lie exactly
the interior edges of the cut triangulation. -/
theorem preimage_interiorEdgeSet_sdiff (hg : IsEdgeGluing o₀ o a b pr)
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) :
    pr ⁻¹' (lam.interiorEdgeSet \ pr '' a) = lam₀.interiorEdgeSet := by
  ext z
  rw [mem_preimage, mem_sdiff, lam.mem_interiorEdgeSet_iff, lam₀.mem_interiorEdgeSet_iff,
    exists_mem_edgeSet_iff_of_faceMap hpr, hg.isCutMap.mem_boundary_iff]
  tauto

/-- The rest of the wall is closed. -/
theorem isClosed_interiorEdgeSet_sdiff (hg : IsEdgeGluing o₀ o a b pr)
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) :
    IsClosed (lam.interiorEdgeSet \ pr '' a) := by
  rw [← hg.isCutMap.surjective.image_preimage (lam.interiorEdgeSet \ pr '' a),
    preimage_interiorEdgeSet_sdiff hg hpr]
  exact hg.isCutMap.isClosedMap _ lam₀.isClosed_interiorEdgeSet

/-- A web transverse to all interior edges is transverse to the arc of gluing, and its lifts are
transverse to all interior edges of the cut triangulation. -/
theorem isTransverse_of_mem_lifts_of_isEdgeGluing (hg : IsEdgeGluing o₀ o a b pr)
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) {n : ℕ}
    {W : Skein.FramedWeb (𝓡∂ 2) S n} (hW : W.IsTransverse lam.interiorEdgeSet)
    {U : Skein.FramedWeb (𝓡∂ 2) S₀ n} (hU : U ∈ W.lifts pr) :
    U.IsTransverse lam₀.interiorEdgeSet :=
  preimage_interiorEdgeSet_sdiff hg hpr ▸
    hg.isCutMap.isTransverse_of_mem_lifts lam.disjoint_interiorEdgeSet_boundary hW hU

/-- A web transverse to all interior edges has lifts along an edge gluing. -/
theorem lifts_nonempty_of_isEdgeGluing (hg : IsEdgeGluing o₀ o a b pr)
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) {n : ℕ} (hn : 0 < n)
    {W : Skein.FramedWeb (𝓡∂ 2) S n} (hW : W.IsTransverse lam.interiorEdgeSet) :
    (W.lifts pr).Nonempty := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs, hT⟩ := hW
  have := hg.t2Space_source
  exact hg.isCutMap.lifts_nonempty_of_isTransverseDrawing hn hp
    (hT.mono (image_subset_interiorEdgeSet hg hpr) (isClosed_interiorEdgeSet_sdiff hg hpr)) hf hv

end Gluing

end Surface.IdealTriangulation
