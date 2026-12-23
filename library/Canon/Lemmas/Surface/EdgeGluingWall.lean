/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Surface.EdgeGluingSeam

/-!
# The seam of an edge gluing is a wall curve

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of a punctured bordered surface
(`Surface.IsEdgeGluing`).  The seam `pr '' a` is a wall curve of the glued surface
(`Skein.IsWallCurve`): it is closed, lies in the interior and is, near each of its points, the
zero set of a smooth function with nonzero differential.  So the isotopies of tangles of the
thickening of `S` can be studied relative to the wall over the seam.

## Main results

* `Surface.IsEdgeGluing.isWallCurve`: the seam is a wall curve.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Surface.IsEdgeGluing

variable {n : ℕ} [NeZero n] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- **The seam is a wall curve.**  When two boundary edges of a surface are glued, the arc
`pr '' a = pr '' b` along which they are glued is a closed subset of the interior of the glued
surface and is locally the zero set of a smooth function with nonzero differential. -/
theorem isWallCurve (h : IsEdgeGluing o₀ o a b pr) : Skein.IsWallCurve (𝓡∂ n) (pr '' a) := by
  refine ⟨h.isClosed_image, Set.disjoint_left.2 fun z hz hzb => ?_, ?_⟩
  · exact Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S))
      (h.image_subset_interior hz) hzb
  rintro _ ⟨x, hx, rfl⟩
  have hxb : (𝓡∂ n).IsBoundaryPoint x := h.subset_boundary_left hx
  -- the boundary points near `x` lie on the edge `a`
  have ha : a = connectedComponentIn ((𝓡∂ n).boundary S₀) x := by
    obtain ⟨⟨x₀, hx₀, rfl⟩, -⟩ := h
    exact connectedComponentIn_eq hx
  have hloc : {w : S₀ | (𝓡∂ n).IsBoundaryPoint w → w ∈ a} ∈ 𝓝 x := by
    rw [ha]
    exact Manifold.HalfSpace.eventually_mem_connectedComponentIn_boundary hxb
  obtain ⟨V, hVo, hpV, g, hgsm, hgd, hev, hzero⟩ :=
    Manifold.HalfSpace.exists_levelSet_of_isBoundaryPoint h.contMDiff hxb (h.bijective_mfderiv x)
      (h.image_subset_interior ⟨x, hx, rfl⟩) hloc
  -- the rest of the edge stays away from the image of `x`
  set N : Set S₀ := {w | (𝓡∂ n).IsBoundaryPoint w → g (pr w) = 0} with hN
  have hNx : N ∈ 𝓝 x := hev
  have hcl : IsClosed (pr '' (a \ interior N)) :=
    h.isClosedMap _ (h.isClosed_left.sdiff isOpen_interior)
  refine ⟨V ∩ (pr '' (a \ interior N))ᶜ, (hVo.inter hcl.isOpen_compl).mem_nhds ⟨hpV, ?_⟩, g,
    hgsm.mono inter_subset_left, ?_, fun z hz => hgd z hz.2.1⟩
  · rintro ⟨w, ⟨hwa, hwN⟩, hw⟩
    exact hwN (h.injOn_left hwa hx hw ▸ mem_interior_iff_mem_nhds.2 hNx)
  · ext z
    constructor
    · rintro ⟨⟨w, hwa, rfl⟩, hU⟩
      refine ⟨hU, ?_⟩
      have hwN : w ∈ interior N := by
        by_contra hn
        exact hU.2 ⟨w, ⟨hwa, hn⟩, rfl⟩
      exact interior_subset hwN (h.subset_boundary_left hwa)
    · rintro ⟨hU, hgz⟩
      obtain ⟨w, hwa, hwb, rfl⟩ := hzero z hU.1 hgz
      exact ⟨⟨w, hwa hwb, rfl⟩, hU⟩

end Surface.IsEdgeGluing
