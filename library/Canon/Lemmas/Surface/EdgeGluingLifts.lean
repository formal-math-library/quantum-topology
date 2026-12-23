/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Surface.EdgeGluingCut

/-!
# The lifts of a tangle to a surface cut open along an arc

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of the surface `S₀`, and let `T` be a
stated tangle of `S` that is vertically transverse to the seam `pr '' a`.  Then `T` meets the
wall over the seam in finitely many vertical segments, and its lifts to `S₀`
(`Skein.IsSplittingHom.lifts`), the terms of the splitting homomorphism, are the choices of a
state on each of them.

## Main results

* `Surface.IsEdgeGluing.isTangleCut`: the projection cuts the tangles that are vertically
  transverse to the seam.
* `Surface.IsEdgeGluing.existsUnique_mem_lifts`: exactly one lift for every labelling of the
  wall ends.
* `Surface.IsEdgeGluing.lifts_nonempty`: there is a lift.
-/

open scoped Manifold ContDiff Topology
open Set Skein

universe u

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}
  {T : StatedSurfaceTangle (𝓡∂ 2) S}

/-- **The projection of an edge gluing cuts the tangles transverse to the seam.**  The preimage
of the bands of a stated tangle that is vertically transverse to the seam is the set of bands of
a tangle of the cut surface, and the tangle meets the wall over the seam in finitely many
vertical segments. -/
theorem isTangleCut (h : IsEdgeGluing o₀ o a b pr) (hT : T.IsVerticallyTransverse (pr '' a)) :
    IsTangleCut (S₀ := fun _ : Unit => S₀) (fun _ => pr) (pr '' a) T := by
  have := h.t2Space_source
  exact h.isCutMap.isTangleCut ((StatedTangle.isWallTransverse_iff h.isPreconnected_image T).2 hT)

/-- **The lifts of a transverse tangle are the labellings of its wall ends.**  A stated tangle
that is vertically transverse to the seam of an edge gluing has exactly one lift to the cut
surface for every labelling of its wall ends. -/
theorem existsUnique_mem_lifts (h : IsEdgeGluing o₀ o a b pr)
    (hT : T.IsVerticallyTransverse (pr '' a)) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds (pr '' a) T) Λ) :
    ∃! T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀, T₀ ∈ IsSplittingHom.lifts pr T ∧
      wallLabels (S₀ := fun _ : Unit => S₀) (fun _ => pr) (pr '' a) (fun _ => T₀) = Λ := by
  have := h.t2Space_source
  exact h.isCutMap.existsUnique_mem_lifts
    ((StatedTangle.isWallTransverse_iff h.isPreconnected_image T).2 hT) hΛ

/-- **A transverse tangle has a lift.**  A stated tangle that is vertically transverse to the
seam of an edge gluing has a lift to the cut surface. -/
theorem lifts_nonempty (h : IsEdgeGluing o₀ o a b pr)
    (hT : T.IsVerticallyTransverse (pr '' a)) : (IsSplittingHom.lifts pr T).Nonempty := by
  have := h.t2Space_source
  exact h.isCutMap.lifts_nonempty
    ((StatedTangle.isWallTransverse_iff h.isPreconnected_image T).2 hT)

end Surface.IsEdgeGluing
