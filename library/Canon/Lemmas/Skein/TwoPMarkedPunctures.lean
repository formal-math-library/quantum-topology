/-
2P-marked surfaces are those without a puncture that is a circle.
-/
import Canon.Lemmas.MixedLemmas.Skein.BoundaryCircle
import Canon.Lemmas.Topology.ComponentUnion
import Canon.Skein.BoundaryEdgeSurface.TwoPMarked

/-!
# The punctures of 2P-marked surfaces

The punctures of a marked surface are the components of its boundary without the boundary edges,
and the inner punctures those that are circles. `Skein.BoundaryEdgeSurface.IsTwoPMarked` forbids
boundary components without boundary edges; this forbids exactly the inner punctures.

* `Skein.BoundaryEdgeSurface.isTwoPMarked_iff_punctures`: a marked surface is 2P-marked exactly when
  it is connected, has no inner puncture and has at least two boundary edges.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)} (M : BoundaryEdgeSurface S A)
include M

/-- A boundary edge is a compact connected part of the boundary. -/
theorem isCompact_isConnected_edge {a : Set S} (ha : a ∈ A) :
    IsCompact a ∧ IsConnected a ∧ a ⊆ (𝓡∂ 2).boundary S := by
  obtain ⟨ψ, ⟨hψ, -, -, hb⟩, h⟩ := M.isOrientedEmbedding_param ⟨a, ha⟩
  have hc : Continuous (M.param ⟨a, ha⟩) := by
    rw [funext h]
    exact hψ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have ha := M.range_param ⟨a, ha⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [← show range _ = a from ha]
  · exact isCompact_range hc
  · exact isConnected_range hc
  · rintro _ ⟨t, rfl⟩
    rw [h, hb]
    rfl

omit M in
/-- A component of the boundary of a compact surface is a circle. -/
theorem nonempty_homeomorph_circle {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) :
    Nonempty (connectedComponentIn ((𝓡∂ 2).boundary S) x ≃ₜ Circle) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  exact MixedLemmas.Skein.nonempty_homeomorph_circle_of_isCompact hx
    (Topology.isClosed_connectedComponentIn
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) x).isCompact

/-- **2P-marked surfaces by their punctures.** A marked surface is 2P-marked exactly when it is
connected, has at least two boundary edges, and no component of the boundary without the boundary
edges is a circle. -/
theorem isTwoPMarked_iff_punctures :
    M.IsTwoPMarked ↔ ConnectedSpace S ∧ 2 ≤ A.ncard ∧ ∀ x ∈ (𝓡∂ 2).boundary S \ ⋃₀ A,
      IsEmpty (connectedComponentIn ((𝓡∂ 2).boundary S \ ⋃₀ A) x ≃ₜ Circle) := by
  have := M.finite.to_subtype
  refine and_congr_right fun _ => and_congr one_lt_ncard_iff_nontrivial.symm
    ⟨fun h x hx => ⟨fun e => ?_⟩, fun h x hx => ?_⟩
  · obtain ⟨a, ha, hac⟩ := h x hx.1
    obtain ⟨f⟩ := nonempty_homeomorph_circle hx.1
    set C := connectedComponentIn ((𝓡∂ 2).boundary S) x
    set K := connectedComponentIn ((𝓡∂ 2).boundary S \ ⋃₀ A) x
    have hKC : K ⊆ C := connectedComponentIn_mono x sdiff_subset
    have : LocallyConnectedSpace Circle :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
    have : LocallyConnectedSpace C := f.locallyConnectedSpace
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1
      isPreconnected_connectedComponentIn
    have hU : IsOpen (Subtype.val ⁻¹' (⋃₀ A)ᶜ : Set C) := by
      rw [sUnion_eq_biUnion]
      exact (M.finite.isClosed_biUnion fun a ha =>
        (M.isCompact_isConnected_edge ha).1.isClosed).isOpen_compl.preimage continuous_subtype_val
    have hK : IsClosed K := by
      have : CompactSpace K := e.symm.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    have hKo : IsOpen (Subtype.val ⁻¹' K : Set C) := isOpen_iff_mem_nhds.2 fun y hy => by
      have hyA : y ∈ (Subtype.val ⁻¹' (⋃₀ A)ᶜ : Set C) := (connectedComponentIn_subset _ _ hy).2
      refine Filter.mem_of_superset
        (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyA)) ?_
      rw [← image_subset_iff, show K = _ from connectedComponentIn_eq hy]
      refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hyA, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨connectedComponentIn_subset _ _ z.2, connectedComponentIn_subset _ _ hz⟩
    have hu := IsClopen.eq_univ ⟨hK.preimage continuous_subtype_val, hKo⟩
      ⟨⟨x, mem_connectedComponentIn hx.1⟩, mem_connectedComponentIn hx⟩
    obtain ⟨z, hz⟩ := (M.isCompact_isConnected_edge ha).2.1.nonempty
    exact (connectedComponentIn_subset _ _ (hu.ge (mem_univ (⟨z, hac hz⟩ : C)))).2 ⟨a, ha, hz⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_circle hx
    by_contra! hA
    have hd : Disjoint (⋃₀ A) (connectedComponentIn ((𝓡∂ 2).boundary S) x) := by
      refine disjoint_left.2 fun y ⟨a, ha, hya⟩ hy => hA a ha ?_
      obtain ⟨-, hc, hs⟩ := M.isCompact_isConnected_edge ha
      rw [connectedComponentIn_eq hy]
      exact hc.isPreconnected.subset_connectedComponentIn hya hs
    have he : connectedComponentIn ((𝓡∂ 2).boundary S \ ⋃₀ A) x =
        connectedComponentIn ((𝓡∂ 2).boundary S) x :=
      (connectedComponentIn_mono x sdiff_subset).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx)
          (subset_sdiff.2 ⟨connectedComponentIn_subset _ _, hd.symm⟩))
    exact (h x ⟨hx, fun hxA => disjoint_left.1 hd hxA (mem_connectedComponentIn hx)⟩).false
      (he ▸ e)

end Skein.BoundaryEdgeSurface
