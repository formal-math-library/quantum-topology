import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The universal covering of a component of a 3-manifold

Each component of a 3-manifold has a simply connected covering, and it covers the manifold with
empty fibres off the component.
-/

open Set Filter Topology
open scoped Manifold

namespace Canon.SphereTheorem

universe u

/-- A simply connected covering of a manifold whose image is the component of a point. -/
theorem exists_cover {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (x : M) : ∃ (X : Type u) (_ : TopologicalSpace X) (p : X → M), IsCoveringMap p ∧
      range p = connectedComponent x ∧ SimplyConnectedSpace X ∧ LocallyPathConnectedSpace X := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  set C := connectedComponent x
  have hC : IsClopen C := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have := hC.2.locallyPathConnectedSpace
  have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨X, _, q, hq, hqs, _, _⟩ := exists_simplyConnected_covering (X := C) fun c ↦ by
    obtain ⟨N, hNC, hN, hcN, hs⟩ :=
      exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) (c : M) _ (hC.2.mem_nhds c.2)
    have := hs.simplyConnectedSpace
    refine ⟨Subtype.val ⁻¹' N, (hN.preimage continuous_subtype_val).mem_nhds hcN, fun a l hl ↦ ?_⟩
    have ha : (a : M) ∈ N := hl ⟨0, l.source⟩
    let l' : Path (⟨a, ha⟩ : N) ⟨a, ha⟩ :=
      { toFun := fun t ↦ ⟨l t, hl ⟨t, rfl⟩⟩
        source' := Subtype.ext (congrArg (fun c : C ↦ (c : M)) l.source)
        target' := Subtype.ext (congrArg (fun c : C ↦ (c : M)) l.target) }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨Set.inclusion hNC, continuous_inclusion hNC⟩
  refine ⟨X, inferInstance, fun z ↦ (q z : M), ?_, ?_, inferInstance, inferInstance⟩
  · intro y
    by_cases hy : y ∈ C
    · exact ((hq ⟨y, hy⟩).subtypeVal_comp _ hC.2).to_isEvenlyCovered_preimage
    · have hempty : (fun z ↦ (q z : M)) ⁻¹' Cᶜ = ∅ := eq_empty_of_forall_notMem fun z hz ↦
        hz (q z).2
      have : IsEmpty ((fun z ↦ (q z : M)) ⁻¹' {y}) := ⟨fun z ↦ hy (z.2 ▸ (q z.1).2)⟩
      exact IsEvenlyCovered.of_preimage_eq_empty _ (hC.1.isOpen_compl.mem_nhds hy) hempty
  · rw [show (fun z ↦ (q z : M)) = Subtype.val ∘ q from rfl, range_comp, hqs.range_eq, image_univ,
      Subtype.range_coe]

end Canon.SphereTheorem
