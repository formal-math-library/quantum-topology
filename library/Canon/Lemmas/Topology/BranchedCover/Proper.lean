import Canon.Lemmas.BranchedCover.ComponentBasis
import Canon.Lemmas.Links3.Covering.ConsistentComponents
import Canon.Topology.BranchedCover.Basic

/-!
# Proper branched coverings

* `IsBranchedCovering.of_isProperMap_of_hasBasis`, `IsBranchedCovering.of_isProperMap`: proper maps
  that are branched coverings.
* `IsBranchedCovering.continuous`, `IsBranchedCovering.isOpen_connectedComponentIn`: a branched
  covering is continuous, and the components of the preimages of open sets are open.
-/

open Set Topology TopologicalSpace

section

variable {M : Type*} [TopologicalSpace M] {C : Set M}
  (h : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ C))

include h

/-- An open set lies in the closure of its part off `C`, if small neighbourhoods are connected off
`C`. -/
theorem subset_closure_diff_of_exists_isConnected_diff {V : Set M} (hV : IsOpen V) :
    V ⊆ closure (V \ C) := fun y hy => mem_closure_iff_nhds.2 fun U hU => by
  obtain ⟨W, hW, -, -, hWC⟩ := h y _ (Filter.inter_mem hU (hV.mem_nhds hy))
  obtain ⟨z, hz, hzC⟩ := hWC.nonempty
  exact ⟨z, (hW hz).1, (hW hz).2, hzC⟩

/-- A space is locally connected if small neighbourhoods are connected off a set `C`. -/
theorem locallyConnectedSpace_of_exists_isConnected_diff : LocallyConnectedSpace M := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x N hN => ?_
  obtain ⟨V, hVN, hV, hxV, hVC⟩ := h x N hN
  exact ⟨V, hV.mem_nhds hxV, hVC.isPreconnected.subset_closure sdiff_subset
    (subset_closure_diff_of_exists_isConnected_diff h hV), hVN⟩

end

/-- If small neighbourhoods are connected off `C`, the same holds in an open subspace. -/
theorem exists_isConnected_diff_subtype {M : Type*} [TopologicalSpace M] {C O : Set M}
    (h : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ C)) (hO : IsOpen O) (x : O)
    {N : Set O} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ Subtype.val ⁻¹' C) := by
  obtain ⟨V, hVN, hV, hxV, hVC⟩ := h x _ (hO.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hN)
  have hi : Subtype.val '' (Subtype.val ⁻¹' V \ Subtype.val ⁻¹' C : Set O) = V \ C := by
    rw [← preimage_sdiff, Subtype.image_preimage_coe, inter_eq_right]
    exact sdiff_subset.trans (hVN.trans (Subtype.coe_image_subset O N))
  refine ⟨Subtype.val ⁻¹' V, fun y hy => ?_, hV.preimage continuous_subtype_val, hxV,
    image_nonempty.1 (hi ▸ hVC.nonempty),
    IsInducing.subtypeVal.isPreconnected_image.1 (hi ▸ hVC.isPreconnected)⟩
  obtain ⟨z, hz, e⟩ := hVN hy
  exact Subtype.ext e ▸ hz

namespace IsBranchedCovering

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- A proper map from a Hausdorff space is a branched covering over `B` if it is a covering off `B`,
small neighbourhoods are connected off `B` and off its preimage, and the components of the preimages
of open sets are a basis of the topology. -/
theorem of_isProperMap_of_hasBasis [T2Space M] (hp : IsProperMap p) (hs : Function.Surjective p)
    (hcov : IsCoveringMapOn p Bᶜ)
    (hX : ∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B))
    (hM : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B))
    (hb : ∀ x, (𝓝 x).HasBasis (fun U : Set X => IsOpen U ∧ p x ∈ U)
      fun U => connectedComponentIn (p ⁻¹' U) x) : IsBranchedCovering p B :=
  ⟨hs, hcov, fun y _ => hX y _, fun x _ => hM x _, hb, fun hK h =>
    Published3.FoxCompletion.existsUnique_of_isProperMap hp hb ⟨h, hK⟩⟩

/-- A proper map with finite fibres from a Hausdorff space is a branched covering over `B` if it is
a covering off `B` and small neighbourhoods are connected off `B` and off its preimage. -/
theorem of_isProperMap [T2Space M] (hp : IsProperMap p) (hs : Function.Surjective p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (hcov : IsCoveringMapOn p Bᶜ)
    (hX : ∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B))
    (hM : ∀ x, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ p ⁻¹' B)) :
    IsBranchedCovering p B :=
  have := locallyConnectedSpace_of_exists_isConnected_diff hM
  of_isProperMap_of_hasBasis hp hs hcov hX hM fun x =>
    BranchedCover.hasBasis_connectedComponentIn_preimage hp.continuous hp.isClosedMap x (hfin _)

/-- A branched covering is continuous. -/
protected theorem continuous (h : IsBranchedCovering p B) : Continuous p :=
  continuous_iff_continuousAt.2 fun x N hN => by
    obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.1 hN
    exact Filter.mem_map.2 (Filter.mem_of_superset ((h.hasBasis_nhds x).mem_of_mem ⟨hU, hxU⟩)
      ((connectedComponentIn_subset _ _).trans (preimage_mono hUN)))

/-- The components of the preimages of open sets are open. -/
theorem isOpen_connectedComponentIn (h : IsBranchedCovering p B) (x : M) {U : Set X}
    (hU : IsOpen U) : IsOpen (connectedComponentIn (p ⁻¹' U) x) :=
  Published3.FoxCompletion.isOpen_connectedComponentIn h.hasBasis_nhds x hU

end IsBranchedCovering
