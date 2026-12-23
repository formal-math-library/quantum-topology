import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm

/-!
# Components under a surgery inside a bordism

A component of a bordism that misses the cores of the tubes of a surgery goes onto a component of
the surgered bordism.

## Main results

* `Canon.Bordism.IsSurgeryAlong.isOpen_image`
* `Canon.Bordism.IsSurgeryAlong.image_connectedComponent`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier}
  {ψ : W.carrier → W'.carrier}

/-- Off the cores the gluing map is open. -/
theorem isOpen_image (h : W.IsSurgeryAlong W' τ σ ψ) {O : Set W.carrier} (hO : IsOpen O)
    (hsub : O ⊆ (⋃ i, coreCircle (τ i))ᶜ) : IsOpen (ψ '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hΦp, hΦ⟩ := h.isLocalDiffeomorphAt (hsub hp)
  have hmem : Φ p ∈ Φ '' (Φ.source ∩ O) := mem_image_of_mem _ ⟨hΦp, hp⟩
  rw [hΦ hΦp]
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_source_inter hO).mem_nhds hmem) ?_
  rintro _ ⟨q, ⟨hq, hqO⟩, rfl⟩
  exact ⟨q, hqO, hΦ hq⟩

/-- A component that misses the cores goes onto a component. -/
theorem image_connectedComponent (h : W.IsSurgeryAlong W' τ σ ψ) {p : W.carrier}
    (hp : Disjoint (connectedComponent p) (⋃ i, coreCircle (τ i))) :
    ψ '' connectedComponent p = connectedComponent (ψ p) := by
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanHalfSpace 1))
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1))
      W.carrier
  have hc : ContinuousOn ψ (connectedComponent p) :=
    h.gluing.contMDiffOn.continuousOn.mono fun q hq hm => disjoint_left.1 hp hq hm
  have hsub : connectedComponent p ⊆ (⋃ i, coreCircle (τ i))ᶜ :=
    fun q hq hm => disjoint_left.1 hp hq hm
  refine Subset.antisymm ((isPreconnected_connectedComponent.image _ hc).subset_connectedComponent
    (mem_image_of_mem _ mem_connectedComponent)) ?_
  exact IsClopen.connectedComponent_subset
    ⟨((isClosed_connectedComponent.isCompact).image_of_continuousOn hc).isClosed,
      h.isOpen_image isOpen_connectedComponent hsub⟩ (mem_image_of_mem _ mem_connectedComponent)

end Canon.Bordism.IsSurgeryAlong

end
