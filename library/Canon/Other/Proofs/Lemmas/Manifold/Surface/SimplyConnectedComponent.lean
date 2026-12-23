import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Components of π₁-injective surfaces in simply connected spaces

Each component of a compact π₁-injective surface in a simply connected space is a compact simply
connected surface, whose boundary is its part of the boundary of the surface.
-/

noncomputable section

open Set Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A component of a surface, seen inside the surface, embeds openly. -/
theorem exists_component_embedding {S : Set M} (hS : IsTopologicalManifoldWithBoundary 2 S)
    (x : S) :
    LocallyPathConnectedSpace S ∧ ∃ f : connectedComponentIn S x → S,
      IsOpenEmbedding f ∧ (∀ y, (f y : M) = y) ∧ range f = connectedComponent x := by
  choose e he using hS.exists_chart
  let : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun y => mem_range_self y }
  have hl : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  refine ⟨hl, fun y => ⟨y, connectedComponentIn_subset _ _ y.2⟩, ?_, fun _ => rfl, ?_⟩
  · refine ⟨IsEmbedding.subtypeVal.codRestrict _ _, ?_⟩
    convert isOpen_connectedComponent (x := x) using 1
    exact range_component x
  · exact range_component x
where
  range_component {S : Set M} (x : S) :
      range (fun y : connectedComponentIn S x =>
        (⟨y, connectedComponentIn_subset _ _ y.2⟩ : S)) = connectedComponent x := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz, hzy⟩ :=
        (connectedComponentIn_eq_image x.2).subset y.2
      obtain rfl : z = ⟨y, connectedComponentIn_subset _ _ y.2⟩ := Subtype.ext hzy
      exact hz
    · intro hz
      exact ⟨⟨z, (connectedComponentIn_eq_image x.2).symm.subset ⟨z, hz, rfl⟩⟩, rfl⟩

/-- In a simply connected space the components of a compact π₁-injective surface are compact
simply connected surfaces. -/
theorem IsPi1Injective.component_simplyConnected [SimplyConnectedSpace M] {S : Set M}
    (hinj : IsPi1Injective S) (hS : IsTopologicalManifoldWithBoundary 2 S) (hc : IsCompact S)
    {x : M} (hx : x ∈ S) :
    IsTopologicalManifoldWithBoundary 2 (connectedComponentIn S x) ∧
      CompactSpace (connectedComponentIn S x) ∧
      SimplyConnectedSpace (connectedComponentIn S x) ∧
      ∀ y : connectedComponentIn S x, y ∈ manifoldBoundary 2 (connectedComponentIn S x) ↔
        (⟨y, connectedComponentIn_subset _ _ y.2⟩ : S) ∈ manifoldBoundary 2 S := by
  obtain ⟨hl, f, hf, hfy, hfr⟩ := exists_component_embedding hS ⟨x, hx⟩
  have hC := hS.of_isOpenEmbedding hf
  have : CompactSpace S := isCompact_iff_compactSpace.1 hc
  have : CompactSpace (connectedComponentIn S x) :=
    isCompact_univ_iff.1 (hf.isEmbedding.isInducing.isCompact_iff.2 (by
      rw [image_univ, hfr]; exact isClosed_connectedComponent.isCompact))
  have : PathConnectedSpace (connectedComponentIn S x) := by
    have : LocallyPathConnectedSpace (connectedComponentIn S x) := hf.locallyPathConnectedSpace
    have : ConnectedSpace (connectedComponentIn S x) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨hC, inferInstance, simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun a γ => ?_⟩, fun y => ?_⟩
  · obtain ⟨H⟩ : (γ.map hf.continuous).Homotopic (Path.refl (f a)) :=
      hinj.homotopic_of_simplyConnected _ _
    have hsub : ∀ p, H p ∈ range f := fun p => by
      rw [hfr]
      have hp := (isPreconnected_range H.continuous).subset_connectedComponent
        (⟨(0, 0), by simp⟩ : f a ∈ range H) ⟨p, rfl⟩
      have ha : f a ∈ connectedComponent (⟨x, hx⟩ : S) := hfr.subset ⟨a, rfl⟩
      exact connectedComponent_eq ha ▸ hp
    let e := hf.isEmbedding.toHomeomorph
    let K : C(unitInterval × unitInterval, connectedComponentIn S x) :=
      ⟨fun p => e.symm ⟨H p, hsub p⟩, e.symm.continuous.comp (H.continuous.subtype_mk _)⟩
    have key : ∀ (b : connectedComponentIn S x) p, H p = f b → K p = b := fun b p hp => by
      show e.symm ⟨H p, hsub p⟩ = b
      rw [e.symm_apply_eq]
      exact Subtype.ext hp
    exact ⟨⟨⟨K, fun t => key _ _ (by simp), fun t => key _ _ (by simp)⟩, fun t s hs => by
      have h1 := H.prop t s hs
      show K (t, s) = γ s
      exact key _ _ h1⟩⟩
  · rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hf]
    rw [show f y = (⟨y, connectedComponentIn_subset _ _ y.2⟩ : S) from Subtype.ext (hfy y)]

end Canon
