/-
The blueprint of a system of discs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# The blueprint of a system of discs

A system of discs in a coloured oriented manifold gives a blueprint: its core with the
orientation, the components of the boundary of the core as labels, their colours, and for each
band the components of its two ends.

## Main definitions

* `LowDimensionalTopology.DiscSystem.BoundaryPart`, `LowDimensionalTopology.DiscSystem.blueprint`.

## Main results

* `LowDimensionalTopology.DiscSystem.isProper_blueprint`, `LowDimensionalTopology.DiscSystem.isBuilt_blueprint`.
* `LowDimensionalTopology.DiscSystem.exists_mem_boundary_component`: in a connected manifold with boundary
  every component of the core reaches the boundary.
-/

open AlgebraicTopology Set Topology Function
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.DiscSystem

open CylinderPush (Disc)

variable {X ι : Type} [TopologicalSpace X] (D : DiscSystem X)
  (hX : IsTopologicalManifoldWithBoundary 3 X) {col : ι → Set X}

/-- A component of the boundary of the core. -/
abbrev BoundaryPart : Type := ConnectedComponents ↥(manifoldBoundary 3 D.core)

/-- The points of a component of the boundary of the core. -/
def partSet (v : D.BoundaryPart) : Set D.core :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {v})

/-- The end of a band at a side, in the boundary of the core. -/
def endPoint (i : Fin D.num) (s : Bool) (z : Disc) : manifoldBoundary 3 D.core :=
  ⟨⟨D.band (i, z, if s then 1 else -1), D.band_mem_core_iff.2 (by cases s <;> simp)⟩,
    (D.mem_manifoldBoundary_core_iff hX).2
      (Or.inr ⟨(i, z, if s then 1 else -1), by cases s <;> simp, rfl⟩)⟩

/-- The component of an end does not depend on its point. -/
theorem mk_endPoint (i : Fin D.num) (s : Bool) (z : Disc) :
    ConnectedComponents.mk (D.endPoint hX i s z) =
      ConnectedComponents.mk (D.endPoint hX i s rimPoint) := by
  have : PreconnectedSpace Disc :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hc : Continuous (D.endPoint hX i s) :=
    ((D.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _).subtype_mk _
  refine (ConnectedComponents.coe_eq_coe'.2 ?_)
  exact (isPreconnected_range hc).subset_connectedComponent ⟨rimPoint, rfl⟩ ⟨z, rfl⟩

/-- The labels that a band joins. -/
def endLabels (i : Fin D.num) : D.BoundaryPart × D.BoundaryPart :=
  (ConnectedComponents.mk (D.endPoint hX i true rimPoint),
    ConnectedComponents.mk (D.endPoint hX i false rimPoint))

variable [CompactSpace X]

/-- The core is compact. -/
theorem compactSpace_core : CompactSpace D.core :=
  isCompact_iff_compactSpace.1 D.isClosed_core.isCompact

/-- The components of the boundary of a core are finitely many. -/
theorem finite_boundaryPart (hK : IsTopologicalManifoldWithBoundary 3 D.core) :
    Finite D.BoundaryPart := by
  have := D.compactSpace_core
  have := locallyConnectedSpace_manifoldBoundary hK
  have : CompactSpace ↥(manifoldBoundary 3 D.core) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  have : DiscreteTopology D.BoundaryPart := discreteTopology_iff_isOpen_singleton.2 fun v => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  exact finite_of_compact_of_discrete

variable (O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop)
  (colour : D.BoundaryPart → ι)

/-- **The blueprint of a system of discs**, for the colours of the components. -/
def blueprint : Blueprint D.core D.BoundaryPart ι where
  orient := pullbackOrientation (D.coreInteriorMap hX) O
  vert := D.partSet
  colour := colour
  edges := (Finset.univ : Finset (Fin D.num)).val.map (D.endLabels hX)

variable {O colour} (hcolour : ∀ v, D.partSet v ⊆ D.coreColour col (colour v))
include hcolour

/-- **The blueprint is proper.** -/
theorem isProper_blueprint (hK : IsTopologicalManifoldWithBoundary 3 D.core) (hO : IsOrientation O)
    [Finite ι] (hc : IsBoundaryColouring col) : (D.blueprint hX O colour).IsProper where
  compactSpace := D.compactSpace_core
  isManifold := hK
  isOrientation := by
    have := hX.t2Space
    exact hO.pullback (D.isOpenEmbedding_coreInteriorMap hX).isLocalHomeomorph
  isColouring := by
    refine ⟨fun v => ?_, fun v w hvw => ?_, ?_⟩
    · refine Canon.isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
      rw [connectedComponents_preimage_singleton]
      exact isClosed_connectedComponent
    · exact disjoint_image_of_injective Subtype.val_injective
        ((disjoint_singleton.2 hvw).preimage _)
    · ext x
      simp only [mem_iUnion]
      refine ⟨fun ⟨v, y, _, e⟩ => e ▸ y.2, fun hx => ⟨_, ⟨x, hx⟩, rfl, rfl⟩⟩
  isConnected v := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    show IsConnected (Subtype.val '' _)
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  colour_eq := by
    intro e he
    obtain ⟨i, -, rfl⟩ :=
      Multiset.mem_map.1 (show e ∈ Finset.univ.val.map (D.endLabels hX) from he)
    have hcd := D.isBoundaryColouring_coreColour hX hc
    have key : ∀ s, D.base i ∈ col (colour (ConnectedComponents.mk
        (D.endPoint hX i s rimPoint))) := by
      intro s
      have hr : ‖(rimPoint : ℂ)‖ = 1 := by simp [rimPoint]
      rcases hcolour _ ⟨_, rfl, rfl⟩ with h | ⟨p, -, hp, e⟩
      · exact (D.band_mem_iff hc (p := (i, rimPoint, if s then 1 else -1)) hr).1 h
      · have hpe : p = (i, rimPoint, if s then 1 else -1) := D.isOpenEmbedding.injective e
        rw [hpe] at hp
        exact hp
    by_contra hne
    exact disjoint_left.1 (hc.disjoint hne) (key true) (key false)

omit [CompactSpace X] in
/-- **The manifold is built from it.** -/
theorem isBuilt_blueprint (hO : IsOrientation O) : (D.blueprint hX O colour).IsBuilt hX O col := by
  refine ⟨D, Homeomorph.refl _, D.endLabels hX, ?_, fun v => ?_, rfl, fun i z s => ?_⟩
  · rw [show (D.coreInteriorMap hX).comp (interiorMap (Homeomorph.refl D.core)) =
      D.coreInteriorMap hX from ContinuousMap.ext fun _ => rfl]
    exact hasOrientationSign_one_iff.2
      (mapsOrientation_pullbackOrientation_self hO (D.coreInteriorMap_injective hX))
  · rintro _ ⟨x, hx, rfl⟩
    exact hcolour v hx
  · refine ⟨(D.endPoint hX i s z : D.core), ⟨D.endPoint hX i s z, ?_, rfl⟩, rfl⟩
    cases s <;> exact D.mk_endPoint hX i _ z

omit hcolour [CompactSpace X] in
include hX in
/-- **Every component of the core reaches the boundary of the core**, if the manifold is connected
and has boundary. -/
theorem exists_mem_boundary_component [PreconnectedSpace X] [LocallyConnectedSpace D.core]
    (hb : (manifoldBoundary 3 X).Nonempty) (x : D.core) :
    ∃ v, (connectedComponent x ∩ D.partSet v).Nonempty := by
  have := hX.t2Space
  by_contra! hno
  have hoff : ∀ y ∈ connectedComponent x, y ∉ manifoldBoundary 3 D.core := fun y hy hyb =>
    eq_empty_iff_forall_notMem.1 (hno (ConnectedComponents.mk ⟨y, hyb⟩)) y
      ⟨hy, ⟨y, hyb⟩, rfl, rfl⟩
  let C : Set X := Subtype.val '' connectedComponent x
  have hclosed : IsClosed C :=
    D.isClosed_core.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hopen : IsOpen C := by
    obtain ⟨U, hU, hUC⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := x))
    have hband : IsClosed (D.band '' {p | p.2.2 ∈ Icc (-1 : ℝ) 1}) :=
      (D.isCompact_band_image isCompact_Icc).isClosed
    have hCeq : C = U ∩ (D.band '' {p | p.2.2 ∈ Icc (-1 : ℝ) 1})ᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨(hUC.symm ▸ hy :), ?_⟩
        rintro ⟨p, hp, e⟩
        have h1 : |p.2.2| = 1 := (abs_le.2 hp).antisymm (D.band_mem_core_iff.1 (e ▸ y.2))
        exact hoff y hy ((D.mem_manifoldBoundary_core_iff hX).2 (Or.inr ⟨p, h1, e⟩))
      · rintro y ⟨hyU, hyB⟩
        have hyc : y ∈ D.core := fun ⟨p, hp, e⟩ =>
          hyB ⟨p, abs_le.1 (show |p.2.2| < 1 from hp).le, e⟩
        exact ⟨⟨y, hyc⟩, hUC.subset hyU, rfl⟩
    rw [hCeq]
    exact hU.inter hband.isOpen_compl
  obtain ⟨b, hb⟩ := hb
  obtain ⟨y, hy, e⟩ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, x, mem_connectedComponent, rfl⟩ :
    C = univ).symm.subset (mem_univ b)
  exact hoff y hy ((D.mem_manifoldBoundary_core_iff hX).2 (Or.inl (e ▸ hb)))

end LowDimensionalTopology.DiscSystem
