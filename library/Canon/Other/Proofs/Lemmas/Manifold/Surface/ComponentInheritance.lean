import Canon.Other.Proofs.Lemmas.Manifold.NotSufficientlyLarge
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SeamUnion
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective

/-!
# Properties that pass to the components of a surface

A component of a surface is open and closed in it, so it inherits two-sidedness, proper embedding
and boundary π₁-injectivity.

## Main results

* `Canon.IsTwoSided.connectedComponentIn`
* `Canon.IsTwoSided.isProperlyEmbeddedSurface_connectedComponentIn`
* `Canon.IsBoundaryPi1Injective.connectedComponentIn`
-/

noncomputable section

open Set Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M} {x : M}

/-- The inclusion of a component of a surface into the surface is an open embedding. -/
theorem IsTopologicalManifoldWithBoundary.isOpenEmbedding_inclusion_component
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hx : x ∈ S) :
    IsOpenEmbedding (inclusion (connectedComponentIn_subset S x)) := by
  obtain ⟨-, f, hf, hfy, -⟩ := exists_component_embedding hS ⟨x, hx⟩
  rwa [show inclusion (connectedComponentIn_subset S x) = f from
    funext fun y => Subtype.ext (hfy y).symm]

/-- A component of a surface is a surface. -/
theorem IsTopologicalManifoldWithBoundary.connectedComponentIn
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hx : x ∈ S) :
    IsTopologicalManifoldWithBoundary 2 (connectedComponentIn S x) :=
  hS.of_isOpenEmbedding (hS.isOpenEmbedding_inclusion_component hx)

/-- A component of a two-sided surface is two-sided. -/
theorem IsTwoSided.connectedComponentIn (h : IsTwoSided S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hx : x ∈ S) :
    IsTwoSided (connectedComponentIn S x) :=
  h.of_isOpen_preimage (connectedComponentIn_subset S x) (by
    have := (hS.isOpenEmbedding_inclusion_component hx).isOpen_range
    rwa [range_inclusion] at this)

/-- A component of a closed two-sided surface is properly embedded. -/
theorem IsTwoSided.isProperlyEmbeddedSurface_connectedComponentIn (h : IsTwoSided S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hc : IsClosed S) (hx : x ∈ S) :
    IsProperlyEmbeddedSurface (_root_.connectedComponentIn S x) :=
  (h.connectedComponentIn hS hx).isProperlyEmbeddedSurface
    (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hc x) (hS.connectedComponentIn hx)

/-- A component of a boundary π₁-injective surface is boundary π₁-injective. -/
theorem IsBoundaryPi1Injective.connectedComponentIn (h : IsBoundaryPi1Injective S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hx : x ∈ S) :
    IsBoundaryPi1Injective (connectedComponentIn S x) := by
  set C := _root_.connectedComponentIn S x
  have hι := hS.isOpenEmbedding_inclusion_component hx
  have hb : ∀ y : C, y ∈ manifoldBoundary 2 C ↔
      inclusion (connectedComponentIn_subset S x) y ∈ manifoldBoundary 2 S := fun y =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding hι y).symm
  intro a b ha hb' α hβ
  obtain ⟨γ, hγ, ⟨F⟩⟩ := h _ _ ((hb a).1 ha) ((hb b).1 hb') (α.map hι.continuous) hβ
  have hmem : ∀ q, (F q : M) ∈ C := fun q => by
    refine (connectedComponentIn_eq a.2).ge ?_
    refine (isPreconnected_range (f := fun q => (F q : M))
      (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
      ⟨(0, 0), ?_⟩ (range_subset_iff.2 fun q => (F q).2) ⟨q, rfl⟩
    simp
  let δ : Path a b :=
    { toFun := fun t => ⟨γ t, by simpa using hmem (1, t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg Subtype.val γ.source :)
      target' := Subtype.ext (congrArg Subtype.val γ.target :) }
  refine ⟨δ, fun t => (hb _).2 (hγ t), ⟨{
    toFun := fun q => ⟨F q, hmem q⟩
    continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext (congrArg Subtype.val (F.apply_zero t) :)
    map_one_left := fun t => Subtype.ext (congrArg Subtype.val (F.apply_one t) :)
    prop' := fun t s hs => Subtype.ext (congrArg Subtype.val (F.prop' t s hs) :) }⟩⟩

end Canon

end
