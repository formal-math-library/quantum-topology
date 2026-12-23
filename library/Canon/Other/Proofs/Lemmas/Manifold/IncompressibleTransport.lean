import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Incompressible surfaces under homeomorphisms of the ambient manifold
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

theorem IsPi1Injective.image (h : IsPi1Injective S) (e : M ≃ₜ N) : IsPi1Injective (e '' S) := by
  intro y p q hpq
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with
  | mk δ =>
  let i := e.image S
  have h' : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val) :=
    Path.Homotopic.Quotient.eq.1 hpq
  have h'' := h'.map ⟨e.symm, e.symm.continuous⟩
  obtain ⟨H⟩ : (γ.map i.symm.continuous).Homotopic (δ.map i.symm.continuous) :=
    Path.Homotopic.Quotient.eq.1
      (@h (i.symm y) (Path.Homotopic.Quotient.mk (γ.map i.symm.continuous))
      (Path.Homotopic.Quotient.mk (δ.map i.symm.continuous)) (Path.Homotopic.Quotient.eq.2 h''))
  exact Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => i (H q)
    continuous_toFun := i.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congrArg i (H.apply_zero t)).trans (i.apply_symm_apply _)
    map_one_left := fun t => (congrArg i (H.apply_one t)).trans (i.apply_symm_apply _)
    prop' := fun s t ht => (congrArg i (H.prop' s t ht)).trans (i.apply_symm_apply _) }⟩

/-- A homeomorphism carries the condition at the boundary on one path to its image. -/
private theorem exists_boundary_path_image (e : M ≃ₜ N) {a b : e '' S}
    (ha : a ∈ manifoldBoundary 2 (e '' S)) (hb : b ∈ manifoldBoundary 2 (e '' S)) (α : Path a b)
    (hβ : ∃ β : Path (a : N) b, (∀ t, β t ∈ manifoldBoundary 3 N) ∧
      (α.map continuous_subtype_val).Homotopic β)
    (h : ∀ a' b' : S, a' ∈ manifoldBoundary 2 S → b' ∈ manifoldBoundary 2 S → ∀ α' : Path a' b',
      (⇑α' = (e.image S).symm ∘ α) →
      (∃ β' : Path (a' : M) b', (∀ t, β' t ∈ manifoldBoundary 3 M) ∧
        (α'.map continuous_subtype_val).Homotopic β') →
      ∃ β' : Path a' b', (∀ t, β' t ∈ manifoldBoundary 2 S) ∧ α'.Homotopic β') :
    ∃ β : Path a b, (∀ t, β t ∈ manifoldBoundary 2 (e '' S)) ∧ α.Homotopic β := by
  obtain ⟨β, hβ, hαβ⟩ := hβ
  let i := e.image S
  have hbd : ∀ x, x ∈ manifoldBoundary 2 (e '' S) → i.symm x ∈ manifoldBoundary 2 S := fun x hx =>
    image_manifoldBoundary (n := 2) i.symm ▸ mem_image_of_mem _ hx
  obtain ⟨β', hβ', ⟨H⟩⟩ := h (i.symm a) (i.symm b) (hbd a ha) (hbd b hb)
    (α.map i.symm.continuous) rfl
    ⟨β.map e.symm.continuous,
      fun t => image_manifoldBoundary (n := 3) e.symm ▸ mem_image_of_mem _ (hβ t),
      hαβ.map ⟨e.symm, e.symm.continuous⟩⟩
  refine ⟨(β'.map i.continuous).cast (i.apply_symm_apply a).symm (i.apply_symm_apply b).symm,
    fun t => image_manifoldBoundary (n := 2) i ▸ mem_image_of_mem _ (hβ' t), ⟨{
    toFun := fun q => i (H q)
    continuous_toFun := i.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congrArg i (H.apply_zero t)).trans (i.apply_symm_apply _)
    map_one_left := fun t => congrArg i (H.apply_one t)
    prop' := fun s t ht => (congrArg i (H.prop' s t ht)).trans (i.apply_symm_apply _) }⟩⟩

theorem IsBoundaryIncompressible.image (h : IsBoundaryIncompressible S) (e : M ≃ₜ N) :
    IsBoundaryIncompressible (e '' S) :=
  ⟨h.properlyEmbedded.image e, fun _ _ ha hb α hα hβ =>
    exists_boundary_path_image e ha hb α hβ fun a' b' ha' hb' α' he =>
      h.exists_boundary_path a' b' ha' hb' α' (he ▸ (e.image S).symm.injective.comp hα)⟩

theorem IsBoundaryPi1Injective.image (h : IsBoundaryPi1Injective S) (e : M ≃ₜ N) :
    IsBoundaryPi1Injective (e '' S) := fun _ _ ha hb α hβ =>
  exists_boundary_path_image e ha hb α hβ fun a' b' ha' hb' α' _ => h a' b' ha' hb' α'

theorem IsIncompressible.image (h : IsIncompressible S) (e : M ≃ₜ N) :
    IsIncompressible (e '' S) := by
  have hc : ∀ x ∈ S, connectedComponentIn (e '' S) (e x) = e '' connectedComponentIn S x :=
    fun x hx => (e.image_connectedComponentIn hx).symm
  refine ⟨h.properlyEmbedded.image e, h.isPi1Injective.image e, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hc x hx]
    exact ⟨fun g => (h.not_sphere x hx).false ((e.image _).trans g)⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hc x hx]
    exact ⟨fun g => (h.not_projectivePlane x hx).false ((e.image _).trans g)⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hc x hx]
    rintro ⟨g⟩ hp
    refine h.not_boundaryParallel_disc x hx ⟨(e.image _).trans g⟩ ?_
    simpa [← image_comp] using hp.image e.symm

end Canon
