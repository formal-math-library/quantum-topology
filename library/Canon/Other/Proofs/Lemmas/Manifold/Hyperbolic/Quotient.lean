import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Topology.Homotopy.Lifting

/-!
# Quotients of hyperbolic three-space

The projection to a hyperbolic manifold is a covering; so such a manifold is connected, locally
Euclidean, and never compact and simply connected. All the notions are invariant under
homeomorphisms.
-/

noncomputable section

open MeasureTheory Set Topology

namespace Canon

open UpperHalfSpace3

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

theorem IsUniformizingGroup.congr (h : IsUniformizingGroup Γ X)
    (φ : X ≃ₜ Y) : IsUniformizingGroup Γ Y :=
  ⟨h.properlyDiscontinuous, h.eq_one_of_smul_eq,
    h.nonempty_homeomorph.map fun ψ => φ.symm.trans ψ⟩

theorem IsHyperbolicThreeManifold.congr (h : IsHyperbolicThreeManifold X) (φ : X ≃ₜ Y) :
    IsHyperbolicThreeManifold Y :=
  let ⟨Γ, hΓ⟩ := h
  ⟨Γ, hΓ.congr φ⟩

theorem HasHyperbolicVolume.congr {v : ℝ} (h : HasHyperbolicVolume X v) (φ : X ≃ₜ Y) :
    HasHyperbolicVolume Y v :=
  let ⟨hv, Γ, hΓ, s, hs⟩ := h
  ⟨hv, Γ, hΓ.congr φ, s, hs⟩

theorem HasHyperbolicVolume.isHyperbolicThreeManifold {v : ℝ} (h : HasHyperbolicVolume X v) :
    IsHyperbolicThreeManifold X :=
  let ⟨_, Γ, hΓ, _⟩ := h
  ⟨Γ, hΓ⟩

namespace IsUniformizingGroup

variable (h : IsUniformizingGroup Γ X)

include h in
theorem exists_isCoveringMap :
    ∃ q : UpperHalfSpace3 → X, IsCoveringMap q ∧ Function.Surjective q ∧
      ∀ p p', q p = q p' ↔ p ∈ MulAction.orbit Γ p' := by
  obtain ⟨φ⟩ := h.nonempty_homeomorph
  have := h.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 h.eq_one_of_smul_eq
  have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  exact ⟨_, hq.isCoveringMap, hq.surjective, fun p p' => hq.apply_eq_iff_mem_orbit⟩

include h in
theorem connectedSpace : ConnectedSpace X := by
  obtain ⟨q, hq, hs, -⟩ := h.exists_isCoveringMap
  exact hs.connectedSpace hq.continuous

include h in
theorem manifoldInterior_eq_univ : manifoldInterior 3 X = univ := by
  obtain ⟨q, hq, hs, -⟩ := h.exists_isCoveringMap
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p, rfl⟩ := hs x
  obtain ⟨e, he, hqe⟩ := hq.isLocalHomeomorph p
  refine ⟨e.symm.trans (isOpenEmbedding_toEuclidean.toOpenPartialHomeomorph _), ?_⟩
  simp [hqe ▸ e.map_source he]

include h in
/-- A compact simply connected space is no hyperbolic manifold. -/
theorem not_compact_simplyConnected [CompactSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] : False := by
  obtain ⟨q, hq, hs, -⟩ := h.exists_isCoveringMap
  obtain ⟨p₀, -⟩ := hs (Classical.arbitrary X)
  obtain ⟨σ, ⟨hσ₀, hσ⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts (ContinuousMap.id X) (q p₀) p₀ rfl
  have hsec : ∀ x, q (σ x) = x := fun x => congrFun hσ x
  have hopen : IsOpen (range σ) := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨e, he, rfl⟩ := hq.isLocalHomeomorph (σ x)
    refine ⟨e.source ∩ e ⁻¹' (σ ⁻¹' e.source), fun y ⟨hy, hy'⟩ => ⟨e y, ?_⟩,
      e.continuousOn.isOpen_inter_preimage e.open_source (e.open_source.preimage σ.continuous),
      he, ?_⟩
    · exact e.injOn hy' hy (hsec _)
    · simpa [hsec] using he
  have hclopen : IsClopen (range σ) := ⟨(isCompact_range σ.continuous).isClosed, hopen⟩
  have := hclopen.eq_univ ⟨_, ⟨q p₀, rfl⟩⟩
  exact noncompactSpace.noncompact_univ (this ▸ isCompact_range σ.continuous)

end IsUniformizingGroup

theorem isUniformizingGroup_bot :
    IsUniformizingGroup (⊥ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
      UpperHalfSpace3 where
  properlyDiscontinuous := ⟨fun _ _ => Set.toFinite _⟩
  eq_one_of_smul_eq γ _ _ := Subsingleton.elim _ _
  nonempty_homeomorph := by
    let q : UpperHalfSpace3 → MulAction.orbitRel.Quotient
      (⊥ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) UpperHalfSpace3 := Quotient.mk''
    have hinj : Function.Injective q := fun a b hab => by
      obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' hab)
      change γ • b = b
      rw [Subsingleton.elim γ 1, one_smul]
    exact ⟨(Equiv.ofBijective q ⟨hinj, Quotient.mk''_surjective⟩).toHomeomorphOfContinuousOpen
      continuous_quotient_mk' isOpenMap_quotient_mk'_mul⟩

end Canon
