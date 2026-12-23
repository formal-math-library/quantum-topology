import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicGroup

/-!
# The open solid torus has no hyperbolic structure of finite volume

A uniformizing group is a quotient of the fundamental group, so it is cyclic when that group is, and
then its covolume is infinite.
-/

noncomputable section

open MeasureTheory Set Topology

namespace Canon

open UpperHalfSpace3

theorem UpperHalfSpace3.pathConnectedSpace : PathConnectedSpace UpperHalfSpace3 := by
  have hne : (range toEuclidean).Nonempty := ⟨_, default, rfl⟩
  have := isPathConnected_iff_pathConnectedSpace.1
    (convex_range_toEuclidean.isPathConnected hne)
  exact isOpenEmbedding_toEuclidean.isEmbedding.toHomeomorph.symm.surjective.pathConnectedSpace
    (Homeomorph.continuous _)

variable {X : Type*} [TopologicalSpace X]

theorem IsUniformizingGroup.exists_eq_zpowers
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (h : IsUniformizingGroup Γ X) (x : X)
    (hcyc : ∃ t : FundamentalGroup X x, ∀ γ, γ ∈ Subgroup.zpowers t) :
    ∃ e, Γ = Subgroup.zpowers e := by
  obtain ⟨t, ht⟩ := hcyc
  obtain ⟨φ⟩ := h.nonempty_homeomorph
  have := h.properlyDiscontinuous
  have := UpperHalfSpace3.pathConnectedSpace
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 h.eq_one_of_smul_eq
  have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  obtain ⟨p, hp⟩ := hq.surjective x
  set e₀ : (φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)) ⁻¹' {x} := ⟨p, hp⟩
  refine ⟨(hq.fundamentalGroupToMulOpposite e₀ t).unop.1, le_antisymm (fun γ hγ => ?_) ?_⟩
  · obtain ⟨σ, hσ⟩ := hq.fundamentalGroupToMulOpposite_surjective e₀ (MulOpposite.op ⟨γ, hγ⟩)
    obtain ⟨n, rfl⟩ := ht σ
    have h' := congrArg (fun g => (MulOpposite.unop g).1) hσ
    simp only [map_zpow, MulOpposite.unop_zpow, MulOpposite.unop_op, Subgroup.coe_zpow] at h'
    exact ⟨n, h'⟩
  · rw [Subgroup.zpowers_le]
    exact SetLike.coe_mem _

/-- `S¹ × ℂ` has no hyperbolic volume. -/
theorem not_hasHyperbolicVolume_circle_prod_complex (v : ℝ) :
    ¬HasHyperbolicVolume (Circle × ℂ) v := by
  rintro ⟨-, Γ, hΓ, s, hs, hv⟩
  obtain ⟨e, rfl⟩ := hΓ.exists_eq_zpowers (1, 0) ⟨_, mem_zpowers_coreClass⟩
  rw [hΓ.not_hasFiniteCovolume_zpowers hs] at hv
  exact ENNReal.ofReal_ne_top hv.symm

/-- The complement of the round circle has no hyperbolic volume. -/
theorem not_hasHyperbolicVolume_standardCircle_compl (v : ℝ) :
    ¬HasHyperbolicVolume ↥standardCircleᶜ v := fun h =>
  not_hasHyperbolicVolume_circle_prod_complex v (h.congr standardCircleComplHomeomorph.symm)

end Canon
