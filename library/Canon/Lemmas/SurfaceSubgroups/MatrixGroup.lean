/-
The matrix group of a closed hyperbolic 3-manifold.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.Cocompact

/-!
# The matrix group of a closed hyperbolic 3-manifold

The matrices of `SL(2, ℂ)` whose Möbius transformations belong to the group of a complete
structure on a compact space form a discrete cocompact group that contains `-1` and has no other
element of finite order but `1`, the manifold being orientable or not.

## Main results

* `SurfaceSubgroups.exists_matrixGroup`: the four properties of the preimage.
-/

open scoped MatrixGroups
open Hyperbolic Hyperbolic.UpperHalfSpace Metric

noncomputable section

namespace SurfaceSubgroups

variable {M : Type*} [TopologicalSpace M] (S : CompleteStructure M)

/-- The preimage of the group of a structure is discrete. -/
theorem discreteTopology_comap_moebius : DiscreteTopology (S.Γ.comap moebius) :=
  (discreteTopology_iff_finite_closedBall_inter _).2 fun c r =>
    (S.properlyDiscontinuous c r).subset fun _ hg => ⟨Subgroup.map_comap_le _ _ hg.1, hg.2⟩

/-- The preimage of the group of a structure contains `-1`. -/
theorem neg_one_mem_comap_moebius : -1 ∈ S.Γ.comap moebius := by
  rw [Subgroup.mem_comap, (moebius_eq_one_iff (-1)).2 (Or.inr rfl)]
  exact one_mem _

/-- The preimage of the group of a structure has no torsion but the two central elements. -/
theorem eq_one_or_neg_one_of_isOfFinOrder {g : SL(2, ℂ)} (hg : g ∈ S.Γ.comap moebius)
    (hfin : IsOfFinOrder g) : g = 1 ∨ g = -1 := by
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  refine (moebius_eq_one_iff g).1 ?_
  by_contra hne
  refine S.pow_ne_one (g := ⟨moebius g, hg⟩) (fun h => hne (congrArg Subtype.val h)) hk.ne' ?_
  exact Subtype.ext (by rw [SubmonoidClass.coe_pow, ← map_pow, hgk, map_one]; rfl)

/-- The preimage of the group of a structure on a compact space is cocompact. -/
theorem compactSpace_quotient_comap_moebius [CompactSpace M] :
    CompactSpace (SL(2, ℂ) ⧸ S.Γ.comap moebius) := by
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le basePoint
  obtain ⟨D', hD'⟩ := exists_moebius_cobounded S.Γ.subtype hD
  obtain ⟨K, hKdef⟩ : ∃ K : Set SL(2, ℂ), K = {g : SL(2, ℂ) |
    Complex.normSq (g 0 0) + Complex.normSq (g 0 1) + Complex.normSq (g 1 0) +
      Complex.normSq (g 1 1) ≤ 2 * Real.cosh D'} := ⟨_, rfl⟩
  have hK : IsCompact ((QuotientGroup.mk : SL(2, ℂ) → SL(2, ℂ) ⧸ S.Γ.comap moebius) ''
      ((fun g => g⁻¹) '' K)) :=
    ((hKdef ▸ isCompact_setOf_normSq_entries_le _ : IsCompact K).image continuous_inv).image
      continuous_quotient_mk'
  rw [← isCompact_univ_iff]
  convert hK
  refine (Set.eq_univ_of_forall fun x => ?_).symm
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, B, hB, hd⟩ := hD' (A⁻¹ • basePoint)
  refine ⟨(B⁻¹ * A⁻¹)⁻¹, ⟨B⁻¹ * A⁻¹, ?_, rfl⟩, QuotientGroup.eq.2 ?_⟩
  · rw [hKdef, Set.mem_ofPred_eq, normSq_entries_eq]
    have h : dist basePoint ((B⁻¹ * A⁻¹) • basePoint) ≤ D' := by
      rw [← dist_smul B, ← mul_smul, mul_inv_cancel_left, dist_comm]
      rwa [hB, moebius_apply] at hd
    have := Real.cosh_le_cosh.2 (show |dist basePoint ((B⁻¹ * A⁻¹) • basePoint)| ≤ |D'| by
      rw [abs_of_nonneg dist_nonneg]; exact h.trans (le_abs_self _))
    linarith
  · rw [inv_inv, mul_assoc, inv_mul_cancel, mul_one, Subgroup.mem_comap, map_inv, ← hB]
    exact inv_mem g.2

/-- **The matrix group of a closed hyperbolic 3-manifold.** -/
theorem exists_matrixGroup [CompactSpace M] :
    ∃ Γ : Subgroup SL(2, ℂ), DiscreteTopology Γ ∧ CompactSpace (SL(2, ℂ) ⧸ Γ) ∧ -1 ∈ Γ ∧
      (∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1) ∧ ∀ g ∈ Γ, moebius g ∈ S.Γ :=
  ⟨S.Γ.comap moebius, discreteTopology_comap_moebius S, compactSpace_quotient_comap_moebius S,
    neg_one_mem_comap_moebius S, fun _ => eq_one_or_neg_one_of_isOfFinOrder S, fun _ hg => hg⟩

end SurfaceSubgroups
