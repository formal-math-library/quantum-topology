/-
A stable line of weight zero in a representation of the restricted quantum group is invariant.
-/
import Canon.Lemmas.Tilting.General.Weights
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.Tilting.TrivialModule

/-!
# Invariant lines

* `QuantumGroup.TypeAVector.rep_eq_counit_smul`: a line of weight zero stable under the restricted
  quantum group of a Cartan datum is invariant, as the generators shift weights.
-/

universe u v

noncomputable section

namespace QuantumGroup.TypeAVector

variable {I : Type v} {C : CartanDatum I} {k : Type u} [Field k] {ζ : kˣ}

/-- **A stable line of weight zero is invariant.** -/
theorem rep_eq_counit_smul {V : Type*} [AddCommGroup V] [Module k V] [Algebra ℚ k]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} {ω : V}
    (hwt : ω ∈ RestrictedUq.weightSpace ρ 0) (hline : ∀ a, ∃ c : k, ρ a ω = c • ω)
    (u : RestrictedUq (RootDatum.rootLattice C) k ζ) :
    ρ u ω = Coalgebra.counit (R := k) u • ω := by
  have hshift : ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ) (y : I → ℤ),
      ρ a ω ∈ RestrictedUq.weightSpace ρ y → y ≠ 0 → ρ a ω = 0 := by
    intro a y hy hy0
    by_contra h0
    obtain ⟨c, hc⟩ := hline a
    exact hy0 (RestrictedUq.eq_of_mem_weightSpace_of_mem_weightSpace hy
      (hc ▸ Submodule.smul_mem _ c hwt) h0)
  let S : Subalgebra k (RestrictedUq (RootDatum.rootLattice C) k ζ) :=
    { carrier := {a | ρ a ω = Coalgebra.counit (R := k) a • ω}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, Bialgebra.counit_mul,
          mul_comm]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq]
        rw [AlgHom.commutes, Module.algebraMap_end_apply, Bialgebra.counit_algebraMap] }
  suffices hS : u ∈ S from hS
  refine Algebra.adjoin_le (S := S) ?_ ((RestrictedUq.adjoin_generators
    (RootDatum.rootLattice C) k ζ).ge Algebra.mem_top)
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨μ, rfl⟩)
  · dsimp only; show ρ _ ω = _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [RestrictedUq.E_zero, map_one, Bialgebra.counit_one, one_smul]
      rfl
    · rw [RestrictedUq.counit_E, if_neg hr.ne', zero_smul]
      refine hshift _ _ (RestrictedUq.E_apply_mem_weightSpace_add hwt i r) fun h => ?_
      have h' := congrFun h i
      simp only [Pi.zero_apply, C.cartan_diag, zero_add] at h'
      omega
  · dsimp only; show ρ _ ω = _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [RestrictedUq.F_zero, map_one, Bialgebra.counit_one, one_smul]
      rfl
    · rw [RestrictedUq.counit_F, if_neg hr.ne', zero_smul]
      refine hshift _ _ (RestrictedUq.F_apply_mem_weightSpace_sub hwt i r) fun h => ?_
      have h' := congrFun h i
      simp only [Pi.zero_apply, C.cartan_diag, zero_sub] at h'
      omega
  · show ρ _ ω = _
    rw [RestrictedUq.counit_K, one_smul, RestrictedUq.K_apply_of_mem_weightSpace hwt]
    simp [CartanDatum.weight, Finsupp.sum]

end QuantumGroup.TypeAVector
