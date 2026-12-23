import Canon.LinearAlgebra.RootSystem.Parity


noncomputable section

namespace RootPairing.Base
variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
variable {P : RootDatum ι M N} [P.IsReduced] (b : P.Base)

open Classical in
theorem toLinearMap_twoRho_coroot_of_mem_support {j : ι} (hj : j ∈ b.support) :
    P.toLinearMap b.twoRho (P.coroot j) = 2 := by
  set S := (Finset.univ.filter b.IsPos).erase j with hS
  have hjpos : b.IsPos j := isPos_of_mem_support hj
  have hσS : ∀ i ∈ S, P.reflectionPerm j i ∈ S := by
    intro i hi
    simp only [hS, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨fun h => ?_, hi.2.reflectionPerm hj hi.1⟩
    have hi' : i = P.reflectionPerm j j := by
      apply (P.reflectionPerm j).injective
      rw [h, reflectionPerm_self]
    have hneg : b.height (P.reflectionPerm j j) = -1 := by
      let := P.indexNeg
      exact (b.height_reflectionPerm_self j).trans (by rw [height_one_of_mem_support hj])
    have := hi.2
    rw [hi', isPos_iff, hneg] at this
    omega
  have hsum : ∑ i ∈ S, P.root (P.reflectionPerm j i) = ∑ i ∈ S, P.root i :=
    Finset.sum_nbij' (P.reflectionPerm j) (P.reflectionPerm j) hσS hσS
      (fun i _ => reflectionPerm_self _ _ _) (fun i _ => reflectionPerm_self _ _ _)
      (fun _ _ => rfl)
  have hzero : (∑ i ∈ S, P.pairing i j) • P.root j = 0 := by
    simp only [root_reflectionPerm, reflection_apply_root, Finset.sum_sub_distrib] at hsum
    rw [Finset.sum_smul]
    exact sub_eq_self.mp hsum
  have hpair : (∑ i ∈ S, P.pairing i j) = 0 := by
    have := congrArg (fun x => P.toLinearMap x (P.coroot j)) hzero
    simp only [map_smul, LinearMap.smul_apply, root_coroot_eq_pairing, pairing_same,
      map_zero, LinearMap.zero_apply, smul_eq_mul] at this
    omega
  have htwo : b.twoRho = P.root j + ∑ i ∈ S, P.root i := by
    rw [twoRho, hS, Finset.add_sum_erase]
    simpa using hjpos
  rw [htwo, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
  simp only [root_coroot_eq_pairing, pairing_same, hpair, add_zero]

theorem corootSpan_le_ker_parity : P.corootSpan ℤ ≤ LinearMap.ker b.parity := by
  show Submodule.span ℤ (Set.range P.coroot) ≤ _
  rw [← b.span_int_coroot_support]
  refine Submodule.span_le.mpr ?_
  rintro - ⟨j, hj, rfl⟩
  simp [parity, b.toLinearMap_twoRho_coroot_of_mem_support hj]
  decide

def componentParity : P.DualCenterCharacters →ₗ[ℤ] ZMod 2 :=
  (P.corootSpan ℤ).liftQ b.parity b.corootSpan_le_ker_parity

@[simp]
theorem componentParity_mkQ (μ : N) :
    b.componentParity ((P.corootSpan ℤ).mkQ μ) = b.parity μ := rfl

theorem parity_eq_componentParity_comp :
    b.parity = b.componentParity ∘ₗ (P.corootSpan ℤ).mkQ :=
  LinearMap.ext fun _ => rfl

theorem eq_componentParity_of_comp {f : P.DualCenterCharacters →ₗ[ℤ] ZMod 2}
    (hf : ∀ μ, f ((P.corootSpan ℤ).mkQ μ) = b.parity μ) : f = b.componentParity :=
  Submodule.linearMap_qext _ (LinearMap.ext hf)

end RootPairing.Base
