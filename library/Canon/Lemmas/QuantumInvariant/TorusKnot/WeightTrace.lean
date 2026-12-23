/-
Traces on the weight spaces of a tensor power of a matrix module.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.ClassicalWeights
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep

/-!
# The weight projections of a tensor power

Let `ρ` be a matrix module of the quantum group that is the sum of its weight spaces.  The weight
projection of weight `ν` of its `m`-th tensor power is the sum, over the families of weights with
sum `ν`, of the slotwise products of the weight projections of `ρ`
(`QuantumGroup.weightProj_tensorPowRep`).  So the trace of an operator on a weight space of the
tensor power is a sum of the slotwise traces that the classical limit computes.
-/

namespace QuantumGroup

open QuantumInvariant QuantumInvariant.IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- **The weight projections of a tensor power.**  The projection of weight `ν` is the sum over
the families of weights with sum `ν` of the slotwise weight projections. -/
theorem weightProj_tensorPowRep (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {S : Finset (I → ℤ)}
    (hS : ∀ μ, weightProj C s ρ μ ≠ 0 → μ ∈ S) (m : ℕ) (ν : I → ℤ) :
    weightProj C s (tensorPowRep C s ρ m) ν =
      ∑ μ ∈ (Fintype.piFinset fun _ : Fin m => S).filter (fun μ => ∑ j, μ j = ν),
        SiteMatrix.permTensor 1 (fun j => weightProj C s ρ (μ j)) := by
  classical
  set W := weightVectors C s (tensorPowRep C s ρ m) with hWdef
  set T := Fintype.piFinset fun _ : Fin m => S with hTdef
  set Q : (Fin m → I → ℤ) → Matrix (Fin m → ι) (Fin m → ι) K := fun μ =>
    SiteMatrix.permTensor 1 fun j => weightProj C s ρ (μ j) with hQ
  -- the slotwise projections take their values in the weight spaces
  have hmem : ∀ μ x, (Q μ).mulVec x ∈ W (∑ j, μ j) := by
    intro μ x i
    rw [tensorPowRep_K, Matrix.mulVec_mulVec]
    have h : powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) *
        Q μ = (((s ^ C.index) ^ ((C.d i : ℤ) * (∑ j, μ j) i) : Kˣ) : K) • Q μ := by
      have hj : ∀ j, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) *
          weightProj C s ρ (μ j) =
          (((s ^ C.index) ^ ((C.d i : ℤ) * μ j i) : Kˣ) : K) • weightProj C s ρ (μ j) :=
        fun j => matrix_ext_of_mulVec fun y => by
          rw [← Matrix.mulVec_mulVec, weightProj_mulVec_mem (μ j) y i, Matrix.smul_mulVec]
      rw [show powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) =
          SiteMatrix.permTensor 1 fun _ : Fin m =>
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) from rfl,
        hQ, SiteMatrix.permTensor_mul, one_mul]
      ext f g
      simp only [Matrix.smul_apply, smul_eq_mul, SiteMatrix.permTensor_apply,
        Equiv.Perm.one_apply, hj, Finset.prod_mul_distrib, ← Units.coe_prod,
        prod_zpow_eq_zpow_sum, Finset.sum_apply, ← Finset.mul_sum]
    rw [h, Matrix.smul_mulVec]
  -- their sum is the identity
  have hone : ∑ μ ∈ T, Q μ = 1 := by
    have hsum : ∑ μ ∈ S, weightProj C s ρ μ = 1 := by
      rw [← finsum_weightProj hq hW,
        finsum_eq_sum_of_support_subset _ fun μ hμ => hS μ hμ]
    have h := SiteMatrix.powOp_sum_smul m S (fun _ => (1 : K)) (weightProj C s ρ)
    simp only [one_smul, Finset.prod_const_one, hsum, powOp_one] at h
    exact h.symm
  refine matrix_ext_of_weightVectors (iSup_weightVectors_tensorPowRep hW m) fun κ x hx => ?_
  -- the components of `x` of the different weights
  have hsplit : ∀ κ', (∑ μ ∈ T.filter (fun μ => ∑ j, μ j = κ'), Q μ).mulVec x ∈ W κ' := fun κ' => by
    rw [Matrix.sum_mulVec]
    exact Submodule.sum_mem _ fun μ hμ => (Finset.mem_filter.1 hμ).2 ▸ hmem μ x
  have hrest : (∑ μ ∈ T.filter (fun μ => ¬ ∑ j, μ j = κ), Q μ).mulVec x = 0 := by
    have hin : (∑ μ ∈ T.filter (fun μ => ¬ ∑ j, μ j = κ), Q μ).mulVec x ∈ W κ := by
      have h1 : (∑ μ ∈ T.filter (fun μ => ¬ ∑ j, μ j = κ), Q μ).mulVec x =
          x - (∑ μ ∈ T.filter (fun μ => ∑ j, μ j = κ), Q μ).mulVec x := by
        rw [eq_sub_iff_add_eq', ← Matrix.add_mulVec, Finset.sum_filter_add_sum_filter_not, hone,
          Matrix.one_mulVec]
      rw [h1]
      exact Submodule.sub_mem _ hx (hsplit κ)
    have hout : (∑ μ ∈ T.filter (fun μ => ¬ ∑ j, μ j = κ), Q μ).mulVec x ∈
        ⨆ (κ' : I → ℤ) (_ : κ' ≠ κ), W κ' := by
      rw [Matrix.sum_mulVec]
      exact Submodule.sum_mem _ fun μ hμ => Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hμ).2 (hmem μ x))
    exact (Submodule.disjoint_def.1
      (iSupIndep_weightVectors (ρ := tensorPowRep C s ρ m) hq κ)) _ hin hout
  by_cases hκ : κ = ν
  · subst hκ
    rw [weightProj_mulVec_of_mem hq (iSup_weightVectors_tensorPowRep hW m) hx]
    conv_lhs => rw [← Matrix.one_mulVec x, ← hone,
      ← Finset.sum_filter_add_sum_filter_not T (fun μ => ∑ j, μ j = κ) Q, Matrix.add_mulVec,
      hrest, add_zero]
  · rw [weightProj_mulVec_of_mem_of_ne hq (iSup_weightVectors_tensorPowRep hW m) hx hκ]
    have hsub : ∀ μ ∈ T.filter (fun μ => ∑ j, μ j = ν), (Q μ).mulVec x = 0 := by
      intro μ hμ
      have h2 : (Q μ).mulVec x =
          ((Q μ) * ∑ μ' ∈ T.filter (fun μ => ∑ j, μ j = κ), Q μ').mulVec x := by
        rw [← Matrix.mulVec_mulVec]
        conv_lhs => rw [← Matrix.one_mulVec x, ← hone,
          ← Finset.sum_filter_add_sum_filter_not T (fun μ => ∑ j, μ j = κ) Q,
          Matrix.add_mulVec, hrest, add_zero]
      rw [h2, Finset.mul_sum, Finset.sum_eq_zero fun μ' hμ' => ?_, Matrix.zero_mulVec]
      rw [hQ, SiteMatrix.permTensor_mul, one_mul]
      obtain ⟨j, hj⟩ : ∃ j, μ j ≠ μ' j := by
        by_contra hne
        push Not at hne
        exact hκ (by rw [← (Finset.mem_filter.1 hμ).2, ← (Finset.mem_filter.1 hμ').2,
          funext hne])
      exact SiteMatrix.permTensor_eq_zero _ _ (m := j)
        (by rw [Equiv.Perm.one_apply]; exact weightProj_mul_of_ne hq hW hj)
    rw [Matrix.sum_mulVec, Finset.sum_eq_zero hsub]

end QuantumGroup
