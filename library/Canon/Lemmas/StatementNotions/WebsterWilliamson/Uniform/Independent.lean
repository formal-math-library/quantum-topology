import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Eigenvalues
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Linear combinations with independent coefficients

## Main results

* `WebsterWilliamson.exists_sum_tmul_eq`: the elements of an extension of scalars.
* `WebsterWilliamson.exists_smul_eq_zero_of_sum_tmul`: the relations between them.
-/

open TensorProduct

namespace WebsterWilliamson

variable {O K : Type} {Q : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
  [FaithfulSMul O K] [AddCommGroup Q] [Module O Q]

/-- Every element of an extension of scalars is a combination with linearly independent
coefficients. -/
theorem exists_sum_tmul_eq [IsPrincipalIdealRing O] (u : K ⊗[O] Q) :
    ∃ (r : ℕ) (b : Fin r → K) (q : Fin r → Q), LinearIndependent O b ∧ ∑ i, b i ⊗ₜ q i = u := by
  obtain ⟨B, hB, h⟩ := exists_finite_submodule_left_of_setFinite {u} (Set.finite_singleton u)
  obtain ⟨u, rfl⟩ := h rfl
  let b := Module.finBasis O B
  refine ⟨_, fun i ↦ b i, fun i ↦ equivFinsuppOfBasisLeft b u i,
    b.linearIndependent.map' B.subtype (Submodule.ker_subtype B), ?_⟩
  have h := equivFinsuppOfBasisLeft_symm_apply b (equivFinsuppOfBasisLeft b u)
  rw [LinearEquiv.symm_apply_apply, Finsupp.sum_fintype _ _ fun i ↦ tmul_zero _ _] at h
  conv_rhs => rw [h, map_sum]
  rfl

theorem exists_smul_eq_zero_of_sum_tmul [Module.Flat O K] {ι : Type*} [Fintype ι] {b : ι → K}
    (hb : LinearIndependent O b) {q : ι → Q} (h : ∑ i, b i ⊗ₜ[O] q i = 0) (i : ι) :
    ∃ r : O, r ≠ 0 ∧ r • q i = 0 := by
  classical
  let := FractionRing.liftAlgebra O K
  have := FractionRing.isScalarTower_liftAlgebra O K
  rw [LinearIndependent.iff_fractionRing O (FractionRing O)] at hb
  obtain ⟨g, hg, hg'⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[FractionRing O] K)
    (hb.notMem_span_image (s := {i}ᶜ) (x := i) (by simp)) 1
  have h' := congrArg (LinearMap.rTensor Q (g.restrictScalars O)) h
  rw [map_zero, map_sum, Fintype.sum_eq_single i] at h'
  · refine exists_smul_eq_zero_of_tmul_eq_zero (K := K) ?_
    rw [← hg']
    exact h'
  · intro j hj
    have h₁ : g (b j) = 0 := congr($hg ⟨b j, Submodule.subset_span ⟨j, hj, rfl⟩⟩)
    exact (congrArg (· ⊗ₜ q j) h₁).trans (zero_tmul _ _)

end WebsterWilliamson
