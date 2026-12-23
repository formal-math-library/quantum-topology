/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightOperator
import Canon.Lemmas.QuantumInvariant.BraidingInverse

/-!
# The inverse of the diagonal factor of a module given by matrices

`QuantumGroup.diagFactorInv` is a sum of tensors of the projections to the weight spaces of a module
`ρ` with a basis, in `Matrix ι ι K ⊗ Matrix ι ι K`.  A tensor `A ⊗ B` of two matrices acts on the
tensor square of the space of column vectors.

## Main results

* `Published3.Links.DiagonalFactorInverse.isInternal_weightVectors_iff`: a module is the direct sum
  of its weight spaces when it is their sum, the condition under which the library uses
  `diagFactorInv`.
* `Published3.Links.DiagonalFactorInverse.diagFactorInv_eq`: then `diagFactorInv` acts as the
  official operator of the function `s ^ (-D (μ, ν))` of two weights.
-/

open scoped TensorProduct

namespace Published3.Links.DiagonalFactorInverse

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- At a parameter that is not a root of unity, a module is the direct sum of its weight spaces when
it is their sum. -/
theorem isInternal_weightVectors_iff (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    DirectSum.IsInternal (weightVectors C s ρ) ↔ ⨆ μ, weightVectors C s ρ μ = ⊤ :=
  ⟨fun h => h.submodule_iSup_eq_top, fun h =>
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_weightVectors hq, h⟩⟩

/-- The inverse of the diagonal factor, as an operator on the tensor square of the space of column
vectors, is the official operator of the function `s ^ (-D (μ, ν))` of two weights. -/
theorem diagFactorInv_eq (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (h : DirectSum.IsInternal (weightVectors C s ρ)) :
    TensorProduct.homTensorHomMap (.id K) (ι → K) (ι → K) (ι → K) (ι → K)
        (TensorProduct.map Matrix.toLin'.toLinearMap Matrix.toLin'.toLinearMap
          (diagFactorInv C s ρ)) =
      weightOperator h h fun μ ν => ((s ^ (-C.scaledWeightForm μ ν) : Kˣ) : K) := by
  have hW := (isInternal_weightVectors_iff hq).1 h
  refine tensor_ext_weight hW hW fun μ ν v hv w hw => ?_
  rw [weightOperator_tmul _ _ _ hv hw]
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  have hsum : diagFactorInv C s ρ = ∑ x ∈ insert (μ, ν) (hfin.toFinset ×ˢ hfin.toFinset),
      ((s ^ (-C.scaledWeightForm x.1 x.2) : Kˣ) : K) •
        (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2) := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Finset.coe_insert, Finset.coe_product, Set.mem_insert_iff, Set.mem_prod, Finset.mem_coe,
      Finset.mem_coe, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    refine Or.inr ⟨fun h0 => hx ?_, fun h0 => hx ?_⟩
    · simp only [h0, TensorProduct.zero_tmul, smul_zero]
    · simp only [h0, TensorProduct.tmul_zero, smul_zero]
  have hterm : ∀ x : (I → ℤ) × (I → ℤ),
      TensorProduct.homTensorHomMap (.id K) (ι → K) (ι → K) (ι → K) (ι → K)
        (TensorProduct.map Matrix.toLin'.toLinearMap Matrix.toLin'.toLinearMap
          (((s ^ (-C.scaledWeightForm x.1 x.2) : Kˣ) : K) •
            (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2))) (v ⊗ₜ w) =
      ((s ^ (-C.scaledWeightForm x.1 x.2) : Kˣ) : K) •
        ((weightProj C s ρ x.1).mulVec v ⊗ₜ[K] (weightProj C s ρ x.2).mulVec w) := fun x => by
    simp
  rw [hsum, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun x _ => hterm x,
    Finset.sum_eq_single_of_mem (μ, ν) (Finset.mem_insert_self _ _) fun x _ hx => ?_,
    weightProj_mulVec_of_mem hq hW hv, weightProj_mulVec_of_mem hq hW hw]
  by_cases h1 : x.1 = μ
  · rw [weightProj_mulVec_of_mem_of_ne hq hW hw fun h2 => hx (Prod.ext h1 h2.symm),
      TensorProduct.tmul_zero, smul_zero]
  · rw [weightProj_mulVec_of_mem_of_ne hq hW hv (Ne.symm h1), TensorProduct.zero_tmul, smul_zero]

end Published3.Links.DiagonalFactorInverse
