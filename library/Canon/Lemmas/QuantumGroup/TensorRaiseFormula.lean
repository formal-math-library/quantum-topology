/-
Formulas for the generator `E_i` on the first factors of a tensor product of integrable modules.
-/
import Canon.Lemmas.QuantumGroup.TensorRaise

/-!
# The generators `E_i` on the first factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`: formulas

Values of `QuantumGroup.IntegrableModule.RootForm.raiseGen C lam r i`, the operator `E_i` on the
first
`r` factors of a tensor product of integrable highest weight modules.

## Main results

* `raiseGen_tprod`: the value on a pure tensor.
* `raiseGen_tprod_vector`: `E_i` kills the tensor product of the highest weight vectors.
* `raiseGen_mem_piTensorIntegralForm`: the integral form of the tensor product is stable.
* `raiseGen_snocTensor`: `E_i` on the first `r ≤ l` factors does not touch the last of `l + 1`
  factors.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I)

section Initial

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The value of `E_i` on the first `r` factors of a pure tensor. -/
theorem raiseGen_tprod (i : I) (r : ℕ) (x : ∀ m, IntegrableModule.RootForm C (lam m)) :
    raiseGen C lam r i (PiTensorProduct.tprod (RatFunc ℚ) x) =
      ∑ m : Fin l with m.val < r, PiTensorProduct.tprod (RatFunc ℚ) fun m' =>
        if m' < m then opK C (lam m') i (x m') else if m' = m then opE C (lam m') i (x m')
        else x m' := by
  rw [raiseGen, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext m'
  split_ifs <;> rfl

/-- `E_i` on the first `r` factors kills the tensor product of the highest weight vectors. -/
theorem raiseGen_tprod_vector (i : I) (r : ℕ) :
    raiseGen C lam r i (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)) = 0 := by
  rw [raiseGen_tprod]
  refine Finset.sum_eq_zero fun m _ => ?_
  refine (PiTensorProduct.tprod (RatFunc ℚ)).map_coord_zero m ?_
  rw [if_neg (lt_irrefl m), if_pos rfl, opE_vector]

/-- The integral form of the tensor product is stable under `E_i` on the first `r` factors. -/
theorem raiseGen_mem_piTensorIntegralForm (i : I) (r : ℕ)
    {x : ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)} (hx : x ∈ Carrier.piTensorIntegralForm
        C lam) :
    raiseGen C lam r i x ∈ Carrier.piTensorIntegralForm C lam := by
  refine map_mem_of_mem_piTensorIntegralForm C lam (raiseGen C lam r i) _ (fun y hy => ?_) hx
  rw [raiseGen_tprod]
  refine Submodule.sum_mem _ fun m _ => tprod_mem_piTensorIntegralForm C lam fun m' => ?_
  split_ifs
  · exact opK_mem_integralForm C (lam m') i (hy m')
  · exact opE_mem_integralForm C (lam m') i (hy m')
  · exact hy m'

end Initial

section Snoc

variable {l : ℕ} (lam : Fin (l + 1) → I → ℕ)

/-- The operator `E_i` on the first `r ≤ l` factors does not touch the last of `l + 1`
factors. -/
theorem raiseGen_snocTensor (i : I) {r : ℕ} (hr : r ≤ l)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc))
    (y : IntegrableModule.RootForm C (lam (Fin.last l))) :
    raiseGen C lam r i
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (raiseGen C (fun m => lam m.castSucc) r i x) y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    rw [PiTensorProduct.snocTensor_tprod, raiseGen_tprod, raiseGen_tprod,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc, map_sum,
      LinearMap.sum_apply, if_neg (by simpa using hr), add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.val < r
    · rw [if_pos (by simpa using hm), if_pos hm, PiTensorProduct.snocTensor_tprod]
      congr 1
      funext m'
      cases m' using Fin.lastCases with
      | last =>
        have h1 : ¬ Fin.last l < m.castSucc := not_lt.mpr (Fin.le_last _)
        have h2 : Fin.last l ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
        simp only [h1, h2, if_false, Fin.snoc_last]
      | cast k =>
        simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, Fin.snoc_castSucc]
    · rw [if_neg (by simpa using hm), if_neg hm, map_zero, LinearMap.zero_apply]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

end Snoc

end IntegrableModule.RootForm

end QuantumGroup
