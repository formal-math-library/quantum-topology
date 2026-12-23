/-
The bar-conjugate quasi-R-matrix conjugates the coproduct of `E_i` into the bar-conjugate one.
-/
import Canon.Lemmas.QuantumGroup.QuasiRIntertwine
import Canon.Lemmas.QuantumGroup.CanonicalRaise
import Canon.Lemmas.QuantumGroup.CanonicalTorus

/-!
# The bar-conjugate quasi-R-matrix and the generators `E_i`

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the bar-conjugate quasi-R-matrix `Θ̄^(ℓ)` conjugates the action of `E_i`
through the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` into its action through the bar-conjugate
coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`.  This file moves `E_i` through the factors `Θ̄_{(1 … m), m+1}` of
`Θ̄^(ℓ)` one at a time; between two steps the operator is `E_i` through the coproduct on the
first factors and through the bar-conjugate coproduct on the last ones (`raiseMixed`).

## Main results

* `QuantumGroup.IntegrableModule.RootForm.canonicalSum_mul_raiseMixed`: one step.
* `QuantumGroup.IntegrableModule.RootForm.raiseMixed_eq_piTensorE`, `raiseMixed_zero`: the two ends.
* `QuantumGroup.IntegrableModule.RootForm.quasiRBar_mul_piTensorE`: the steps put together.
* `QuantumGroup.IntegrableModule.RootForm.quasiRBar_commute_map_opK`,
  `quasiRBar_commute_map_opKInv`: `Θ̄^(ℓ)` commutes with `K_i ⊗ ⋯ ⊗ K_i` and its inverse.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator `Θ̄_{(1 … m), m+1}` conjugates `E_i ⊗ 1 + K_i ⊗ E_i` into
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, with the first tensor factor standing for the first `m` factors of the
tensor product and the second for the factor `m`. -/
theorem canonicalSum_quasiRBarCoeff_mul_raise (m : Fin l) (i : I) :
    canonicalSum C lam m (Carrier.quasiRBarCoeff C) *
        (raiseGen C lam m i + torusUpTo C lam m i * factorEnd C lam m (opE C (lam m) i)) =
      (raiseGen C lam m i + torusInvUpTo C lam m i * factorEnd C lam m (opE C (lam m) i)) *
        canonicalSum C lam m (Carrier.quasiRBarCoeff C) := by
  have h := canonicalSum_mul_sub_mul_canonicalSum C lam m (Carrier.quasiRBarCoeff C) i
    (-(RatFunc.X : RatFunc ℚ) ^ C.d i) (raiseGen C lam m i)
    (torusInvUpTo C lam m i * factorEnd C lam m (opE C (lam m) i))
    (torusUpTo C lam m i * factorEnd C lam m (opE C (lam m) i))
    (fun ν hν => canonicalAction_mul_raiseGen_of_eq_zero C lam m i hν)
    (fun ν => canonicalAction_mul_raiseGen_sub C lam m i ν)
    (fun ν => quasiRBarCoeff_add_single_mul C ν i)
  rw [mul_add, add_mul]
  rw [sub_eq_sub_iff_add_eq_add] at h
  rw [h, add_comm]

/-- The operator `E_i` on the factors from `r` on, through the bar-conjugate coproduct
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, with `K_i⁻¹` on all the factors on the left of `E_i`. -/
noncomputable def upperEBar (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  ∑ m : Fin l with r ≤ m.val, PiTensorProduct.map fun m' =>
    if m' < m then opKInv C (lam m') i else if m' = m then opE C (lam m') i else 1

/-- The operator `E_i` through the coproduct on the first `r` factors and through the
bar-conjugate coproduct on the others. -/
noncomputable def raiseMixed (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  raiseGen C lam r i + upperEBar C lam r i

/-- `E_i` from the factor `r` on, through the bar-conjugate coproduct, is `K_i⁻¹ ⊗ E_i` on the
first `r` factors and the factor `r`, plus `E_i` from the factor `r + 1` on. -/
theorem upperEBar_eq (r : Fin l) (i : I) :
    upperEBar C lam r i =
      torusInvUpTo C lam r i * factorEnd C lam r (opE C (lam r) i) +
        upperEBar C lam (r + 1) i := by
  have hsplit : (Finset.univ.filter fun m : Fin l => (r : ℕ) ≤ m.val) =
      insert r (Finset.univ.filter fun m : Fin l => (r : ℕ) + 1 ≤ m.val) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hm : m = r
      · exact Or.inl hm
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_ne h fun h2 => hm (Fin.ext h2.symm)))
    · rintro (rfl | h)
      · exact le_rfl
      · exact Nat.le_of_succ_le h
  have hnot : r ∉ Finset.univ.filter fun m : Fin l => (r : ℕ) + 1 ≤ m.val := by
    simp
  rw [upperEBar, upperEBar, hsplit, Finset.sum_insert hnot]
  congr 1
  rw [torusInvUpTo, map_mul_factorEnd]
  congr 1
  funext m'
  by_cases hm : m' = r
  · subst hm
    rw [Function.update_self, if_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), one_mul]
  · rw [Function.update_of_ne hm, if_neg hm]
    by_cases h2 : m' < r
    · rw [if_pos h2, if_pos (Fin.lt_def.mp h2)]
    · rw [if_neg h2, if_neg fun h3 => h2 (Fin.lt_def.mpr h3)]

/-- The factor `Θ̄_{(1 … r), r+1}` of `Θ̄^(ℓ)` commutes with `E_i` from the factor
`r + 1` on, through the bar-conjugate coproduct. -/
theorem canonicalSum_commute_upperEBar (r : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I) :
    Commute (canonicalSum C lam r c) (upperEBar C lam (r + 1) i) := by
  refine Commute.sum_right _ _ _ fun m hm => ?_
  rw [Finset.mem_filter] at hm
  refine canonicalSum_commute_map_of_opKInv C lam r c i _ fun m' hm' => ?_
  have hlt : m' < m := lt_of_le_of_lt hm' (Fin.lt_def.mpr (Nat.lt_of_succ_le hm.2))
  rw [if_pos hlt]

/-- The factor `Θ̄_{(1 … r), r+1}` of `Θ̄^(ℓ)` moves `E_i` through the coproduct on
the first `r + 1` factors to `E_i` through the coproduct on the first `r` factors only. -/
theorem canonicalSum_mul_raiseMixed (r : Fin l) (i : I) :
    canonicalSum C lam r (Carrier.quasiRBarCoeff C) * raiseMixed C lam (r + 1) i =
      raiseMixed C lam r i * canonicalSum C lam r (Carrier.quasiRBarCoeff C) := by
  have hE := canonicalSum_commute_upperEBar C lam r (Carrier.quasiRBarCoeff C) i
  rw [raiseMixed, raiseMixed, raiseGen_succ C lam i r.isLt, upperEBar_eq C lam r i, mul_add,
    canonicalSum_quasiRBarCoeff_mul_raise, hE.eq, ← add_assoc, add_mul, add_mul, add_mul]

/-- On all factors, the mixed operator is `E_i` through the coproduct. -/
theorem raiseMixed_eq_piTensorE (i : I) : raiseMixed C lam l i = Carrier.piTensorE C lam i := by
  have hE : upperEBar C lam l i = 0 := by
    rw [upperEBar]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_filter] at hm
    exact absurd hm.2 (not_le.mpr m.isLt)
  rw [raiseMixed, hE, add_zero, raiseGen_eq_piTensorE C lam le_rfl]

/-- On no factor, the mixed operator is `E_i` through the bar-conjugate coproduct. -/
theorem raiseMixed_zero (i : I) : raiseMixed C lam 0 i = piTensorEBar C lam i := by
  rw [raiseMixed, raiseGen_zero, zero_add, upperEBar, piTensorEBar,
    Finset.filter_true_of_mem fun m _ => Nat.zero_le _]

/-- The operator `Θ̄^(ℓ)` conjugates `E_i` through the coproduct `E_i ⊗ 1 + K_i ⊗ E_i` into `E_i`
through the bar-conjugate coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`. -/
theorem quasiRBar_mul_piTensorE (i : I) :
    Carrier.quasiRBar C lam * Carrier.piTensorE C lam i =
      piTensorEBar C lam i * Carrier.quasiRBar C lam := by
  rw [← raiseMixed_eq_piTensorE, ← raiseMixed_zero, Carrier.quasiRBar]
  exact prod_ofFn_mul_eq_mul_prod_ofFn _ (fun r => raiseMixed C lam r i)
    fun r => canonicalSum_mul_raiseMixed C lam r i

/-- The operator `Θ̄^(ℓ)` commutes with `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem quasiRBar_commute_map_opK (i : I) :
    Commute (Carrier.quasiRBar C lam) (PiTensorProduct.map fun m => opK C (lam m) i) :=
  Commute.list_prod_left _ _ fun f hf => by
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hf
    exact canonicalSum_commute_map_opK C lam m _ i

/-- The operator `Θ̄^(ℓ)` commutes with `K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`. -/
theorem quasiRBar_commute_map_opKInv (i : I) :
    Commute (Carrier.quasiRBar C lam) (PiTensorProduct.map fun m => opKInv C (lam m) i) :=
  Commute.list_prod_left _ _ fun f hf => by
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hf
    exact canonicalSum_commute_map_opKInv C lam m _ i

end IntegrableModule.RootForm

end QuantumGroup
