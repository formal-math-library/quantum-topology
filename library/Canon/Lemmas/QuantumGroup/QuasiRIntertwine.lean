/-
The bar-conjugate quasi-R-matrix conjugates the coproduct of `F_i` into the bar-conjugate one.
-/
import Canon.Lemmas.QuantumGroup.QuasiRBar
import Canon.Lemmas.QuantumGroup.TensorMapCommute
import Canon.Lemmas.QuantumGroup.BarCoproduct
import Canon.Lemmas.QuantumGroup.TensorLowerFormula

/-!
# The bar-conjugate quasi-R-matrix and the generators `F_i`

On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the bar-conjugate quasi-R-matrix `Θ̄^(ℓ)` conjugates the action of `F_i`
through the coproduct `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into its action through the bar-conjugate
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`.  This file moves `F_i` through the factors `Θ̄_{(1 … m), m+1}` of
`Θ̄^(ℓ)` one at a time; between two steps the operator is `F_i` through the coproduct on the first
factors and through the bar-conjugate coproduct on the last ones (`lowerMixed`).

## Main results

* `QuantumGroup.IntegrableModule.RootForm.canonicalSum_mul_lowerMixed`: one step.
* `QuantumGroup.IntegrableModule.RootForm.lowerMixed_eq_piTensorF`, `lowerMixed_zero`: the two ends.
* `QuantumGroup.IntegrableModule.RootForm.quasiRBar_mul_piTensorF`: the steps put together.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The coefficients of the bar-conjugate quasi-R-matrix satisfy `c_(ν+i) = -q_i⁻¹ c_ν`. -/
theorem quasiRBarCoeff_add_single_mul (ν : I →₀ ℕ) (i : I) :
    Carrier.quasiRBarCoeff C (ν + Finsupp.single i 1) * (-(RatFunc.X : RatFunc ℚ) ^ C.d i) =
      Carrier.quasiRBarCoeff C ν := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hX' : ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun i k => k * C.d i)) ≠ 0 :=
    pow_ne_zero _ RatFunc.X_ne_zero
  rw [Carrier.quasiRBarCoeff, Carrier.quasiRBarCoeff,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index (zero_mul _), one_mul, pow_add,
    pow_add, pow_one]
  field_simp

/-- The operator `Θ̄_{(1 … m), m+1}` conjugates `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into
`F_i ⊗ K_i + 1 ⊗ F_i`, with the first tensor factor standing for the first `m` factors of the
tensor product and the second for the factor `m`. -/
theorem canonicalSum_quasiRBarCoeff_mul_lower (m : Fin l) (i : I) :
    canonicalSum C lam m (Carrier.quasiRBarCoeff C) *
        (lowerGen C lam m i * factorEnd C lam m (opKInv C (lam m) i) +
          factorEnd C lam m (opF C (lam m) i)) =
      (lowerGen C lam m i * factorEnd C lam m (opK C (lam m) i) +
          factorEnd C lam m (opF C (lam m) i)) *
        canonicalSum C lam m (Carrier.quasiRBarCoeff C) := by
  have h := canonicalSum_mul_sub_mul_canonicalSum C lam m (Carrier.quasiRBarCoeff C) i
    (-(RatFunc.X : RatFunc ℚ) ^ C.d i) (factorEnd C lam m (opF C (lam m) i))
    (lowerGen C lam m i * factorEnd C lam m (opK C (lam m) i))
    (lowerGen C lam m i * factorEnd C lam m (opKInv C (lam m) i))
    (fun ν hν => canonicalAction_mul_factorEnd_opF_of_eq_zero C lam m i hν)
    (fun ν => canonicalAction_mul_factorEnd_opF_sub C lam m i ν)
    (fun ν => quasiRBarCoeff_add_single_mul C ν i)
  rw [mul_add, add_mul]
  rw [sub_eq_sub_iff_add_eq_add] at h
  rw [add_comm, h, add_comm]

/-- If each factor `S_r` of a product moves an element `Φ_(r+1)` on its right to `Φ_r` on its
left, the product moves `Φ_l` to `Φ_0`. -/
theorem prod_ofFn_mul_eq_mul_prod_ofFn {M : Type*} [Monoid M] :
    ∀ {l : ℕ} (S : Fin l → M) (Φ : ℕ → M),
      (∀ r : Fin l, S r * Φ (r + 1) = Φ r * S r) →
        (List.ofFn S).prod * Φ l = Φ 0 * (List.ofFn S).prod
  | 0, _, _, _ => by rw [List.ofFn_zero, List.prod_nil, one_mul, mul_one]
  | l + 1, S, Φ, h => by
    have ih := prod_ofFn_mul_eq_mul_prod_ofFn (fun r : Fin l => S r.succ) (fun r => Φ (r + 1))
      (fun r => by
        have hr := h r.succ
        rwa [Fin.val_succ] at hr)
    have h0 := h 0
    rw [Fin.val_zero, zero_add] at h0
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih, ← mul_assoc, h0, mul_assoc]

/-- The operator `K_i` on the factors from `r` on, and the identity on the first `r`
factors. -/
noncomputable def upperK (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  PiTensorProduct.map fun m' => if (m' : ℕ) < r then 1 else opK C (lam m') i

/-- The operator `F_i` on the factors from `r` on, through the bar-conjugate coproduct
`F_i ⊗ K_i + 1 ⊗ F_i`, and the identity on the first `r` factors. -/
noncomputable def upperF (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  ∑ m : Fin l with r ≤ m.val, PiTensorProduct.map fun m' =>
    if m' < m then 1 else if m' = m then opF C (lam m') i else opK C (lam m') i

/-- The operator `F_i` through the coproduct on the first `r` factors and through the
bar-conjugate coproduct on the others. -/
noncomputable def lowerMixed (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  lowerGen C lam r i * upperK C lam r i + upperF C lam r i

/-- `K_i` from the factor `r` on is `K_i` on the factor `r` and from the factor `r + 1` on. -/
theorem upperK_eq (r : Fin l) (i : I) :
    upperK C lam r i = factorEnd C lam r (opK C (lam r) i) * upperK C lam (r + 1) i := by
  rw [upperK, upperK, factorEnd_mul_map]
  congr 1
  funext m'
  by_cases hm : m' = r
  · subst hm
    rw [Function.update_self, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), mul_one]
  · have hval : (m' : ℕ) ≠ r := fun h => hm (Fin.ext h)
    rw [Function.update_of_ne hm]
    by_cases h2 : (m' : ℕ) < r
    · rw [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
    · rw [if_neg h2, if_neg (by omega)]

/-- `F_i` from the factor `r` on, through the bar-conjugate coproduct, is `F_i ⊗ K_i` on the
factor `r` and the later ones plus `F_i` from the factor `r + 1` on. -/
theorem upperF_eq (r : Fin l) (i : I) :
    upperF C lam r i =
      factorEnd C lam r (opF C (lam r) i) * upperK C lam (r + 1) i + upperF C lam (r + 1) i := by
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
  rw [upperF, upperF, hsplit, Finset.sum_insert hnot]
  congr 1
  rw [upperK, factorEnd_mul_map]
  congr 1
  funext m'
  by_cases hm : m' = r
  · subst hm
    rw [Function.update_self, if_neg (lt_irrefl _), if_pos rfl, if_pos (Nat.lt_succ_self _),
      mul_one]
  · have hval : (m' : ℕ) ≠ r := fun h => hm (Fin.ext h)
    rw [Function.update_of_ne hm, if_neg hm]
    by_cases h2 : m' < r
    · rw [if_pos h2, if_pos (Nat.lt_succ_of_lt h2)]
    · rw [if_neg h2, if_neg (by
        have h3 : ¬ (m' : ℕ) < r := h2
        omega)]

/-- The factor `Θ̄_{(1 … r), r+1}` of `Θ̄^(ℓ)` moves `F_i` through the coproduct on
the first `r + 1` factors to `F_i` through the coproduct on the first `r` factors only. -/
theorem canonicalSum_mul_lowerMixed (r : Fin l) (i : I) :
    canonicalSum C lam r (Carrier.quasiRBarCoeff C) * lowerMixed C lam (r + 1) i =
      lowerMixed C lam r i * canonicalSum C lam r (Carrier.quasiRBarCoeff C) := by
  have hK : Commute (canonicalSum C lam r (Carrier.quasiRBarCoeff C)) (upperK C lam (r + 1) i) :=
    canonicalSum_commute_map C lam r _ _ fun m' hm' => by
      rw [if_pos (Nat.lt_succ_of_le hm')]
  have hF : Commute (canonicalSum C lam r (Carrier.quasiRBarCoeff C)) (upperF C lam (r + 1) i) := by
    refine Commute.sum_right _ _ _ fun m hm => ?_
    rw [Finset.mem_filter] at hm
    refine canonicalSum_commute_map C lam r _ _ fun m' hm' => ?_
    have hlt : m' < m := lt_of_le_of_lt hm' (Nat.lt_of_succ_le hm.2)
    rw [if_pos hlt]
  rw [lowerMixed, lowerMixed, lowerGen_succ C lam i r.isLt, upperK_eq C lam r i,
    upperF_eq C lam r i, mul_add, ← mul_assoc, canonicalSum_quasiRBarCoeff_mul_lower, mul_assoc,
    hK.eq, hF.eq]
  simp only [add_mul, mul_assoc, add_assoc]

/-- On all factors, the mixed operator is `F_i` through the coproduct. -/
theorem lowerMixed_eq_piTensorF (i : I) : lowerMixed C lam l i = Carrier.piTensorF C lam i := by
  have hK : upperK C lam l i = 1 := by
    rw [upperK, ← PiTensorProduct.map_one]
    congr 1
    funext m'
    rw [if_pos m'.isLt]
  have hF : upperF C lam l i = 0 := by
    rw [upperF]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_filter] at hm
    exact absurd hm.2 (not_le.mpr m.isLt)
  rw [lowerMixed, hK, hF, mul_one, add_zero, lowerGen_eq_piTensorF C lam le_rfl]

/-- On no factor, the mixed operator is `F_i` through the bar-conjugate coproduct. -/
theorem lowerMixed_zero (i : I) : lowerMixed C lam 0 i = piTensorFBar C lam i := by
  rw [lowerMixed, lowerGen_zero, zero_mul, zero_add, upperF, piTensorFBar,
    Finset.filter_true_of_mem fun m _ => Nat.zero_le _]

/-- The operator `Θ̄^(ℓ)` conjugates `F_i` through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` into `F_i`
through the bar-conjugate coproduct `F_i ⊗ K_i + 1 ⊗ F_i`. -/
theorem quasiRBar_mul_piTensorF (i : I) :
    Carrier.quasiRBar C lam * Carrier.piTensorF C lam i =
      piTensorFBar C lam i * Carrier.quasiRBar C lam := by
  rw [← lowerMixed_eq_piTensorF, ← lowerMixed_zero, Carrier.quasiRBar]
  exact prod_ofFn_mul_eq_mul_prod_ofFn _ (fun r => lowerMixed C lam r i)
    fun r => canonicalSum_mul_lowerMixed C lam r i

end IntegrableModule.RootForm

end QuantumGroup
