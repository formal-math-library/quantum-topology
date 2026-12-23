/-
The entries of the matrices of the invariants of Akutsu, Deguchi and Ohtsuki.
-/
import Canon.Lemmas.QuantumGroup.UnrolledHexagon
import Canon.Lemmas.RelativeModular.UnrolledKirby
import Canon.Published3.QuantumInvariant.ADO

/-!
# The entries of the matrices of coloured braids

The R-matrix, the letters of a braid word and the endomorphism of the open strand in the invariants
of Akutsu, Deguchi and Ohtsuki are matrices of operators in the standard bases.  Here are their
entries.

## Main results

* `Published3.ADO.rMatrix_apply`: the entries of the R-matrix of two colours.
* `Published3.ADO.openTrace_apply`: the endomorphism of the open strand as a sum over the states of
  the other strands.
-/

open QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

namespace Published3.ADO

variable {r : ℕ}

/-- The coordinates of `F ^ m v_j`. -/
private theorem F_pow_basis (β : ℂ) (m : ℕ) (j k : Fin r) :
    (((typicalModule r β).obj.ρ F ^ m) (Pi.single j 1 : Fin r → ℂ)) k =
      if (k : ℕ) = j + m then 1 else 0 := by
  refine (highestWeightRep_F_pow_apply (hwCoeff_cast_self r (β + r - 1)) m _ k).trans ?_
  simp only [Pi.single_apply, Fin.ext_iff, ← ite_and]
  exact if_congr (by omega) rfl rfl

/-- The coordinates of `E ^ m v_i`. -/
private theorem E_pow_basis (α : ℂ) (m : ℕ) (i l : Fin r) :
    (((typicalModule r α).obj.ρ E ^ m) (Pi.single i 1 : Fin r → ℂ)) l =
      if (i : ℕ) = l + m then
        ∏ t ∈ Finset.range m, hwCoeff r (α + r - 1) ((l : ℕ) + t + 1) else 0 := by
  refine (highestWeightRep_E_pow_apply (hwCoeff_cast_self r (α + r - 1)) m _ l).trans ?_
  by_cases h : (i : ℕ) = l + m
  · rw [dif_pos (h ▸ i.2), if_pos h, Pi.single_apply, if_pos (Fin.ext h.symm), mul_one]
  · rw [if_neg h]
    split_ifs
    · rw [Pi.single_apply, if_neg fun h' => h (congrArg Fin.val h').symm, mul_zero]
    · rfl

/-- **The entries of the R-matrix.**  The vector `v_i ⊗ v_j` goes to a combination of the vectors
`v_(j + m) ⊗ v_(i - m)`. -/
theorem rMatrix_apply (α β : ℂ) (i j k l : Fin r) :
    rMatrix r α β (k, l) (i, j) = if (j : ℕ) ≤ k ∧ (k : ℕ) + l = i + j then
      WeightModuleB.rCoeff r (k - j) *
        CGP.qPow r ((α + r - 1 - 2 * (l : ℕ)) * (β + r - 1 - 2 * (k : ℕ)) / 2) *
          ∏ t ∈ Finset.range (k - j), hwCoeff r (α + r - 1) ((l : ℕ) + t + 1) else 0 := by
  have hH (γ : ℂ) (j : Fin r) : (typicalModule r γ).obj.ρ H (Pi.single j 1 : Fin r → ℂ) =
      (γ + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) :=
    highestWeightRep_H_single (hwCoeff_cast_self r (γ + r - 1)) j
  have hflip (z : (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) :
      ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr
        ((TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).toLinearMap z) (k, l) =
      ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr z (l, k) := by
    induction z with
    | zero => simp
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [rMatrix, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, LinearMap.comp_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]
  refine (hflip _).trans ?_
  rw [WeightModuleB.rMatrix_apply_tmul (hH α i) (hH β j), map_sum, Finsupp.finsetSum_apply]
  have hterm (m : ℕ) (c : ℂ) : ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr
      (c • (((typicalModule r α).obj.ρ E ^ m) (Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ]
        ((typicalModule r β).obj.ρ F ^ m) (Pi.single j 1 : Fin r → ℂ))) (l, k) =
      if (k : ℕ) = j + m ∧ (i : ℕ) = l + m then
        c * ∏ t ∈ Finset.range m, hwCoeff r (α + r - 1) ((l : ℕ) + t + 1) else 0 := by
    rw [map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      Pi.basisFun_repr, Pi.basisFun_repr, F_pow_basis, E_pow_basis, smul_eq_mul, smul_eq_mul,
      ite_and]
    split_ifs <;> simp
  refine (Finset.sum_congr rfl fun m _ => hterm m _).trans ?_
  by_cases h : (j : ℕ) ≤ k ∧ (k : ℕ) + l = i + j
  · rw [if_pos h, Finset.sum_eq_single ((k : ℕ) - j) (fun m _ hm => if_neg (by omega))
      fun hm => absurd (Finset.mem_range.2 (by omega)) hm, if_pos (by omega)]
    congr 2
    apply CGP.QPow.congr
    have h1 : ((k : ℕ) : ℂ) + (l : ℕ) = (i : ℕ) + (j : ℕ) := by exact_mod_cast h.2
    rw [Nat.cast_sub h.1]
    linear_combination (β + r - 1 - 2 * (k : ℕ)) * h1
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun m _ => if_neg (by omega)

/-- The pivotal element acts on `V_α` by the diagonal matrix of the powers `K ^ (1 - r)`. -/
theorem pivotMatrix_apply (α : ℂ) (i j : Fin r) :
    LinearMap.toMatrix' ((typicalModule r α).obj.ρ (Kinv ^ (r - 1))) i j =
      if i = j then CGP.qPow r (-((α + r - 1 - 2 * (j : ℕ)) * (r - 1 : ℕ))) else 0 := by
  rw [LinearMap.toMatrix'_apply, map_pow]
  refine (highestWeightRep_Kinv_pow_apply (hwCoeff_cast_self r (α + r - 1)) (r - 1) _ i).trans ?_
  split_ifs with h
  · rw [h, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, mul_zero]

/-- **The endomorphism of the open strand** as a sum over the states of the other strands. -/
theorem openTrace_apply {n : ℕ} (α : Fin (n + 1) → ℂ) (w : List (Fin n × Bool)) (i j : Fin r) :
    openTrace r α w i j = ∑ s : Fin n → Fin r, braidMatrix r α w (Fin.cons i s) (Fin.cons j s) *
      ∏ t, CGP.qPow r (-((α t.succ + r - 1 - 2 * (s t : ℕ)) * (r - 1 : ℕ))) := by
  have hcast (i : Fin r) (s : Fin n → Fin r) :
      Fin.append (fun _ : Fin 1 => i) s ∘ Fin.cast (Nat.add_comm n 1) = Fin.cons i s := by
    rw [Fin.append_left_eq_cons]
    rfl
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s (fun t _ hts => ?_) fun h => absurd (Finset.mem_univ s) h]
  · rw [Matrix.submatrix_apply, hcast, hcast]
    exact congrArg _ (Finset.prod_congr rfl fun t _ => (pivotMatrix_apply _ _ _).trans (if_pos rfl))
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hts
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k)
      ((pivotMatrix_apply _ _ _).trans (if_neg hk)))

end Published3.ADO
