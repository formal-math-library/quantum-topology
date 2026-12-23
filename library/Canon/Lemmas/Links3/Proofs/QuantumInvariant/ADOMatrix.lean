/-
The R-matrix of two coloured strands: two versions.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.WeightModuleTensor
import Canon.Lemmas.RelativeModular.UnrolledKirby
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ADOEvaluation
import Canon.Published3.QuantumInvariant.ADO

/-!
# The matrix of a crossing of two coloured strands

The R-matrix of the unrolled quantum group of `sl(2)` on two typical modules, followed by the flip,
has an explicit formula for its entries in the standard bases.  Proofs of the library define the
action of a crossing by this formula.

## Main results

In the namespace `Published3.Links.ADO`, for every `r` and all colours:

* `rMatrix_apply_eq_pairEntry`: the entries of the R-matrix.
* `rMatrix_eq_pairMatrix`: the two matrices are equal.
* `rMatrix_apply_eq_crossingCoeff`: the coefficients of a crossing.
-/

open QuantumGroup QuantumGroup.UnrolledSl2
open Canon.UnrolledQuantumGroup (hwWeight)
open scoped TensorProduct

namespace Published3.Links.ADO

variable {r : ℕ}

/-- The coordinates of `F ^ n v_j`. -/
private theorem rho_F_pow_single (β : ℂ) (n : ℕ) (j k : Fin r) :
    ((typicalModule r β).obj.ρ F ^ n) (Pi.single j 1 : Fin r → ℂ) k =
      if (k : ℕ) = j + n then 1 else 0 := by
  refine (highestWeightRep_F_pow_apply _ n _ k).trans ?_
  split_ifs with h1 h2 h2
  · exact (Pi.single_apply _ _ _).trans (if_pos (Fin.ext (by simp [h2])))
  · exact (Pi.single_apply _ _ _).trans (if_neg fun h => h2 (by rw [← h]; simp [h1]))
  · omega
  · rfl

/-- The coordinates of `E ^ n v_i`. -/
private theorem rho_E_pow_single (α : ℂ) (n : ℕ) (i l : Fin r) :
    ((typicalModule r α).obj.ρ E ^ n) (Pi.single i 1 : Fin r → ℂ) l =
      if (l : ℕ) + n = i then
        ∏ t ∈ Finset.range n, Canon.UnrolledQuantumGroup.hwCoeff r α (i - t) else 0 := by
  refine (highestWeightRep_E_pow_apply _ n _ l).trans ?_
  split_ifs with h1 h2 h2
  · rw [Pi.single_apply, if_pos (Fin.ext h2), mul_one, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [CGP.Bridge.hwCoeff_eq]
    congr 1
    have := Finset.mem_range.1 ht
    omega
  · rw [Pi.single_apply, if_neg fun h => h2 (by rw [← h]), mul_zero]
  · exact absurd i.2 (by omega)
  · rfl

/-- **The entries of the R-matrix** of two strands with the colours `α` and `β`, for every `r`. -/
theorem rMatrix_apply_eq_pairEntry (r : ℕ) (α β : ℂ) (i j k l : Fin r) :
    Published3.ADO.rMatrix r α β (k, l) (i, j) = Canon.ADO.pairEntry r α β k l i j := by
  have hH (γ : ℂ) (j : Fin r) : (typicalModule r γ).obj.ρ H (Pi.single j 1 : Fin r → ℂ) =
      hwWeight r γ j • (Pi.single j 1 : Fin r → ℂ) := highestWeightRep_H_single _ j
  have hc (x y : Fin r → ℂ) : ((Pi.basisFun ℂ (Fin r)).tensorProduct (Pi.basisFun ℂ (Fin r))).repr
      ((TensorProduct.comm ℂ (Fin r → ℂ) (Fin r → ℂ)).toLinearMap (x ⊗ₜ[ℂ] y)) (k, l) =
        y k * x l := by
    simp [mul_comm]
  rw [Published3.ADO.rMatrix, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply, LinearMap.comp_apply,
    WeightModuleB.rMatrix_apply_tmul (V := typicalModule r α) (W := typicalModule r β)
      (hH α i) (hH β j), map_sum, map_sum, Finsupp.finsetSum_apply]
  trans ∑ n ∈ Finset.range r, if (k : ℕ) = j + n ∧ (l : ℕ) + n = i then
    Canon.ADO.crossingCoeff r α β i j n else 0
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply]
    refine (congrArg _ (hc _ _)).trans ?_
    rw [rho_F_pow_single, rho_E_pow_single]
    by_cases h1 : (k : ℕ) = j + n
    · by_cases h2 : (l : ℕ) + n = i
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Canon.ADO.crossingCoeff,
          CGP.Bridge.rMatrixCoeff_eq, one_mul, smul_eq_mul, mul_right_comm]
        have e1 : hwWeight r α (i - n) = hwWeight r α i + 2 * n := by
          rw [hwWeight, hwWeight, ← h2, Nat.add_sub_cancel]
          push_cast
          ring
        have e2 : hwWeight r β (j + n) = hwWeight r β j - 2 * n := by
          rw [hwWeight, hwWeight]
          push_cast
          ring
        rw [e1, e2]
        rfl
      · rw [if_neg h2, mul_zero, smul_zero, if_neg fun h => h2 h.2]
    · rw [if_neg h1, zero_mul, smul_zero, if_neg fun h => h1 h.1]
  · rw [Canon.ADO.pairEntry]
    split_ifs with h
    · rw [Finset.sum_eq_single ((k : ℕ) - j), if_pos ⟨by omega, by omega⟩]
      · exact fun n _ hn => if_neg fun h' => hn (by omega)
      · exact fun hn => absurd (Finset.mem_range.2 (by omega)) hn
    · exact Finset.sum_eq_zero fun n _ => if_neg fun h' => h ⟨by omega, by omega⟩

/-- **The two matrices are equal**, for every `r` and all colours. -/
theorem rMatrix_eq_pairMatrix (r : ℕ) (α β : ℂ) :
    Published3.ADO.rMatrix r α β = Canon.ADO.pairMatrix r α β :=
  Matrix.ext fun x y => rMatrix_apply_eq_pairEntry r α β y.1 y.2 x.1 x.2

/-- **The coefficients of a crossing**: for `n ≤ i` and `j + n < r` the coefficient of the vector
`v_(j+n) ⊗ v_(i-n)` in the image of `v_i ⊗ v_j` is the one of the formula. -/
theorem rMatrix_apply_eq_crossingCoeff (r : ℕ) (α β : ℂ) (i j : Fin r) {n : ℕ} (hi : n ≤ i)
    (hj : j + n < r) :
    Published3.ADO.rMatrix r α β (⟨j + n, hj⟩, ⟨i - n, (Nat.sub_le _ _).trans_lt i.2⟩) (i, j) =
      Canon.ADO.crossingCoeff r α β i j n := by
  rw [rMatrix_apply_eq_pairEntry, Canon.ADO.pairEntry, if_pos ⟨by simp only; omega, by simp⟩,
    Nat.add_sub_cancel_left]

end Published3.Links.ADO
