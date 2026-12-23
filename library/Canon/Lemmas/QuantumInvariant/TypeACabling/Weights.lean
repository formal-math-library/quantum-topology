/-
The weights of the vector module of type `A_n`, and their pairings with the first fundamental
weight.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The weights of the vector module of type `A_n`

The Cartan matrix of `A_n` has determinant `n + 1`, and `(n + 1) ϖ₁` is the weight of the element
`∑ (n - i) α_i` of the root lattice, so `(n + 1) (x, ϖ₁) = ∑ (n - i) x_i`.  For the weight `ε_a`
of the `a`-th coordinate vector, with coordinates `[i = a] - [i + 1 = a]`, this gives
`(n + 1) (ε_a, ϖ₁) = (n + 1) [a = 0] - 1`.

## Main results

* `QuantumGroup.CartanDatum.index_typeA`: the index of `A_n` is `n + 1`.
* `QuantumGroup.CartanDatum.scaledWeightForm_typeA_fundamental`: the pairing with `ϖ₁`.
* `QuantumGroup.CartanDatum.scaledWeightForm_vectorWeight`: its values on the weights `ε_a`.
-/

namespace QuantumGroup.CartanDatum

open Matrix Finset

/-- A sum over `Fin n` of a single indicated value. -/
theorem sum_boole_val {n : ℕ} (m : ℕ) (f : ℕ → ℤ) :
    ∑ j : Fin n, (if (j : ℕ) = m then f j else 0) = if m < n then f m else 0 := by
  by_cases h : m < n
  · rw [if_pos h, Finset.sum_eq_single ⟨m, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e))
      fun h' => absurd (Finset.mem_univ _) h', if_pos rfl]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun j _ => if_neg fun e => h (by omega)

/-- The Cartan matrix of `A_n` sends `∑ (n - j) e_j` to `(n + 1) e_0`. -/
theorem typeA_cartan_mulVec_sub (n : ℕ) (k : Fin n) :
    ((typeA n).cartan *ᵥ fun j : Fin n => (n : ℤ) - j) k =
      if (k : ℕ) = 0 then (n : ℤ) + 1 else 0 := by
  have hk := k.isLt
  have h : ∀ j : Fin n, (typeA n).cartan k j * ((n : ℤ) - j) =
      (if (j : ℕ) = k then 2 * ((n : ℤ) - j) else 0) -
        (if (j : ℕ) = k + 1 then (n : ℤ) - j else 0) -
        (if (k : ℕ) = 0 then 0 else if (j : ℕ) = k - 1 then (n : ℤ) - j else 0) := by
    intro j
    have hc : (typeA n).cartan k j =
        if k = j then 2 else if (k : ℕ) + 1 = j ∨ (j : ℕ) + 1 = k then -1 else 0 := rfl
    simp only [hc, Fin.ext_iff]
    split_ifs <;> omega
  simp only [mulVec, dotProduct, h, sum_sub_distrib, sum_boole_val (f := fun j =>
      2 * ((n : ℤ) - j)),
    sum_boole_val (f := fun j => (n : ℤ) - j)]
  by_cases h0 : (k : ℕ) = 0
  · simp only [h0, if_true, sum_const_zero, if_pos (show 0 < n by omega)]
    split_ifs <;> omega
  · simp only [if_neg h0, sum_boole_val (f := fun j => (n : ℤ) - j),
      if_pos (show (k : ℕ) - 1 < n by omega), if_pos hk]
    split_ifs <;> omega

/-- The index of `A_n`, the determinant of its Cartan matrix, is `n + 1`. -/
theorem index_typeA : ∀ n : ℕ, (typeA n).index = (n : ℤ) + 1
  | 0 => by simp [index]
  | n + 1 => by
    have hu : (typeA (n + 1)).cartan *ᵥ (fun j : Fin (n + 1) => ((n + 1 : ℕ) : ℤ) - j) =
        Pi.single 0 (((n + 1 : ℕ) : ℤ) + 1) := by
      funext k
      rw [typeA_cartan_mulVec_sub]
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    have hsub : (typeA (n + 1)).cartan.submatrix Fin.succ Fin.succ = (typeA n).cartan := by
      ext i j
      show CartanMatrix.A (n + 1) i.succ j.succ = CartanMatrix.A n i j
      simp [CartanMatrix.A, Fin.ext_iff]
    have h := congrFun (congrArg (fun u => (typeA (n + 1)).cartan.adjugate *ᵥ u) hu) 0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single, Pi.smul_apply,
      Pi.smul_apply, col_apply, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero, hsub] at h
    have h' : (typeA (n + 1)).cartan.det * ((n : ℤ) + 1) =
        (((n : ℤ) + 1) + 1) * (typeA n).cartan.det := by
      simpa [mul_comm] using h
    have ih : (typeA n).cartan.det = (n : ℤ) + 1 := index_typeA n
    rw [ih] at h'
    show (typeA (n + 1)).cartan.det = _
    push_cast
    exact mul_right_cancel₀ (by omega) h'

/-- `(n + 1)` times the form of a weight with the first fundamental weight. -/
theorem scaledWeightForm_typeA_fundamental {n : ℕ} (x : Fin n → ℤ) :
    (typeA n).scaledWeightForm x (fun i => if (i : ℕ) = 0 then 1 else 0) =
      ∑ i, ((n : ℤ) - i) * x i := by
  have hw : (typeA n).toWeight (fun i => (n : ℤ) - i) =
      ((n : ℤ) + 1) • fun i : Fin n => if (i : ℕ) = 0 then (1 : ℤ) else 0 := by
    funext k
    rw [toWeight_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ← typeA_cartan_mulVec_sub n k]
    simp only [mulVec, dotProduct, mul_comm]
  have h := (typeA n).scaledWeightForm_toWeight_left (fun i => (n : ℤ) - i) x
  rw [hw, scaledWeightForm_smul_left, index_typeA, scaledWeightForm_comm] at h
  rw [mul_left_cancel₀ (by omega) h, form]
  exact Finset.sum_congr rfl fun i _ => by
    have : ((typeA n).d i : ℤ) = 1 := rfl
    rw [this]
    ring

/-- The weight `ε_a` of the `a`-th coordinate vector of the vector module pairs with the first
fundamental weight to `(n + 1) [a = 0] - 1`. -/
theorem scaledWeightForm_vectorWeight {n : ℕ} (a : Fin (n + 1)) :
    (typeA n).scaledWeightForm
      (fun i => if a = i.castSucc then 1 else if a = i.succ then -1 else 0)
      (fun i => if (i : ℕ) = 0 then 1 else 0) = if a = 0 then (n : ℤ) else -1 := by
  rw [scaledWeightForm_typeA_fundamental]
  have ha := a.isLt
  have h : ∀ i : Fin n, ((n : ℤ) - i) *
      (if a = i.castSucc then 1 else if a = i.succ then -1 else 0) =
      (if (i : ℕ) = a then (n : ℤ) - i else 0) -
        (if (a : ℕ) = 0 then 0 else if (i : ℕ) = a - 1 then (n : ℤ) - i else 0) := by
    intro i
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  simp only [h, sum_sub_distrib, sum_boole_val (f := fun j => (n : ℤ) - j)]
  by_cases h0 : (a : ℕ) = 0
  · simp only [h0, if_true, sum_const_zero, if_pos (Fin.ext_iff.2 h0 : a = 0)]
    split_ifs <;> omega
  · simp only [if_neg h0, sum_boole_val (f := fun j => (n : ℤ) - j),
      if_neg (fun e : a = 0 => h0 (congrArg Fin.val e)),
      if_pos (show (a : ℕ) - 1 < n by omega)]
    split_ifs <;> omega

end QuantumGroup.CartanDatum
