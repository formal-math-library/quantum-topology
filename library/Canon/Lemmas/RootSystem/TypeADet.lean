/-
The determinant of the Cartan matrix of type A and its adjugate at the weights of the vector
representation.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.TypeAVector.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Cartan matrix of type `A_n`

Its determinant is `n + 1`, and the scaled weight form pairs a weight `x` with the weight `ε_a` of
the vector representation to `TypeAVector.weightExp a x`.
-/

open Matrix

namespace QuantumGroup

namespace TypeAVector

variable {n : ℕ}

/-- The product of the Cartan matrix of type `A_n` with a vector is a second difference. -/
theorem mulVec_cartan_typeA (g : ℕ → ℤ) (h0 : g 0 = 0) (h1 : g (n + 1) = 0) (i : Fin n) :
    ((CartanDatum.typeA n).cartan *ᵥ fun j : Fin n => g (j.val + 1)) i =
      2 * g (i.val + 1) - g i.val - g (i.val + 2) := by
  rw [← sum_cartan_A_mul g h0 h1 i, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The determinant of the Cartan matrix of type `A_n` is `n + 1`. -/
theorem det_cartan_typeA : (CartanDatum.typeA n).cartan.det = (n : ℤ) + 1 := by
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i ≤ j then (i.val : ℤ) + 1 else 0
  have hAU : ∀ i j : Fin n, i ≤ j → ((CartanDatum.typeA n).cartan * U) i j =
      if i = j then (j.val : ℤ) + 2 else 0 := by
    intro i j hij
    have hn := j.isLt
    have e : ((CartanDatum.typeA n).cartan * U) i j =
        ((CartanDatum.typeA n).cartan *ᵥ
          fun l : Fin n => (fun t : ℕ => if t ≤ j.val + 1 then (t : ℤ) else 0) (l.val + 1)) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, Matrix.of_apply, Fin.le_def,
        Nat.add_le_add_iff_right, Nat.cast_add, Nat.cast_one]
    rw [e, mulVec_cartan_typeA (fun t : ℕ => if t ≤ j.val + 1 then (t : ℤ) else 0) (by simp)
      (by simp)]
    simp only [Fin.ext_iff, Fin.le_def] at hij ⊢
    split_ifs <;> push_cast <;> omega
  have hU : U.det = (n.factorial : ℤ) := by
    rw [Matrix.det_of_isUpperTriangular (M := U) (fun i j (h : j < i) => if_neg (not_le.2 h)),
      ← Finset.prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range]
    push_cast
    exact Finset.prod_congr rfl fun i _ => if_pos le_rfl
  have hprod : ((CartanDatum.typeA n).cartan * U).det = ((n + 1).factorial : ℤ) := by
    rw [Matrix.det_of_isLowerTriangular _ (fun i j (h : i < j) => by rw [hAU i j h.le, if_neg h.ne]),
      ← Finset.prod_range_add_one_eq_factorial, Finset.prod_range_succ', ← Fin.prod_univ_eq_prod_range]
    push_cast
    simp only [hAU _ _ le_rfl, if_true, mul_one]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [Matrix.det_mul, hU, Nat.factorial_succ, Nat.cast_mul] at hprod
  push_cast at hprod
  exact mul_right_cancel₀ (by exact_mod_cast n.factorial_ne_zero) hprod

/-- The coordinates in the fundamental weights of the weight `ε_a` of the vector representation. -/
theorem cartan_mulVec_weightExp (a : Fin (n + 1)) :
    (CartanDatum.typeA n).cartan *ᵥ (fun j => weightExp a (Pi.single j 1)) =
      ((n : ℤ) + 1) • fun i : Fin n =>
        (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0 := by
  have e : (fun j : Fin n => weightExp a (Pi.single j 1)) = fun j : Fin n =>
      (fun t : ℕ => (if a.val < t then (n : ℤ) + 1 else 0) - t) (j.val + 1) := by
    funext j
    simp only [weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
    simp
  rw [e]
  funext i
  rw [mulVec_cartan_typeA (fun t : ℕ => (if a.val < t then (n : ℤ) + 1 else 0) - t) (by simp)
    (by simp [a.isLt])]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> push_cast <;> omega

/-- The scaled weight form pairs `x` with `ε_a` to `weightExp a x`. -/
theorem scaledWeightForm_vectorWeight (a : Fin (n + 1)) (x : Fin n → ℤ) :
    (CartanDatum.typeA n).scaledWeightForm x
        (fun i : Fin n => (if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0) =
      weightExp a x := by
  have h := congrArg ((CartanDatum.typeA n).cartan.adjugate *ᵥ ·) (cartan_mulVec_weightExp a)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_cartan_typeA, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul] at h
  have h' := smul_right_injective (Fin n → ℤ) (show (n : ℤ) + 1 ≠ 0 by omega) h
  rw [CartanDatum.scaledWeightForm, show (fun i => ((CartanDatum.typeA n).d i : ℤ)) = 1 from rfl,
    Matrix.diagonal_one', Matrix.one_mul, ← h']
  simp only [weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
  simp

end TypeAVector

end QuantumGroup
