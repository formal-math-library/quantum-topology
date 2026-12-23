import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Coefficient
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The infinitesimal action on Bott–Samelson coordinates

The first coefficient `dividedE C w l j 1` of the action of `exp (c e_j)` is multiplication by
`l j` times the sum of the coordinates of colour `j` plus a vector field. Its commutator with the
derivative in the first coordinate is zero for the other colours, and minus the weight for the
colour of that coordinate.

## Main statements

* `Canon.BottSamelson.dividedE_one_apply`: the closed formula.
* `Canon.BottSamelson.dividedE_one_pderiv_of_ne`, `dividedE_one_pderiv_self`: the commutators.
-/

noncomputable section

open Finset MvPolynomial

namespace Canon.BottSamelson

variable {I : Type*} (C : GeneralizedCartanMatrix I) [DecidableEq I]
  {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → I) (l : I → ℤ)

/-- The coefficient of the vector field of `e_j` at the coordinate `k`. -/
def fieldCoeff (j : I) (k : Fin n) : MvPolynomial (Fin n) R :=
  (-C.a j (w k)) • (precedingSum w j k * X k) - if w k = j then X k * X k else 0

lemma coeff_one_mul_of_constantCoeff {A : Type*} [CommRing A] (u v : PowerSeries A) :
    PowerSeries.coeff 1 (u * v) = PowerSeries.constantCoeff u * PowerSeries.coeff 1 v +
      PowerSeries.coeff 1 u * PowerSeries.constantCoeff v := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

lemma coeff_one_zpow_pivot (j : I) (k : ℕ) (z : ℤ) :
    PowerSeries.coeff 1 (↑(pivot (R := R) w j k ^ z) : PowerSeries (MvPolynomial (Fin n) R)) =
      z • precedingSum w j k := by
  induction z using Int.induction_on with
  | zero => simp [PowerSeries.coeff_one]
  | succ z ih =>
    rw [zpow_add, zpow_one, Units.val_mul, coeff_one_mul_of_constantCoeff, ih,
      constantCoeff_zpow_pivot, constantCoeff_pivot, add_smul, one_smul]
    simp [pivot, add_comm]
  | pred z ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, coeff_one_mul_of_constantCoeff, ih,
      constantCoeff_zpow_pivot, sub_smul, one_smul]
    simp [pivot, sub_eq_add_neg, add_comm]

lemma coeff_one_scale_mul_X (j : I) (k : Fin n) :
    X k * PowerSeries.coeff 1 (↑(scale (R := R) C w j k) : PowerSeries (MvPolynomial (Fin n) R)) =
      fieldCoeff C w j k := by
  unfold scale fieldCoeff
  have h : PowerSeries.coeff 1
      (↑(pivot (R := R) w j (k + 1))⁻¹ : PowerSeries (MvPolynomial (Fin n) R)) =
      -precedingSum w j (k + 1) := by simp [pivot]
  have h1 : PowerSeries.coeff 1 (↑(pivot (R := R) w j k) : PowerSeries (MvPolynomial (Fin n) R)) =
      precedingSum w j k := by simp [pivot]
  have h0 : PowerSeries.constantCoeff
      (↑(pivot (R := R) w j (k + 1))⁻¹ : PowerSeries (MvPolynomial (Fin n) R)) = 1 := by
    simp [pivot]
  split_ifs with hk
  · rw [Units.val_mul, Units.val_mul, coeff_one_mul_of_constantCoeff,
      coeff_one_mul_of_constantCoeff, map_mul, coeff_one_zpow_pivot, constantCoeff_zpow_pivot,
      constantCoeff_pivot, h, h1, h0, precedingSum_succ, if_pos hk]
    simp only [zsmul_eq_mul]
    ring
  · rw [Units.val_mul, coeff_one_mul_of_constantCoeff, coeff_one_zpow_pivot]
    simp
    ring

lemma coeff_one_expSubst (j : I) (P : MvPolynomial (Fin n) R) :
    PowerSeries.coeff 1 (expSubst C w j P) = ∑ k, fieldCoeff C w j k * pderiv k P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [expSubst, PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq, mul_add, sum_add_distrib]
  | mul_X p k hp =>
    have hX : expSubst C w j (X k : MvPolynomial (Fin n) R) =
        PowerSeries.C (X k) * (scale (R := R) C w j k : PowerSeries (MvPolynomial (Fin n) R)) := by
      simp [expSubst]
    rw [map_mul, coeff_one_mul_of_constantCoeff, hp, constantCoeff_expSubst,
      constantCoeff_expSubst, hX, PowerSeries.coeff_C_mul, coeff_one_scale_mul_X, sum_mul]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, mul_add,
      sum_add_distrib, ← mul_assoc]
    rw [sum_ite_eq, if_pos (mem_univ _), mul_comm p]
    ring

/-- The closed formula for the action of `e_j`. -/
theorem dividedE_one_apply (j : I) (P : MvPolynomial (Fin n) R) :
    dividedE C w l j 1 P =
      l j • (precedingSum w j n * P) + ∑ k, fieldCoeff C w j k * pderiv k P := by
  rw [dividedE_apply, expAct_apply, coeff_one_mul_of_constantCoeff, constantCoeff_zpow_pivot,
    constantCoeff_expSubst, coeff_one_zpow_pivot, coeff_one_expSubst, one_mul, add_comm,
    smul_mul_assoc]

omit [DecidableEq I] in
/-- The weighted Euler identity. -/
lemma sum_smul_X_mul_pderiv (i : I) {ν : I →₀ ℕ} {P : MvPolynomial (Fin n) R}
    (hP : IsWeightedHomogeneous (letterWeight w) P ν) :
    l i • P - ∑ k, C.a i (w k) • (X k * pderiv k P) =
      DividedPresentation.stringWeight C l i ν • P := by
  rw [P.as_sum]
  simp only [smul_sum, map_sum, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [← hP (mem_support_iff.1 hm), ← DividedPresentation.pairing_eq_stringWeight, pairing]
  simp only [X_mul_pderiv_monomial, ← natCast_zsmul, smul_smul, ← sum_smul, ← sub_smul, mul_comm]

variable {w : Fin (n + 1) → I}

lemma pderiv_precedingSum (j : I) (k : ℕ) :
    pderiv 0 (precedingSum (R := R) w j k) = if 0 < k ∧ w 0 = j then 1 else 0 := by
  simp only [precedingSum, map_sum, sum_filter]
  rw [Fintype.sum_eq_single 0 fun p hp => ?_]
  · split_ifs with h h' h' <;> simp_all
  · simp [apply_ite (pderiv (0 : Fin (n + 1))), pderiv_X_of_ne hp]

omit [DecidableEq I] in
lemma pderiv_comm {m : ℕ} (a b : Fin m) (P : MvPolynomial (Fin m) R) :
    pderiv a (pderiv b P) = pderiv b (pderiv a P) := by
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  rcases eq_or_ne a b with rfl | h
  · rfl
  · simp [add_right_comm d, h, h.symm]
    ring

/-- `e_j` commutes with the first derivative when the colours differ. -/
theorem dividedE_one_pderiv_of_ne {j : I} (hj : j ≠ w 0) (P : MvPolynomial (Fin (n + 1)) R) :
    dividedE C w l j 1 (pderiv 0 P) = pderiv 0 (dividedE C w l j 1 P) := by
  have hS : ∀ k, pderiv 0 (precedingSum (R := R) w j k) = 0 := fun k => by
    simp [pderiv_precedingSum, Ne.symm hj]
  have hA : ∀ k, pderiv 0 (fieldCoeff (R := R) C w j k) = 0 := fun k => by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [fieldCoeff, Ne.symm hj]
    · simp [fieldCoeff, hS, pderiv_X_of_ne hk, apply_ite (pderiv (0 : Fin (n + 1)))]
  simp only [dividedE_one_apply, map_add, map_zsmul, map_sum, pderiv_mul, hS, hA, zero_mul,
    zero_add, pderiv_comm (0 : Fin (n + 1))]

/-- The commutator with the first derivative, for the colour of the first coordinate. -/
theorem dividedE_one_pderiv_self {ν : I →₀ ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : IsWeightedHomogeneous (letterWeight w) P ν) :
    dividedE C w l (w 0) 1 (pderiv 0 P) - pderiv 0 (dividedE C w l (w 0) 1 P) =
      (-DividedPresentation.stringWeight C l (w 0) ν) • P := by
  have hA : ∀ k, pderiv 0 (fieldCoeff (R := R) C w (w 0) k) = (-C.a (w 0) (w k)) • X k := fun k =>
      by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [fieldCoeff, C.a_self]
      ring
    · simp [fieldCoeff, pderiv_precedingSum, pderiv_X_of_ne hk,
        Fin.pos_iff_ne_zero.2 hk,
        apply_ite (pderiv (0 : Fin (n + 1)))]
  rw [neg_smul, ← sum_smul_X_mul_pderiv C w l (w 0) hP]
  simp only [dividedE_one_apply, map_add, map_zsmul, map_sum, pderiv_mul, hA,
    pderiv_comm (0 : Fin (n + 1)), pderiv_precedingSum, Nat.succ_pos, true_and, if_true,
    one_mul, smul_add, sum_add_distrib, neg_smul, neg_mul,
    sum_neg_distrib, smul_mul_assoc]
  abel

end Canon.BottSamelson

end
