/-
The multiplicative formula for the universal R-matrix of the h-adic quantum group, for the
coproduct with the Cartan elements on the right of the raising generators.
-/
import Canon.Lemmas.Hadic.RMatrixTwist
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.QuantumGroup.UhBraid.Transfer
import Canon.Lemmas.QuantumGroup.UhHopf

/-!
# The multiplicative formula

The flip of `D Θ⁻¹` is `D` times the ordered product of the `q`-exponentials
`exp_{v_r⁻²} ((v_r - v_r⁻¹) • E_r ⊗̂ F_r)` over the positions of the word.  Along a longest word it
is a universal R-matrix for the opposite of the coproduct of `UhB`, in which
`E_i ↦ 1 ⊗̂ E_i + E_i ⊗̂ K_i`, and it does not depend on the word.

## Main results

* `QuantumGroup.UhB.completedTensorComm_rMatrixOp`: the flip as the ordered product.
* `QuantumGroup.UhB.isUniversalRMatrix_completedTensorComm_rMatrixOp`: its universality.
* `QuantumGroup.UhB.qExpTerm_zpow_neg_two`: the terms of `exp_{v⁻²}` are
  `v^(m (m - 1) / 2) x ^ m / [m]_v!`.
* `QuantumGroup.UhB.mul_invPairing_mul_eq_inv`: the coefficients of `D` are the inverse of the
  matrix `a_ij / d_j`.
-/

open PowerSeries

namespace QuantumGroup

/-- The unbalanced number `1 + v^(-2) + ⋯ + v^(-2 j)` is `v^(-j) [j + 1]_v`. -/
theorem sum_range_zpow_neg_two_eq {R : Type*} [CommRing R] (v : Rˣ) (j : ℕ) :
    ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l =
      ((v ^ (-(j : ℤ)) : Rˣ) : R) * qInt v ((j : ℤ) + 1) := by
  have h : ((j : ℤ) + 1).natAbs = j + 1 := by omega
  rw [qInt, Int.sign_eq_one_of_pos (by omega), h, Int.cast_one, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
  push_cast
  ring_nf

/-- The factorial at the base `v⁻²` is `v^(-m (m - 1) / 2) [m]_v!`. -/
theorem prod_sum_range_zpow_neg_two_eq {R : Type*} [CommRing R] (v : Rˣ) (m : ℕ) :
    ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Rˣ) : R) ^ l =
      ((v ^ (-(m.choose 2 : ℤ)) : Rˣ) : R) * qFactorial v m := by
  induction m with
  | zero => simp [qFactorial]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, sum_range_zpow_neg_two_eq, qFactorial, qFactorial,
      Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right, mul_mul_mul_comm,
      ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I]

section Product

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

omit [Fintype I] [DecidableEq I] in
/-- The terms of the `q`-exponential at the base `v⁻²`, `v = e^{d t h}`, are
`v^(m (m - 1) / 2) x ^ m / [m]_v!`. -/
theorem qExpTerm_zpow_neg_two {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (d : ℕ) (x : A) (m : ℕ) :
    Hadic.qExpTerm k (((q k t ^ d) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) x m =
      ((((q k t ^ d) ^ (m.choose 2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) *
        Ring.inverse (qFactorial (q k t ^ d) m)) • x ^ m := by
  obtain ⟨u, hu⟩ := isUnit_qFactorial_q_pow k t d m
  have h : ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
        (((q k t ^ d) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l =
      (((q k t ^ d) ^ (-(m.choose 2 : ℤ)) * u : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [prod_sum_range_zpow_neg_two_eq, Units.val_mul, hu]
  rw [Hadic.qExpTerm_eq_smul k _ (by rw [h]; exact Units.isUnit _), h, Ring.inverse_unit, ← hu,
    Ring.inverse_unit, ← Units.val_mul, mul_inv, zpow_neg, inv_inv]

/-- **The flip of `D Θ⁻¹`** along every word: the Cartan part times the product, from the first
position to the last, of the `q`-exponentials at `E_r ⊗̂ F_r`. -/
theorem completedTensorComm_rMatrixOp (hC : C.IsFiniteType) (w : List I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrixOp k C t hC w) =
      ↑(diagonalPart k C t hC) *
        (List.ofFn fun r : Fin w.length =>
          Hadic.qExp k (((q k t ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k (posRootVector k C t w r) (negRootVector k C t w r))).prod := by
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi, map_mul, completedTensorComm_cartan,
    completedTensorComm_map_quasi, map_list_prod, List.map_ofFn]
  refine congrArg₂ (· * ·) rfl (congrArg List.prod (congrArg List.ofFn (funext fun r => ?_)))
  rw [Function.comp_apply, Hadic.map_qExp k _ _
      (Hadic.isUnit_prod_sum_range_pow_of_forall
        (isUnit_sum_range_zpow_neg_two k (isUnit_qFactorial_q_pow k t (C.d (w.get r)))))
      (exists_q_pow_sub_inv_smul_eq k t _ _), map_smul, Hadic.completedTensorComm_tmul]

omit [Fintype I] [DecidableEq I] in
/-- The opposite coproduct sends `E_i` to `1 ⊗̂ E_i + E_i ⊗̂ K_i`. -/
theorem completedTensorComm_comul_E (i : I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (E k C t i)) =
      Hadic.tmul k 1 (E k C t i) + Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) := by
  rw [comul_E, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul]

omit [Fintype I] [DecidableEq I] in
/-- The opposite coproduct sends `F_i` to `K_i⁻¹ ⊗̂ F_i + F_i ⊗̂ 1`. -/
theorem completedTensorComm_comul_F (i : I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (F k C t i)) =
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i) +
        Hadic.tmul k (F k C t i) 1 := by
  rw [comul_F, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul]

omit [Fintype I] [DecidableEq I] in
/-- The opposite coproduct sends `H_i` to `1 ⊗̂ H_i + H_i ⊗̂ 1`. -/
theorem completedTensorComm_comul_H (i : I) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (H k C t i)) =
      Hadic.tmul k 1 (H k C t i) + Hadic.tmul k (H k C t i) 1 := by
  rw [comul_H, map_add, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul]

end Product

section Universal

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- **The flip of `D Θ⁻¹` is universal for the opposite coproduct**, at a unit constant parameter,
along a reduced word of the longest element. -/
theorem isUniversalRMatrix_completedTensorComm_rMatrixOp (hC : C.IsFiniteType) {c : k}
    (hc : IsUnit c) {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsUniversalRMatrix k
      ((Hadic.completedTensorComm k (UhB k C (PowerSeries.C c)) (UhB k C (PowerSeries.C c))).comp
        (comul k C (PowerSeries.C c)))
      (Hadic.completedTensorComm k (UhB k C (PowerSeries.C c)) (UhB k C (PowerSeries.C c))
        (rMatrixOp k C (PowerSeries.C c) hC w)) :=
  (isUniversalRMatrix_rMatrixOp_C k C hC hc hw).op

/-- The flip of `D Θ⁻¹` does not depend on the reduced word of the longest element. -/
theorem completedTensorComm_rMatrixOp_eq_of_isLongestWord (hC : C.IsFiniteType) {c : k}
    (hc : IsUnit c) {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    Hadic.completedTensorComm k (UhB k C (PowerSeries.C c)) (UhB k C (PowerSeries.C c))
        (rMatrixOp k C (PowerSeries.C c) hC w) =
      Hadic.completedTensorComm k (UhB k C (PowerSeries.C c)) (UhB k C (PowerSeries.C c))
        (rMatrixOp k C (PowerSeries.C c) hC w') :=
  congrArg _ (rMatrixOp_C_eq_of_isLongestWord k C hC hc hw hw')

end Universal

/-- The coefficients `d_i c_ij d_j` of the Cartan part are the entries of the inverse of the
matrix `a_ij / d_j`. -/
theorem mul_invPairing_mul_eq_inv (C : CartanDatum I) (hC : C.IsFiniteType) (i j : I) :
    (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j =
      ((Matrix.of fun a b : I => (C.cartan a b : ℚ) / C.d b)⁻¹ : Matrix I I ℚ) i j := by
  have hd : ∀ a, (C.d a : ℚ) ≠ 0 := fun a => by exact_mod_cast (C.d_pos a).ne'
  have hP := Matrix.mul_nonsing_inv _ (hC.isUnit_det_pairing (C := C))
  have h : (Matrix.of fun a b : I => (C.cartan a b : ℚ) / C.d b) *
      (Matrix.of fun a b : I => (C.d a : ℚ) * rMatrix.invPairing C a b * C.d b) = 1 := by
    ext a b
    have e := congrFun (congrFun hP a) b
    rw [Matrix.mul_apply] at e ⊢
    have e' : ∀ c, (C.cartan a c : ℚ) / C.d c *
        ((C.d c : ℚ) * rMatrix.invPairing C c b * C.d b) =
        ((C.pairing a c : ℚ) * rMatrix.invPairing C c b) * (C.d b / C.d a) := fun c => by
      rw [CartanDatum.pairing]
      push_cast
      field_simp [hd a, hd c]
    simp only [Matrix.of_apply, e', ← Finset.sum_mul]
    rw [rMatrix.invPairing] at *
    simp only [Matrix.of_apply] at e
    rw [e]
    rcases eq_or_ne a b with rfl | hab
    · simp [hd a]
    · simp [hab]
  rw [Matrix.inv_eq_right_inv h, Matrix.of_apply]

end UhB

end QuantumGroup
