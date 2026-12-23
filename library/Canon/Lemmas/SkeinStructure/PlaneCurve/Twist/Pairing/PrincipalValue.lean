/-
The lowest term of the principal specialisation of a Schur function.
-/
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.Young.HookLengthRow
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The lowest term of the specialised Schur functions at `A = 0`

At `A = 0` the specialisation takes `h_k` to `1 / (Q)_k`.  The determinant of Jacobi and Trudi,
its rows and columns scaled, is an alternant in the powers `Q ^ β`, `β i = μ i + N - 1 - i`, so it
begins at `Q ^ ∑ i μ i` with coefficient `1`.

## Main results

* `SkeinStructure.PlaneCurve.coeff_unknotEval_schur_lowest`.
-/

noncomputable section

open Finset
open Ring (qPochhammer)
open SymmetricFunction (schur)
open PowerSeries (X)

namespace SkeinStructure.PlaneCurve


/-- The product `(Q)_k`, the q-Pochhammer symbol of `Q` to the base `Q`. -/
theorem qPochhammer_X_X (k : ℕ) :
    qPochhammer (X : PowerSeries ℤ) X k = ∏ i ∈ range k, (1 - (X : PowerSeries ℤ) ^ (i + 1)) := by
  simp only [Ring.qPochhammer, pow_succ']

/-- `(Q)_k` has the constant coefficient `1`. -/
theorem constantCoeff_qPochhammer (k : ℕ) :
    PowerSeries.constantCoeff (qPochhammer (X : PowerSeries ℤ) X k) = 1 := by
  simp [qPochhammer_X_X, map_prod]

/-- The sum of the products `i (N - 1 - i)`. -/
theorem sum_mul_sub_eq_sum_choose (N : ℕ) :
    ∑ i ∈ range N, i * (N - 1 - i) = ∑ j ∈ range N, j.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ _ N, sum_range_succ _ N, Nat.add_sub_cancel, Nat.sub_self, mul_zero,
      add_zero, ← ih, Nat.choose_two_right, ← sum_range_id, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hlt := mem_range.1 hi
    obtain ⟨d, rfl⟩ : ∃ d, N = i + 1 + d := ⟨N - (i + 1), by omega⟩
    rw [show i + 1 + d - i = d + 1 by omega, show i + 1 + d - 1 - i = d by omega]
    ring

/-- A product of differences of powers through `(Q)_k`. -/
theorem X_pow_choose_mul_qPochhammer {b : ℕ} :
    ∀ m ≤ b, X ^ m.choose 2 * (qPochhammer (X : PowerSeries ℤ) X b) =
      (qPochhammer (X : PowerSeries ℤ) X (b - m)) * ∏ t ∈ range m, (X ^ t - X ^ b) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨d, rfl⟩ : ∃ d, b = d + (m + 1) := ⟨b - (m + 1), by omega⟩
    have h := ih (by omega)
    rw [show d + (m + 1) - m = d + 1 by omega, qPochhammer_X_X, qPochhammer_X_X,
      prod_range_succ _ d] at h
    rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_assoc, qPochhammer_X_X,
      h, Nat.add_sub_cancel, qPochhammer_X_X, prod_range_succ _ m,
      show (X : PowerSeries ℤ) ^ (d + (m + 1)) =
        X ^ m * X ^ (d + 1) by rw [← pow_add]; ring_nf]
    ring

/-- **The specialised Schur function begins at the sum of the row indices with coefficient `1`.** -/
theorem coeff_unknotEval_schur_lowest (μ : YoungDiagram) :
    (∀ l, l < ∑ c ∈ μ.cells, c.1 → PowerSeries.coeff l
        (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) (unknotEval (schur ℤ μ))) = 0) ∧
      PowerSeries.coeff (∑ c ∈ μ.cells, c.1)
        (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) (unknotEval (schur ℤ μ))) = 1 := by
  classical
  set N := μ.colLen 0 with hN
  let h : ℕ → PowerSeries ℤ := fun k => PowerSeries.invOfUnit (qPochhammer X X k) 1
  have hq : ∀ k, (qPochhammer (X : PowerSeries ℤ) X k) * h k = 1 := fun k =>
    PowerSeries.mul_invOfUnit _ _ (constantCoeff_qPochhammer k)
  have hval : ∀ m, (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))).comp unknotEval
      (MvPolynomial.X m) = h (m + 1) := fun m => by
    refine left_inv_eq_right_inv ?_ (hq (m + 1))
    rw [RingHom.comp_apply, unknotEval, MvPolynomial.eval₂Hom_X', map_prod, qPochhammer_X_X,
      ← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rw [map_mul, show (1 : PowerSeries ℤ) - X ^ (i + 1) =
      PowerSeries.map (Polynomial.evalRingHom (0 : ℤ)) (1 - X ^ (i + 1)) by simp,
      mul_assoc, ← map_mul, PowerSeries.invOfUnit_mul _ _ (by simp), map_one, mul_one]
    simp
  set b : Fin N → ℕ := fun i => μ.rowLen i + (N - 1 - (i : ℕ)) with hb
  set D := (PowerSeries.map (Polynomial.evalRingHom (0 : ℤ))) (unknotEval (schur ℤ μ)) with hD
  have hjt : D = Matrix.det (Matrix.of fun i j : Fin N =>
      JacobiTrudi.extend h ((b i : ℤ) - (N - 1 - (j : ℕ) : ℕ))) := by
    rw [hD, ← RingHom.comp_apply,
      JacobiTrudi.map_schur _ (by simpa [qPochhammer_X_X] using hq 0) hval μ le_rfl,
      JacobiTrudi.jtDet]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.of_apply, hb]
    congr 1
    have := i.isLt
    have := j.isLt
    omega
  have hent : ∀ i j : Fin N, X ^ (N - 1 - (j : ℕ)).choose 2 *
      ((qPochhammer (X : PowerSeries ℤ) X (b i)) *
      JacobiTrudi.extend h ((b i : ℤ) - (N - 1 - (j : ℕ) : ℕ))) =
        ∏ t ∈ range (N - 1 - (j : ℕ)), (X ^ t - X ^ b i) := by
    intro i j
    rw [JacobiTrudi.extend]
    split_ifs with hle
    · have hle' : N - 1 - (j : ℕ) ≤ b i := by omega
      rw [← mul_assoc, X_pow_choose_mul_qPochhammer _ hle', mul_right_comm,
        show ((b i : ℤ) - (N - 1 - (j : ℕ) : ℕ)).toNat = b i - (N - 1 - (j : ℕ)) by omega, hq,
        one_mul]
    · rw [mul_zero, mul_zero, prod_eq_zero (mem_range.2 (show b i < N - 1 - (j : ℕ) by omega))
        (sub_self _)]
  set y : Fin N → PowerSeries ℤ := fun i => X ^ b i.rev with hy
  have hstrict : ∀ i j : Fin N, i < j → b i.rev < b j.rev := by
    intro i j hij
    have h1 : ((j.rev : Fin N) : ℕ) < i.rev := Fin.rev_lt_rev.2 hij
    have := μ.rowLen_anti _ _ h1.le
    have := i.rev.isLt
    simp only [hb]
    omega
  have hdet : (X ^ ∑ j : Fin N, (N - 1 - (j : ℕ)).choose 2) *
      ((∏ i, (qPochhammer (X : PowerSeries ℤ) X (b i))) * D) =
        ∏ i : Fin N, ∏ j ∈ Ioi i, (y i - y j) := by
    let p : Fin N → Polynomial (PowerSeries ℤ) := fun j =>
      ∏ t ∈ range (j : ℕ), (Polynomial.X + Polynomial.C (X ^ t))
    have hvan := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => -y i) p
      (fun j => by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C _,
          sum_congr rfl fun t _ => Polynomial.natDegree_X_add_C _]
        simp)
      fun j => Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C _
    rw [Matrix.det_vandermonde] at hvan
    rw [show ∏ i : Fin N, ∏ j ∈ Ioi i, (y i - y j) =
      ∏ i : Fin N, ∏ j ∈ Ioi i, (-y j - -y i) from
        prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring, hvan, hjt,
      ← Matrix.det_mul_column, ← prod_pow_eq_pow_sum, ← Matrix.det_mul_row,
      ← Matrix.det_submatrix_equiv_self Fin.revPerm]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, hent, p,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    refine prod_congr ?_ fun t _ => by simp [hy]; ring
    simp only [Fin.val_rev]
    congr 1
    omega
  have hexp : ∑ i : Fin N, (Ioi i).card * b i.rev =
      ∑ j : Fin N, (N - 1 - (j : ℕ)).choose 2 + ∑ c ∈ μ.cells, c.1 := by
    rw [← Equiv.sum_comp Fin.revPerm fun i : Fin N => (Ioi i).card * b i.rev,
      ← Equiv.sum_comp Fin.revPerm fun j : Fin N => (N - 1 - (j : ℕ)).choose 2]
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.card_Ioi, Fin.val_rev, hb]
    rw [Fin.sum_univ_eq_sum_range (fun i => (N - 1 - (N - (i + 1))) * (μ.rowLen i + (N - 1 - i))),
      Fin.sum_univ_eq_sum_range (fun i => (N - 1 - (N - (i + 1))).choose 2),
      YoungDiagram.sum_cells_eq_sum_rows μ hN.symm.le]
    have e : ∀ i ∈ range N, N - 1 - (N - (i + 1)) = i := fun i hi => by
      have := mem_range.1 hi
      omega
    rw [sum_congr rfl fun i hi => by rw [e i hi, mul_add],
      sum_congr rfl (fun i hi => by rw [e i hi] : ∀ i ∈ range N,
        (N - 1 - (N - (i + 1))).choose 2 = i.choose 2), sum_add_distrib, sum_mul_sub_eq_sum_choose]
    simp [sum_const, mul_comm, add_comm]
  set U : PowerSeries ℤ := ∏ i : Fin N, ∏ j ∈ Ioi i,
    (1 - X ^ (b j.rev - b i.rev)) with hU
  have hfac : ∏ i : Fin N, ∏ j ∈ Ioi i, (y i - y j) =
      X ^ (∑ i : Fin N, (Ioi i).card * b i.rev) * U := by
    rw [← prod_pow_eq_pow_sum, hU, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm ((Ioi i).card), pow_mul, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hlt := hstrict i j (mem_Ioi.1 hj)
    rw [hy, mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [hfac, hexp, pow_add, mul_assoc] at hdet
  have hmain := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hdet
  have hP : PowerSeries.constantCoeff (∏ i, (qPochhammer (X : PowerSeries ℤ) X (b i))) = 1 := by
    simp [map_prod, constantCoeff_qPochhammer]
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    simp only [hU, map_prod]
    refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
    have := hstrict i j (mem_Ioi.1 hj)
    simp [zero_pow (show b j.rev - b i.rev ≠ 0 by omega)]
  have hDeq : D = X ^ (∑ c ∈ μ.cells, c.1) *
      (U * PowerSeries.invOfUnit (∏ i, (qPochhammer (X : PowerSeries ℤ) X (b i))) 1) := by
    rw [← mul_assoc, ← hmain, mul_right_comm, PowerSeries.mul_invOfUnit _ _ hP, one_mul]
  refine ⟨fun l hl => ?_, ?_⟩ <;> rw [hDeq, PowerSeries.coeff_X_pow_mul']
  · rw [if_neg (by omega)]
  · rw [if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hU0,
      PowerSeries.constantCoeff_invOfUnit]
    simp

end SkeinStructure.PlaneCurve
