/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalUniversalRMatrix
import Canon.QuantumGroup.NormalizedPBW

/-!
# The terms of the quasi-R-matrix

The quasi-R-matrix of the quantum group over formal power series is the sum of the terms
`Canon.FormalQuantumGroup.quasiRTerm a d w n`, series over the tensor square of a free algebra.  In
the completed tensor square of the official quantum group the term of `n` is `F_n ⊗ E_n` for the
official pair of normalized monomials `(E_n, F_n)`.

## Main results

* `Published3.Links.FormalQuantumGroup.term_eq_tmul`: the official terms of the quasi-R-matrix.
* `Published3.Links.FormalQuantumGroup.uhSquare_normalizedMonomials`: the terms over the formal
  power series.
-/

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

/-- The product of the numbers `v^l - v^{-l}` for `l ≤ m` is `(v - v⁻¹)^m [m]!`. -/
theorem prod_pow_sub_inv {R : Type*} [CommRing R] (v : Rˣ) (m : ℕ) :
    ∏ l ∈ Finset.Icc 1 m, (((v ^ l : Rˣ) : R) - (((v ^ l)⁻¹ : Rˣ) : R)) =
      ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ m * qFactorial v m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ m.zero_le), ih, qFactorial_succ]
    have h := sub_inv_mul_qInt v ((m : ℤ) + 1)
    rw [zpow_neg, ← Nat.cast_succ, zpow_natCast] at h
    rw [← h]
    push_cast
    ring

/-- The term of `n` of the official quasi-R-matrix is the tensor product of the normalized
monomials `F_n` and `E_n`. -/
theorem term_eq_tmul {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : k⟦X⟧) (w : List I) (n : Fin w.length → ℕ) :
    UhB.quasiRMatrixOp.term k C t w n =
      Hadic.tmul k (UhB.normalizedMonomials k C t w n).2 (UhB.normalizedMonomials k C t w n).1 := by
  have h : UhB.normalizedPosMonomial k C t w n = (List.ofFn fun r : Fin w.length =>
      ((((UhB.q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) •
        UhB.posRootVector k C t w r ^ n r).reverse.prod := by
    simp only [UhB.normalizedPosMonomial, UhB.posDividedMonomial, dividedPowerB,
      prod_reverse_ofFn_smul, smul_smul, ← Finset.prod_mul_distrib]
    refine congrArg (· • _) (Finset.prod_congr rfl fun r _ => ?_)
    rw [prod_pow_sub_inv, mul_assoc,
      Ring.mul_inverse_cancel _ (UhB.isUnit_qFactorial_q_pow k t (C.d (w.get r)) (n r)), mul_one]
  rw [UhB.normalizedMonomials, UhB.normalizedNegMonomial, UhB.negDividedMonomial,
    ← prod_reverse_ofFn_smul, h]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

/-- **The terms of the quasi-R-matrix.**  For a Cartan datum of finite type and every word, the
official completed tensor square is the one of the proofs, and there `F_n ⊗ E_n` is the class of
the series `quasiRTerm`, for the official pair `(E_n, F_n)` of normalized monomials. -/
theorem uhSquare_normalizedMonomials (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType)
    (w : List I) (n : Fin w.length → ℕ) :
    uhSquare hd (Hadic.tmul k (UhB.normalizedMonomials k C (halfParameter k) w n).2
        (UhB.normalizedMonomials k C (halfParameter k) w n).1) =
      tensorMk C.toOther.a d (quasiRTerm C.toOther.a d w n) := by
  rw [← term_eq_tmul, uhSquare_quasiRTerm hd hC]

end Published3.Links.FormalQuantumGroup
