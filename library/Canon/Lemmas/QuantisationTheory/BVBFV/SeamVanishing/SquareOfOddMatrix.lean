/-
The square of a matrix with anticommuting entries.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The square of a matrix with anticommuting entries

If the entries of a square matrix `Z` anticommute with each other, as one-forms do, then the traces
of the even powers of `Z` vanish by cyclicity.  A matrix over a commutative torsion-free ring all
whose powers are traceless has determinant `det (1 + X A) = 1`, so its characteristic polynomial
is a power of the variable.  Hence the square of `Z`, a matrix of commuting two-forms, has
determinant zero and `det (c + Z²) = c ^ n`.

This is the algebra behind the vanishing of loops of a cluster at a seam: two horizontal Gaussian
components give the determinant of such a square.

This file contains lemmas and auxiliary definitions only.
-/

open Matrix Polynomial

namespace QuantisationTheory.BVBFV

variable {n : Type*} [Fintype n] [DecidableEq n]

section Anticommuting

variable {E : Type*} [Ring E] {Z : Matrix n n E}
  (hZ : ∀ a b c d, Z a b * Z c d = -(Z c d * Z a b))

include hZ in
/-- An entry of `Z` passes an entry of the `k`th power with the sign `(-1) ^ k`. -/
theorem entry_mul_pow_entry (k : ℕ) (a b c d : n) :
    Z a b * (Z ^ k) c d = (-1 : E) ^ k * ((Z ^ k) c d * Z a b) := by
  induction k generalizing c d with
  | zero => by_cases h : c = d <;> simp [h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, ih, mul_assoc ((-1 : E) ^ k), mul_assoc ((Z ^ k) c e) (Z a b), hZ a b e d,
      pow_succ, mul_neg, mul_neg, ← mul_assoc ((Z ^ k) c e)]
    simp [mul_assoc]

include hZ in
/-- The trace of an even positive power of a matrix with anticommuting entries is zero. -/
theorem trace_even_pow_eq_zero [IsAddTorsionFree E] (j : ℕ) :
    (Z ^ (2 * (j + 1))).trace = 0 := by
  have hodd : (-1 : E) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  have hflip : (Z * Z ^ (2 * j + 1)).trace = -(Z ^ (2 * j + 1) * Z).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm (f := fun a b => (Z ^ (2 * j + 1)) a b * Z b a), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [entry_mul_pow_entry hZ, hodd, neg_one_mul]
  rw [← pow_succ', ← pow_succ, eq_neg_iff_add_eq_zero, ← two_nsmul] at hflip
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
  exact nsmul_right_injective two_ne_zero (by simpa using hflip)

end Anticommuting

section Traceless

variable {R : Type*} [CommRing R] {A : Matrix n n R}

/-- If all positive powers of `A` are traceless and `B` inverts `1 + X A` over power series, then
`A B` is traceless too. -/
theorem trace_inv_mul_eq_zero (hA : ∀ j : ℕ, (A ^ (j + 1)).trace = 0)
    {B : Matrix n n (PowerSeries R)}
    (hB : B + (PowerSeries.X : PowerSeries R) • (A.map PowerSeries.C * B) = 1) :
    (A.map PowerSeries.C * B).trace = 0 := by
  set A' : Matrix n n (PowerSeries R) := A.map PowerSeries.C with hA'
  have htr : ∀ j : ℕ, (A' ^ (j + 1)).trace = 0 := fun j => by
    rw [hA', ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace, hA, map_zero]
  have hstep : ∀ j : ℕ,
      (A' ^ (j + 1) * B).trace = -(PowerSeries.X * (A' ^ (j + 2) * B).trace) := fun j => by
    have h := congrArg (fun C => (A' ^ (j + 1) * C).trace) hB
    simp only [mul_add, Matrix.mul_smul, ← mul_assoc, ← pow_succ, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, htr] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdvd : ∀ k j : ℕ, PowerSeries.X ^ k ∣ (A' ^ (j + 1) * B).trace := by
    intro k
    induction k with
    | zero => exact fun j => by simp
    | succ k ih =>
      intro j
      rw [hstep, dvd_neg, pow_succ']
      exact mul_dvd_mul_left _ (ih (j + 1))
  ext k
  obtain ⟨c, hc⟩ := hdvd (k + 1) 0
  rw [pow_one] at hc
  rw [hc, PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

/-- If all positive powers of `A` are traceless and `R` is torsion free, `det (1 + X A) = 1`. -/
theorem det_one_add_X_smul_eq_one [IsAddTorsionFree R] (hA : ∀ j : ℕ, (A ^ (j + 1)).trace = 0) :
    det (1 + (X : R[X]) • A.map C) = 1 := by
  set p : R[X] := det (1 + (X : R[X]) • A.map C) with hp
  set B : Matrix n n (PowerSeries R) := 1 + (PowerSeries.X : PowerSeries R) • A.map PowerSeries.C
    with hB
  have hdet : (p : PowerSeries R) = B.det := by
    rw [hp, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [hB, h] <;> exact mul_comm _ _
  have h0 : p.coeff 0 = 1 := by
    rw [hp, coeff_zero_eq_eval_zero, eval_det_add_X_smul]
    simp
  have hunit : IsUnit B.det := by
    rw [← hdet, PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, h0]
    exact isUnit_one
  have hinv : B⁻¹ + (PowerSeries.X : PowerSeries R) • (A.map PowerSeries.C * B⁻¹) = 1 := by
    rw [← Matrix.smul_mul]
    nth_rewrite 1 [← Matrix.one_mul B⁻¹]
    rw [← Matrix.add_mul, ← hB]
    exact Matrix.mul_nonsing_inv B hunit
  have hM : (B⁻¹ * A.map PowerSeries.C).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_inv_mul_eq_zero hA hinv
  have hderiv : ((derivative p : R[X]) : PowerSeries R) = 0 := by
    have hfac : (p.map PowerSeries.C).comp (C PowerSeries.X + X) =
        C B.det * det (1 + (X : (PowerSeries R)[X]) • (B⁻¹ * A.map PowerSeries.C).map C) := by
      rw [RingHom.map_det C B, RingHom.mapMatrix_apply, ← det_mul, hp, ← coe_mapRingHom,
        RingHom.map_det, ← coe_compRingHom_apply, RingHom.map_det, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv B hunit, Matrix.one_mul]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [hB, h] <;> ring
    have h := congrArg (fun q => (derivative q).eval 0) hfac
    simp only [derivative_comp, derivative_map, derivative_C_mul, eval_mul, eval_C, eval_comp,
      derivative_det_one_add_X_smul, hM, mul_zero, derivative_add, derivative_C, derivative_X,
      zero_add, one_mul, eval_add, eval_X, add_zero, eval_map] at h
    rwa [Polynomial.eval₂_C_X_eq_coe] at h
  rw [Polynomial.coe_eq_zero_iff] at hderiv
  ext k
  cases k with
  | zero => simp [h0]
  | succ k =>
    have hk := congrArg (fun q => q.coeff k) hderiv
    simp only [coeff_derivative, coeff_zero] at hk
    rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul] at hk
    rw [coeff_one, if_neg (Nat.succ_ne_zero k)]
    exact nsmul_right_injective (Nat.succ_ne_zero k) (by simpa using hk)

/-- If all positive powers of `A` are traceless and `R` is torsion free, the characteristic
polynomial of `A` is a power of the variable. -/
theorem charpoly_eq_X_pow [IsAddTorsionFree R] (hA : ∀ j : ℕ, (A ^ (j + 1)).trace = 0) :
    A.charpoly = X ^ Fintype.card n := by
  nontriviality R
  have hneg : ∀ j : ℕ, ((-A) ^ (j + 1)).trace = 0 := fun j => by
    rw [← neg_one_smul R A, smul_pow, Matrix.trace_smul, hA, smul_zero]
  have hrev : A.charpolyRev = 1 := by
    have h := det_one_add_X_smul_eq_one hneg
    rwa [Matrix.map_neg _ (fun a => map_neg C a), smul_neg, ← sub_eq_add_neg] at h
  have h : (A.charpoly.reflect (Fintype.card n)) = 1 := by
    rw [← charpoly_natDegree_eq_dim A, ← reverse, reverse_charpoly, hrev]
  calc A.charpoly = (A.charpoly.reflect (Fintype.card n)).reflect (Fintype.card n) := by
        rw [reflect_reflect]
    _ = X ^ Fintype.card n := by rw [h, reflect_one]

end Traceless

/-- If `f A` is the square of a matrix with anticommuting entries, `det (c + A) = c ^ n`.  In
particular the determinant of such a square vanishes in positive size. -/
theorem det_add_smul_one_of_square {E : Type*} [Ring E] [IsAddTorsionFree E] {R : Type*}
    [CommRing R] (f : R →+* E) (hf : Function.Injective f) {Z : Matrix n n E}
    (hZ : ∀ a b c d, Z a b * Z c d = -(Z c d * Z a b)) {A : Matrix n n R}
    (hA : A.map f = Z * Z) (c : R) :
    det (A + c • (1 : Matrix n n R)) = c ^ Fintype.card n := by
  have : IsAddTorsionFree R := hf.isAddTorsionFree f.toAddMonoidHom
  have htr : ∀ j : ℕ, (A ^ (j + 1)).trace = 0 := fun j => hf <| by
    rw [map_zero, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow,
      RingHom.mapMatrix_apply, hA, ← sq, ← pow_mul]
    exact trace_even_pow_eq_zero hZ j
  have h := charpoly_eq_X_pow (A := -A) fun j => by
    rw [← neg_one_smul R A, smul_pow, Matrix.trace_smul, htr, smul_zero]
  have hev := congrArg (Polynomial.eval c) h
  rw [Matrix.eval_charpoly, eval_pow, eval_X, sub_neg_eq_add, add_comm] at hev
  rwa [Matrix.scalar_apply, ← smul_one_eq_diagonal] at hev

/-- The square of a matrix with anticommuting entries has determinant zero in positive size. -/
theorem det_eq_zero_of_square {E : Type*} [Ring E] [IsAddTorsionFree E] {R : Type*} [CommRing R]
    (f : R →+* E) (hf : Function.Injective f) [Nonempty n] {Z : Matrix n n E}
    (hZ : ∀ a b c d, Z a b * Z c d = -(Z c d * Z a b)) {A : Matrix n n R}
    (hA : A.map f = Z * Z) : A.det = 0 := by
  simpa [zero_pow Fintype.card_ne_zero] using det_add_smul_one_of_square f hf hZ hA 0

end QuantisationTheory.BVBFV
