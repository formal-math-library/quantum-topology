import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev polynomials in the skein normalisation: supplementary lemmas

Skein theory uses the Chebyshev polynomials `T_n` with `T_0 = 2`, `T_1 = x`,
`T_{n+1} = x T_n - T_{n-1}` and `S_n` with `S_0 = 1`, `S_1 = x` and the same recurrence.
In Mathlib these are `Polynomial.Chebyshev.C` and `Polynomial.Chebyshev.S`. This file adds the
facts about them that skein-theoretic arguments keep using and that Mathlib does not yet state:

* `Polynomial.Chebyshev.aeval_C_add_of_mul_eq_one`: `T_n (u + v) = u ^ n + v ^ n` whenever
  `u * v = v * u = 1`, in any (possibly noncommutative) algebra;
* `Polynomial.Chebyshev.C_eq_S_sub_S`: `T_n = S_n - S_{n-2}`;
* `Polynomial.Chebyshev.monic_C_natCast`, `Polynomial.Chebyshev.natDegree_C_natCast`,
  `Polynomial.Chebyshev.monic_S_natCast`, `Polynomial.Chebyshev.natDegree_S_natCast`:
  leading terms;
* `Polynomial.Chebyshev.C_comp_neg_X`: parity, `T_n (-x) = (-1) ^ n T_n (x)`.
-/

namespace Polynomial.Chebyshev

open Polynomial

variable (R : Type*) [CommRing R]

/-- The skein-normalised Chebyshev polynomials of the two kinds are related by
`T_n = S_n - S_{n-2}`, for every integer `n`. -/
theorem C_eq_S_sub_S (n : ℤ) : C R n = S R n - S R (n - 2) := by
  have h1 := C_eq_S_sub_X_mul_S R n
  have h2 := S_eq R n
  linear_combination h1 + h2

/-- Parity of the skein-normalised Chebyshev polynomial of the first kind:
substituting `-X` multiplies `T_n` by `(-1) ^ n`. -/
theorem C_comp_neg_X (n : ℕ) : (C R n).comp (-X) = (-1) ^ n * C R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    have h := C_add_two R (n : ℤ)
    push_cast at ih1 ih2 ⊢
    rw [h, sub_comp, mul_comp, X_comp, ih2, ih1]
    ring

/-- Value of `T_n` at `-x`: it is `(-1) ^ n` times the value at `x`. -/
theorem C_eval_neg (n : ℕ) (x : R) : (C R n).eval (-x) = (-1) ^ n * (C R n).eval x := by
  have h := congrArg (Polynomial.eval x) (C_comp_neg_X R n)
  simpa [eval_comp] using h

variable {R}

/-- In any algebra `B` over `R`, commutative or not, if `u * v = 1` and `v * u = 1` then the
skein-normalised Chebyshev polynomial satisfies `T_n (u + v) = u ^ n + v ^ n`. -/
theorem aeval_C_add_of_mul_eq_one {B : Type*} [Ring B] [Algebra R B] {u v : B}
    (huv : u * v = 1) (hvu : v * u = 1) (n : ℕ) :
    aeval (u + v) (C R n) = u ^ n + v ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two, map_ofNat]
  | one => simp
  | more n ih1 ih2 =>
    have h := C_add_two R (n : ℤ)
    push_cast at ih1 ih2 ⊢
    rw [h, map_sub, map_mul, aeval_X, ih1, ih2]
    have e1 : u * v ^ (n + 1) = v ^ n := by rw [pow_succ', ← mul_assoc, huv, one_mul]
    have e2 : v * u ^ (n + 1) = u ^ n := by rw [pow_succ', ← mul_assoc, hvu, one_mul]
    have e3 : u * u ^ (n + 1) = u ^ (n + 2) := by rw [← pow_succ']
    have e4 : v * v ^ (n + 1) = v ^ (n + 2) := by rw [← pow_succ']
    rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]
    abel

/-- For a unit `u` of an algebra `B` over `R` and every integer `n`, the skein-normalised
Chebyshev polynomial satisfies `T_n (u + u⁻¹) = u ^ n + u ^ (-n)`. -/
theorem aeval_C_unit_add_inv {B : Type*} [Ring B] [Algebra R B] (u : Bˣ) (n : ℤ) :
    aeval ((u : B) + ((u⁻¹ : Bˣ) : B)) (C R n) = ((u ^ n : Bˣ) : B) + ((u ^ (-n) : Bˣ) : B) := by
  have key : ∀ m : ℕ, aeval ((u : B) + ((u⁻¹ : Bˣ) : B)) (C R m) =
      ((u ^ (m : ℤ) : Bˣ) : B) + ((u ^ (-(m : ℤ)) : Bˣ) : B) := by
    intro m
    rw [aeval_C_add_of_mul_eq_one (Units.mul_inv u) (Units.inv_mul u) m]
    simp
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact key m
  · rw [C_neg, key m, neg_neg, add_comm]

/-- In a commutative ring, `T_n (a + b) = a ^ n + b ^ n` whenever `a * b = 1`. -/
theorem eval_C_add_of_mul_eq_one {a b : R} (hab : a * b = 1) (n : ℕ) :
    (C R n).eval (a + b) = a ^ n + b ^ n := by
  have h := aeval_C_add_of_mul_eq_one (R := R) (B := R) hab (by rw [mul_comm]; exact hab) n
  simpa [aeval_def] using h

variable (R)

/-- Over a nontrivial commutative ring the skein-normalised Chebyshev polynomial `S_n`
of the second kind has degree `n`, and it is monic. -/
theorem monic_S_natCast_and_natDegree [Nontrivial R] (n : ℕ) :
    (S R n).Monic ∧ (S R n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    have h := S_add_two R (n : ℤ)
    push_cast at ih1 ih2 ⊢
    have hm : (X * S R (n + 1)).Monic := monic_X.mul ih2.1
    have hd : (X * S R (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul ih2.1, natDegree_X, ih2.2]; ring
    have hlt : (S R n).degree < (X * S R (n + 1)).degree := by
      rw [degree_eq_natDegree ih1.1.ne_zero, degree_eq_natDegree hm.ne_zero, ih1.2, hd]
      exact_mod_cast (by omega : n < n + 2)
    rw [h]
    refine ⟨hm.sub_of_left hlt, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt, hd]
    rw [ih1.2, hd]; omega

/-- `S_n` is monic. -/
theorem monic_S_natCast (n : ℕ) : (S R n).Monic := by
  nontriviality R
  exact (monic_S_natCast_and_natDegree R n).1

/-- Over a nontrivial commutative ring, `S_n` has degree `n`. -/
theorem natDegree_S_natCast [Nontrivial R] (n : ℕ) : (S R n).natDegree = n :=
  (monic_S_natCast_and_natDegree R n).2

/-- Over a nontrivial commutative ring the skein-normalised Chebyshev polynomial `T_{n+1}`
of the first kind has degree `n + 1`, and it is monic. (`T_0 = 2` is not monic.) -/
theorem monic_C_succ_and_natDegree [Nontrivial R] (n : ℕ) :
    (C R (n + 1 : ℕ)).Monic ∧ (C R (n + 1 : ℕ)).natDegree = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h2 : C R ((1 + 1 : ℕ) : ℤ) = X ^ 2 - Polynomial.C 2 := by
      rw [map_ofNat]
      simpa using C_two R
    rw [h2]
    exact ⟨monic_X_pow_sub_C 2 (by norm_num), natDegree_X_pow_sub_C⟩
  | more n ih1 ih2 =>
    have h := C_add_two R ((n + 1 : ℕ) : ℤ)
    have e : ((n + 2 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
    have e' : ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e'] at ih2
    rw [e, h]
    have hm : (X * C R (((n + 1 : ℕ) : ℤ) + 1)).Monic := monic_X.mul ih2.1
    have hd : (X * C R (((n + 1 : ℕ) : ℤ) + 1)).natDegree = n + 3 := by
      rw [monic_X.natDegree_mul ih2.1, natDegree_X, ih2.2]; ring
    have hlt : (C R ((n + 1 : ℕ) : ℤ)).degree < (X * C R (((n + 1 : ℕ) : ℤ) + 1)).degree := by
      rw [degree_eq_natDegree ih1.1.ne_zero, degree_eq_natDegree hm.ne_zero, ih1.2, hd]
      exact_mod_cast (by omega : n + 1 < n + 3)
    refine ⟨hm.sub_of_left hlt, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt, hd]
    rw [ih1.2, hd]; omega

/-- For `n ≠ 0` the polynomial `T_n` is monic. -/
theorem monic_C_natCast {n : ℕ} (hn : n ≠ 0) : (C R n).Monic := by
  nontriviality R
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact (monic_C_succ_and_natDegree R m).1

/-- Over a nontrivial commutative ring, `T_n` has degree `n` (also for `n = 0`, where
`T_0 = 2`). -/
theorem natDegree_C_natCast [Nontrivial R] (n : ℕ) : (C R n).natDegree = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (monic_C_succ_and_natDegree R m).2

end Polynomial.Chebyshev
