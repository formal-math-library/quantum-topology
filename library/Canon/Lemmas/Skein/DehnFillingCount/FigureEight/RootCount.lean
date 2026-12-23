/-
The number of parameters of irreducible representations of the Dehn fillings of the figure-eight
knot, as a count of roots of a palindromic polynomial.
-/
import Canon.Lemmas.Skein.DehnFillingCount.FigureEight.Arithmetic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Set.Card

/-!
# Counting the parameters of the fillings of the figure-eight knot

For coprime integers `p` and `q` a pair `(m, t)` with `m ^ p * l ^ q = 1`, `l` the eigenvalue of the
longitude, is determined by the number `z` with `m = z ^ (-q)` and `l = z ^ p` together with `t`.
The number `z` is a root of the polynomial `z ^ D * (z ^ p + z ^ (-p) - f (z ^ (-q)))`, where
`D = max |p| (4 |q|)` and `f = u ^ 2 - u - 4`, of degree `2 D`.

The main results are `Skein.FigureEightFilling.tangent_ne_zero`, the non-degeneracy of the
equations of the parameters, and `Skein.FigureEightFilling.ncard_parameters_add`, their number.
-/

open Polynomial

namespace Skein

namespace FigureEightFilling

/-- The number `max |p| (4 |q|)`, half of the degree of `fillingPoly R p q`. -/
def halfDegree (p q : ℤ) : ℕ :=
  max p.natAbs (4 * q.natAbs)

/-- The palindromic polynomial whose roots parametrise the irreducible characters of the `p / q`
filling of the figure-eight knot. -/
noncomputable def fillingPoly (R : Type*) [CommRing R] (p q : ℤ) : R[X] :=
  X ^ (halfDegree p q + p.natAbs) + X ^ (halfDegree p q - p.natAbs) -
    X ^ (halfDegree p q + 4 * q.natAbs) - X ^ (halfDegree p q - 4 * q.natAbs) +
    X ^ (halfDegree p q + 2 * q.natAbs) + X ^ (halfDegree p q - 2 * q.natAbs) +
    X ^ halfDegree p q + X ^ halfDegree p q

/-- The operator `X * d/dX` multiplies a monomial by its degree. -/
theorem X_mul_derivative_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    X * derivative (C c * X ^ k) = C (c * k) * X ^ k := by
  rw [derivative_C_mul_X_pow]
  cases k with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, mul_left_comm, ← pow_succ']

/-- The operator `X * d/dX` multiplies a power of `X` by its exponent. -/
theorem X_mul_derivative_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    X * derivative (X ^ k : R[X]) = C (k : R) * X ^ k := by
  simpa using X_mul_derivative_C_mul_X_pow (1 : R) k

section Coefficients

variable {p q : ℤ}

/-- The polynomial `fillingPoly R p q` commutes with a change of rings. -/
theorem map_fillingPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : ℤ) :
    (fillingPoly R p q).map f = fillingPoly S p q := by
  simp [fillingPoly]

/-- The degree of `fillingPoly R p q` is at most twice `halfDegree p q`. -/
theorem natDegree_fillingPoly_le (R : Type*) [CommRing R] (p q : ℤ) :
    (fillingPoly R p q).natDegree ≤ 2 * halfDegree p q := by
  have h : ∀ k, k ≤ 2 * halfDegree p q → (X ^ k : R[X]).natDegree ≤ 2 * halfDegree p q :=
    fun k hk => (natDegree_X_pow_le k).trans hk
  have hP : p.natAbs ≤ halfDegree p q := le_max_left _ _
  have hQ : 4 * q.natAbs ≤ halfDegree p q := le_max_right _ _
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le
        (natDegree_add_le_of_degree_le (h _ ?_) (h _ ?_)) (h _ ?_))) (h _ ?_)))
      (h _ ?_)) (h _ ?_)) (h _ ?_)) (h _ ?_) <;> omega

/-- The leading coefficient of `fillingPoly R p q` is `1` or `-1`. -/
theorem coeff_fillingPoly (R : Type*) [CommRing R] (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) :
    (fillingPoly R p q).coeff (2 * halfDegree p q) =
      if 4 * q.natAbs < p.natAbs then 1 else -1 := by
  have hp' : p.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hp
  have h4' : p.natAbs ≠ 4 * q.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h4
    omega
  simp only [fillingPoly, halfDegree, coeff_add, coeff_sub, coeff_X_pow]
  split_ifs <;> first | omega | ring

/-- The constant coefficient of `fillingPoly R p q` is `1` or `-1`. -/
theorem coeff_zero_fillingPoly (R : Type*) [CommRing R] (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) :
    (fillingPoly R p q).coeff 0 = if 4 * q.natAbs < p.natAbs then 1 else -1 := by
  have hp' : p.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hp
  have h4' : p.natAbs ≠ 4 * q.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h4
    omega
  simp only [fillingPoly, halfDegree, coeff_add, coeff_sub, coeff_X_pow]
  split_ifs <;> first | omega | ring

/-- For `|p| ≠ 4 |q|` the degree of `fillingPoly ℂ p q` is twice `halfDegree p q`. -/
theorem natDegree_fillingPoly (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) :
    (fillingPoly ℂ p q).natDegree = 2 * halfDegree p q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_fillingPoly_le ℂ p q) ?_
  rw [coeff_fillingPoly ℂ hp h4]
  split_ifs <;> simp

/-- For `|p| ≠ 4 |q|` the polynomial `fillingPoly ℂ p q` is not zero. -/
theorem fillingPoly_ne_zero (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) : fillingPoly ℂ p q ≠ 0 := by
  intro h
  have := coeff_zero_fillingPoly ℂ hp h4
  rw [h, coeff_zero] at this
  split_ifs at this <;> simp at this

/-- For `|p| ≠ 4 |q|` zero is no root of `fillingPoly ℂ p q`. -/
theorem ne_zero_of_isRoot (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) {z : ℂ}
    (hz : (fillingPoly ℂ p q).IsRoot z) : z ≠ 0 := by
  rintro rfl
  have := coeff_zero_fillingPoly ℂ hp h4
  rw [coeff_zero_eq_eval_zero, hz.eq_zero] at this
  split_ifs at this <;> simp at this

/-- The roots of `fillingPoly ℂ p q` are algebraic integers. -/
theorem isIntegral_of_isRoot (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|) {z : ℂ}
    (hz : (fillingPoly ℂ p q).IsRoot z) : IsIntegral ℤ z := by
  have hu : IsUnit ((fillingPoly ℤ p q).leadingCoeff) := by
    have hc := coeff_fillingPoly ℤ hp h4
    have hd : (fillingPoly ℤ p q).natDegree = 2 * halfDegree p q := by
      refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_fillingPoly_le ℤ p q) ?_
      rw [hc]
      split_ifs <;> decide
    rw [leadingCoeff, hd, hc]
    split_ifs <;> simp
  refine ⟨C (hu.unit⁻¹ : ℤˣ).val * fillingPoly ℤ p q,
    monic_C_mul_of_mul_leadingCoeff_eq_one (IsUnit.val_inv_mul hu), ?_⟩
  rw [eval₂_mul, ← eval_map (algebraMap ℤ ℂ) (p := fillingPoly ℤ p q), map_fillingPoly,
    hz.eq_zero, mul_zero]

end Coefficients

section Evaluation

variable {z : ℂ}

/-- A power of `z` and its inverse, written with the exponents `k` and `|k|`. -/
theorem zpow_add_zpow_neg (k : ℤ) :
    z ^ k.natAbs + (z ^ k.natAbs)⁻¹ = z ^ k + z ^ (-k) := by
  rcases Int.natAbs_eq k with h | h <;> generalize k.natAbs = n at h ⊢ <;> subst h
  · simp
  · simp [add_comm]

/-- The difference of a power of `z` and its inverse, weighted by the exponent. -/
theorem natAbs_mul_zpow_sub_zpow_neg (k : ℤ) :
    (k.natAbs : ℂ) * (z ^ k.natAbs - (z ^ k.natAbs)⁻¹) = k * (z ^ k - z ^ (-k)) := by
  rcases Int.natAbs_eq k with h | h <;> generalize k.natAbs = n at h ⊢ <;> subst h
  · simp
  · simp
    ring

/-- The square of an integer in `ℂ` is the square of its absolute value. -/
theorem cast_sq_eq_natAbs_sq (k : ℤ) : (k : ℂ) ^ 2 = (k.natAbs : ℂ) ^ 2 := by
  rcases Int.natAbs_eq k with h | h <;> generalize k.natAbs = n at h ⊢ <;> subst h <;> simp

/-- A natural power of an integer power. -/
theorem zpow_pow (k : ℤ) (n : ℕ) : (z ^ k) ^ n = z ^ (k * n) := by
  rw [zpow_mul, zpow_natCast]

/-- The value of `fillingPoly ℂ p q` at `z ≠ 0`. -/
theorem eval_fillingPoly (hz : z ≠ 0) (p q : ℤ) :
    (fillingPoly ℂ p q).eval z = z ^ halfDegree p q *
      (z ^ p + z ^ (-p) - ((z ^ q) ^ 4 + (z ^ (-q)) ^ 4) + ((z ^ q) ^ 2 + (z ^ (-q)) ^ 2) + 2) := by
  have hP : p.natAbs ≤ halfDegree p q := le_max_left _ _
  have hQ : 4 * q.natAbs ≤ halfDegree p q := le_max_right _ _
  have e4 := zpow_add_zpow_neg (z := z) (4 * q)
  have e2 := zpow_add_zpow_neg (z := z) (2 * q)
  have e1 := zpow_add_zpow_neg (z := z) p
  simp only [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl,
    show (2 : ℤ).natAbs = 2 from rfl] at e4 e2
  simp only [zpow_pow]
  simp only [fillingPoly, eval_add, eval_sub, eval_pow, eval_X]
  simp only [pow_sub₀ z hz hP,
    pow_sub₀ z hz hQ, pow_sub₀ z hz (show 2 * q.natAbs ≤ halfDegree p q by omega), pow_add]
  rw [← e1, show q * ((4 : ℕ) : ℤ) = 4 * q by ring, show q * ((2 : ℕ) : ℤ) = 2 * q by ring,
    show -q * ((4 : ℕ) : ℤ) = -(4 * q) by ring, show -q * ((2 : ℕ) : ℤ) = -(2 * q) by ring,
    ← e4, ← e2]
  ring

/-- The value at `z ≠ 0` of `X * d/dX` applied to `fillingPoly ℂ p q`. -/
theorem eval_X_mul_derivative_fillingPoly (hz : z ≠ 0) (p q : ℤ) :
    (X * derivative (fillingPoly ℂ p q)).eval z =
      halfDegree p q * (fillingPoly ℂ p q).eval z + z ^ halfDegree p q *
        (p * (z ^ p - z ^ (-p)) - 4 * q * ((z ^ q) ^ 4 - (z ^ (-q)) ^ 4) +
          2 * q * ((z ^ q) ^ 2 - (z ^ (-q)) ^ 2)) := by
  have hP : p.natAbs ≤ halfDegree p q := le_max_left _ _
  have hQ : 4 * q.natAbs ≤ halfDegree p q := le_max_right _ _
  have hR : 2 * q.natAbs ≤ halfDegree p q := by omega
  have e4 := natAbs_mul_zpow_sub_zpow_neg (z := z) (4 * q)
  have e2 := natAbs_mul_zpow_sub_zpow_neg (z := z) (2 * q)
  have e1 := natAbs_mul_zpow_sub_zpow_neg (z := z) p
  simp only [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl,
    show (2 : ℤ).natAbs = 2 from rfl] at e4 e2
  push_cast at e4 e2
  simp only [zpow_pow]
  rw [show q * ((4 : ℕ) : ℤ) = 4 * q by ring, show q * ((2 : ℕ) : ℤ) = 2 * q by ring,
    show -q * ((4 : ℕ) : ℤ) = -(4 * q) by ring, show -q * ((2 : ℕ) : ℤ) = -(2 * q) by ring,
    ← e1, ← e4, ← e2]
  simp only [fillingPoly, mul_add, mul_sub, derivative_add, derivative_sub,
    X_mul_derivative_X_pow]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_add,
    Nat.cast_sub hP, Nat.cast_sub hQ, Nat.cast_sub hR, Nat.cast_mul,
    Nat.cast_ofNat, pow_sub₀ z hz hP, pow_sub₀ z hz hQ, pow_sub₀ z hz hR, pow_add]
  ring

/-- The value at `z ≠ 0` of `(X * d/dX) ^ 2` applied to `fillingPoly ℂ p q`. -/
theorem eval_X_mul_derivative_X_mul_derivative_fillingPoly (hz : z ≠ 0) (p q : ℤ) :
    (X * derivative (X * derivative (fillingPoly ℂ p q))).eval z =
      2 * halfDegree p q * (X * derivative (fillingPoly ℂ p q)).eval z -
        (halfDegree p q : ℂ) ^ 2 * (fillingPoly ℂ p q).eval z + z ^ halfDegree p q *
        ((p : ℂ) ^ 2 * (z ^ p + z ^ (-p)) - 16 * (q : ℂ) ^ 2 * ((z ^ q) ^ 4 + (z ^ (-q)) ^ 4) +
          4 * (q : ℂ) ^ 2 * ((z ^ q) ^ 2 + (z ^ (-q)) ^ 2)) := by
  have hP : p.natAbs ≤ halfDegree p q := le_max_left _ _
  have hQ : 4 * q.natAbs ≤ halfDegree p q := le_max_right _ _
  have hR : 2 * q.natAbs ≤ halfDegree p q := by omega
  have e4 := zpow_add_zpow_neg (z := z) (4 * q)
  have e2 := zpow_add_zpow_neg (z := z) (2 * q)
  have e1 := zpow_add_zpow_neg (z := z) p
  simp only [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl,
    show (2 : ℤ).natAbs = 2 from rfl] at e4 e2
  have hp2 := cast_sq_eq_natAbs_sq p
  have hq2 := cast_sq_eq_natAbs_sq q
  simp only [zpow_pow]
  rw [show q * ((4 : ℕ) : ℤ) = 4 * q by ring, show q * ((2 : ℕ) : ℤ) = 2 * q by ring,
    show -q * ((4 : ℕ) : ℤ) = -(4 * q) by ring, show -q * ((2 : ℕ) : ℤ) = -(2 * q) by ring,
    ← e1, ← e4, ← e2, hp2, hq2]
  simp only [fillingPoly, mul_add, mul_sub, derivative_add, derivative_sub,
    X_mul_derivative_X_pow, X_mul_derivative_C_mul_X_pow]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, Nat.cast_add, Nat.cast_sub hP,
    Nat.cast_sub hQ, Nat.cast_sub hR, Nat.cast_mul, Nat.cast_ofNat, pow_sub₀ z hz hP,
    pow_sub₀ z hz hQ, pow_sub₀ z hz hR, pow_add]
  ring

end Evaluation

section Parameters

/-- Two numbers satisfying `x ^ p * y ^ q = 1` for coprime `p`, `q` are powers of one number. -/
theorem exists_zpow_eq {p q : ℤ} (hpq : IsCoprime p q) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p * y ^ q = 1) : ∃ z : ℂ, z ≠ 0 ∧ z ^ (-q) = x ∧ z ^ p = y := by
  obtain ⟨a, b, hab⟩ := hpq
  have hxp : x ^ p = y ^ (-q) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left h
  refine ⟨x ^ (-b) * y ^ a, mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy), ?_, ?_⟩
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, show a * -q = -q * a by ring, zpow_mul y (-q), ← hxp,
      ← zpow_mul, ← zpow_add₀ hx, show -b * -q + p * a = 1 by linear_combination hab, zpow_one]
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, show -b * p = p * -b by ring, zpow_mul x p, hxp,
      ← zpow_mul, ← zpow_add₀ hy, show -q * -b + a * p = 1 by linear_combination hab, zpow_one]

/-- A number is determined by its powers with coprime exponents. -/
theorem eq_of_zpow_eq {p q : ℤ} (hpq : IsCoprime p q) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hq : z ^ (-q) = w ^ (-q)) (hp : z ^ p = w ^ p) : z = w := by
  obtain ⟨a, b, hab⟩ := hpq
  have h : ∀ u : ℂ, u ≠ 0 → u = (u ^ p) ^ a * (u ^ (-q)) ^ (-b) := fun u hu => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hu,
      show p * a + -q * -b = 1 by linear_combination hab, zpow_one]
  rw [h z hz, h w hw, hp, hq]

variable {p q : ℤ} {z : ℂ}

/-- The inverse pair of powers of a root of `fillingPoly ℂ p q`. -/
theorem add_inv_eq_of_isRoot (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    (hz : (fillingPoly ℂ p q).IsRoot z) :
    z ^ p + z ^ (-p) =
      ((z ^ (-q)) ^ 2 + (z ^ q) ^ 2) ^ 2 - ((z ^ (-q)) ^ 2 + (z ^ q) ^ 2) - 4 := by
  have hz0 := ne_zero_of_isRoot hp h4 hz
  have h := hz.eq_zero
  rw [eval_fillingPoly hz0] at h
  have h' := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hz0)
  have hmn : z ^ q * z ^ (-q) = 1 := by rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
  linear_combination h' - (2 * (z ^ q * z ^ (-q)) + 2) * hmn

/-- At a root `z` of `fillingPoly ℂ p q` with `(z ^ q) ^ 4 = 1` the power `z ^ p` and its inverse
are equal to `- (z ^ q) ^ 2`. -/
theorem zpow_eq_of_pow_four_eq_one (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    (hz : (fillingPoly ℂ p q).IsRoot z) (hn : (z ^ q) ^ 4 = 1) :
    (z ^ (-q)) ^ 2 = (z ^ q) ^ 2 ∧ z ^ p = -(z ^ q) ^ 2 ∧ z ^ (-p) = -(z ^ q) ^ 2 := by
  have hz0 := ne_zero_of_isRoot hp h4 hz
  have hmn : z ^ (-q) * z ^ q = 1 := by rw [← zpow_add₀ hz0, neg_add_cancel, zpow_zero]
  have hpp : z ^ (-p) * z ^ p = 1 := by rw [← zpow_add₀ hz0, neg_add_cancel, zpow_zero]
  have hm : (z ^ (-q)) ^ 2 = (z ^ q) ^ 2 := by
    linear_combination (z ^ q) ^ 2 * (z ^ (-q) * z ^ q + 1) * hmn - (z ^ (-q)) ^ 2 * hn
  have hsum := add_inv_eq_of_isRoot hp h4 hz
  rw [hm] at hsum
  have hsum' : z ^ p + z ^ (-p) = -2 * (z ^ q) ^ 2 := by
    linear_combination hsum + 4 * hn
  have h0 : (z ^ p + (z ^ q) ^ 2) ^ 2 = 0 := by
    linear_combination z ^ p * hsum' + hn - hpp
  have h1 : z ^ p = -(z ^ q) ^ 2 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h0)
  exact ⟨hm, h1, by linear_combination hsum' - h1⟩

/-- A root `z` of `fillingPoly ℂ p q` with `(z ^ q) ^ 2 = 1` is `-1`, and then `p` is odd. -/
theorem eq_neg_one_of_sq_eq_one (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    (hz : (fillingPoly ℂ p q).IsRoot z) (hn : (z ^ q) ^ 2 = 1) : z = -1 ∧ Odd p := by
  have hz0 := ne_zero_of_isRoot hp h4 hz
  obtain ⟨-, hl, -⟩ :=
    zpow_eq_of_pow_four_eq_one hp h4 hz (by linear_combination ((z ^ q) ^ 2 + 1) * hn)
  rw [hn] at hl
  obtain ⟨a, b, hab⟩ := hpq
  have hz2 : z ^ 2 = 1 := by
    have hz1 : z = (z ^ p) ^ a * (z ^ q) ^ b := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hz0,
        show p * a + q * b = 1 by linear_combination hab, zpow_one]
    rw [hz1, mul_pow, ← zpow_natCast ((z ^ p) ^ a), ← zpow_natCast ((z ^ q) ^ b), zpow_comm,
      zpow_comm (z ^ q), hl, zpow_natCast, zpow_natCast, hn, neg_one_sq, one_zpow, one_zpow,
      one_mul]
  rcases sq_eq_one_iff.1 hz2 with rfl | rfl
  · rw [one_zpow] at hl
    norm_num at hl
  · refine ⟨rfl, ?_⟩
    by_contra hodd
    rw [(Int.not_odd_iff_even.1 hodd).neg_one_zpow] at hl
    norm_num at hl

/-- For odd `p` the number `-1` is a root of `fillingPoly ℂ p q`. -/
theorem isRoot_neg_one (hodd : Odd p) (q : ℤ) : (fillingPoly ℂ p q).IsRoot (-1) := by
  have h1 : ∀ k : ℤ, ((-1 : ℂ) ^ k) ^ 2 = 1 := fun k => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [IsRoot, eval_fillingPoly (neg_ne_zero.2 one_ne_zero), hodd.neg_one_zpow,
    hodd.neg.neg_one_zpow,
    show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring,
    show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, h1, h1]
  norm_num

/-- The roots `z` of `fillingPoly ℂ p q` with `(z ^ q) ^ 4 = 1` are double, all others simple. -/
theorem rootMultiplicity_fillingPoly (hpq : IsCoprime p q) (hp : p ≠ 0) (h4 : |p| ≠ 4 * |q|)
    (hz : (fillingPoly ℂ p q).IsRoot z) :
    (fillingPoly ℂ p q).rootMultiplicity z = if (z ^ q) ^ 4 = 1 then 2 else 1 := by
  have hz0 := ne_zero_of_isRoot hp h4 hz
  have hF := fillingPoly_ne_zero hp h4
  have hpos : 0 < (fillingPoly ℂ p q).rootMultiplicity z := (rootMultiplicity_pos hF).2 hz
  have hd := eval_X_mul_derivative_fillingPoly hz0 p q
  rw [hz.eq_zero, mul_zero, zero_add, eval_mul, eval_X] at hd
  split_ifs with hn
  · obtain ⟨hm, hl, hl'⟩ := zpow_eq_of_pow_four_eq_one hp h4 hz hn
    have h1 : (derivative (fillingPoly ℂ p q)).eval z = 0 := by
      rw [show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring,
        show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, hm, hl, hl', sub_self, sub_self,
        sub_self, mul_zero, mul_zero, mul_zero, sub_zero, add_zero, mul_zero] at hd
      exact (mul_eq_zero.1 hd).resolve_left hz0
    have hlow := (one_lt_rootMultiplicity_iff_isRoot hF).2 ⟨hz, h1⟩
    refine le_antisymm (Nat.le_of_not_lt fun hgt => ?_) hlow
    have h2 := (lt_rootMultiplicity_iff_isRoot_iterate_derivative hF).1 hgt 2 le_rfl
    simp only [IsRoot, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h2
    have hdd := eval_X_mul_derivative_X_mul_derivative_fillingPoly hz0 p q
    rw [derivative_mul, derivative_X, one_mul, eval_mul, eval_add, eval_mul, eval_mul, eval_X, h1,
      h2, hz.eq_zero, show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring,
      show ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, hm, hl, hl'] at hdd
    simp only [mul_zero, add_zero, sub_zero, zero_add] at hdd
    have hdd' := (mul_eq_zero.1 hdd.symm).resolve_left (pow_ne_zero _ hz0)
    rcases sq_eq_one_iff.1 (show ((z ^ q) ^ 2) ^ 2 = 1 by linear_combination hn) with h | h <;>
      rw [h] at hdd'
    · have hint : 2 * p ^ 2 + 24 * q ^ 2 = 0 := by
        have : (2 : ℂ) * (p : ℂ) ^ 2 + 24 * (q : ℂ) ^ 2 = 0 := by linear_combination -hdd'
        exact_mod_cast this
      have := pow_pos (abs_pos.2 hp) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg q]
    · have hint : p ^ 2 = 20 * q ^ 2 := by
        have : (p : ℂ) ^ 2 = 20 * (q : ℂ) ^ 2 := by linear_combination hdd' / 2
        exact_mod_cast this
      have hu : IsUnit (q ^ 2) :=
        (hpq.pow (m := 2) (n := 2)).isUnit_of_dvd' ⟨20, by rw [hint, mul_comm]⟩ dvd_rfl
      rcases Int.isUnit_iff.1 hu with h' | h'
      · rw [h'] at hint
        have h1 : p ≤ 4 := by nlinarith
        have h2 : -4 ≤ p := by nlinarith
        interval_cases p <;> omega
      · nlinarith [sq_nonneg q]
  · refine le_antisymm (Nat.le_of_not_lt fun hgt => hn ?_) hpos
    have h1 := ((one_lt_rootMultiplicity_iff_isRoot hF).1 hgt).2
    rw [h1.eq_zero, mul_zero] at hd
    have hd' := (mul_eq_zero.1 hd.symm).resolve_left (pow_ne_zero _ hz0)
    have hsum := add_inv_eq_of_isRoot hp h4 hz
    have hmn : z ^ (-q) * z ^ q = 1 := by rw [← zpow_add₀ hz0, neg_add_cancel, zpow_zero]
    have hpp : z ^ (-p) * z ^ p = 1 := by rw [← zpow_add₀ hz0, neg_add_cancel, zpow_zero]
    by_cases hq : q = 0
    · simp [hq]
    have hint : IsIntegral ℤ ((z ^ (-q)) ^ 2 + (z ^ q) ^ 2) := by
      have hi : IsIntegral ℤ z := isIntegral_of_isRoot hp h4 hz
      have hi' : IsIntegral ℤ z⁻¹ := isIntegral_of_isRoot hp h4 <| by
        rw [IsRoot, eval_fillingPoly (inv_ne_zero hz0)]
        have h := hz.eq_zero
        rw [eval_fillingPoly hz0] at h
        have h' := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hz0)
        simp only [inv_zpow', neg_neg]
        linear_combination (z⁻¹ ^ halfDegree p q) * h'
      have hk : ∀ k : ℤ, IsIntegral ℤ (z ^ k) := fun k => by
        rcases Int.natAbs_eq k with h | h <;> generalize k.natAbs = n at h ⊢ <;> subst h
        · simpa using hi.pow n
        · simpa using hi'.pow n
      exact ((hk _).pow 2).add ((hk _).pow 2)
    generalize z ^ (-q) = m at *
    generalize z ^ q = n at *
    generalize z ^ (-p) = L at *
    generalize z ^ p = l at *
    by_contra hne
    have hsq : (m ^ 2 - n ^ 2) ^ 2 *
        ((p : ℂ) ^ 2 * (m ^ 2 + n ^ 2 - 3) * (m ^ 2 + n ^ 2 + 1) -
          4 * (q : ℂ) ^ 2 * (2 * (m ^ 2 + n ^ 2) - 1) ^ 2) = 0 := by
      have hlin : (p : ℂ) * (l - L) +
          (q : ℂ) * (m ^ 2 - n ^ 2) * (4 * (m ^ 2 + n ^ 2) - 2) = 0 := by
        linear_combination hd'
      linear_combination ((p : ℂ) * (l - L) -
          (q : ℂ) * (m ^ 2 - n ^ 2) * (4 * (m ^ 2 + n ^ 2) - 2)) * hlin -
        4 * (p : ℂ) ^ 2 * (m * n + 1) * (m ^ 2 + n ^ 2 - 3) * (m ^ 2 + n ^ 2 + 1) * hmn +
        4 * (p : ℂ) ^ 2 * hpp -
        (p : ℂ) ^ 2 * (l + L + ((m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 + n ^ 2) - 4)) * hsum
    rcases mul_eq_zero.1 hsq with h | h
    · refine hne ?_
      have h' := eq_zero_of_pow_eq_zero h
      linear_combination -(n ^ 2) * h' + (m * n + 1) * hmn
    · exact sq_mul_ne_of_isIntegral hpq hp hq h4 hint (sub_eq_zero.1 h)

end Parameters

end FigureEightFilling

end Skein
