/-
Laurent polynomials with integer coefficients are determined by their value at the exponential.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Laurent polynomials at the exponential series

The evaluation of integral Laurent polynomials at the power series `e ^ x` is injective: the
series `e ^ (n x)` for different integers `n` are linearly independent.

## Main results

* `WKnot.coe_isUnit_exp_unit_zpow`: the `n`-th power of `e ^ x`, for an integer `n`, is the
  series `e ^ (n x)`.
* `WKnot.eval₂_exp_injective`: a Laurent polynomial with integer coefficients is determined by
  its value at `e ^ x`.
-/

namespace WKnot

open PowerSeries

/-- The `n`-th power of the series `e ^ x`, for an integer `n`, is the series `e ^ (n x)`. -/
theorem coe_isUnit_exp_unit_zpow (n : ℤ) :
    (((isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      rescale (n : ℚ) (exp ℚ) := by
  have hinv : (((isUnit_exp ℚ).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      rescale (-1 : ℚ) (exp ℚ) := by
    have h := exp_mul_exp_eq_exp_add (1 : ℚ) (-1)
    rw [rescale_one, RingHom.id_apply, add_neg_cancel, rescale_zero_apply, constantCoeff_exp,
      map_one] at h
    exact Units.inv_eq_of_mul_eq_one_right (u := (isUnit_exp ℚ).unit) h
  induction n with
  | zero =>
    rw [zpow_zero, Units.val_one, Int.cast_zero, rescale_zero_apply, constantCoeff_exp, map_one]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, Int.cast_add, Int.cast_one,
      ← exp_mul_exp_eq_exp_add, rescale_one, RingHom.id_apply]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, exp_mul_exp_eq_exp_add, Int.cast_sub,
      Int.cast_one, sub_eq_add_neg]

/-- The coefficient of `x ^ j` in the `n`-th power of `e ^ x` is `n ^ j / j !`. -/
theorem coeff_isUnit_exp_unit_zpow (n : ℤ) (j : ℕ) :
    coeff j (((isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (n : ℚ) ^ j * (1 / (j.factorial : ℚ)) := by
  rw [coe_isUnit_exp_unit_zpow, coeff_rescale, coeff_exp]
  simp

/-- A Laurent polynomial with integer coefficients is determined by its value at `e ^ x`. -/
theorem eval₂_exp_injective :
    Function.Injective
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ))
        (PowerSeries.isUnit_exp ℚ).unit) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  -- the value of `p` as a sum over its support
  have hsum : LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) (isUnit_exp ℚ).unit p =
      ∑ n ∈ p.coeff.support, ((p.coeff n : ℤ) : PowerSeries ℚ) *
        (((isUnit_exp ℚ).unit ^ n : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
    rfl
  -- all the power sums of the coefficients vanish
  have hpow : ∀ j : ℕ, ∑ n ∈ p.coeff.support, ((p.coeff n : ℤ) : ℚ) * (n : ℚ) ^ j = 0 := by
    intro j
    have h := congrArg (coeff j) hp
    rw [hsum, map_sum, map_zero] at h
    have hj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have h' : ∑ n ∈ p.coeff.support,
        ((p.coeff n : ℤ) : ℚ) * (n : ℚ) ^ j * (1 / (j.factorial : ℚ)) = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← map_intCast (C (R := ℚ)), coeff_C_mul, coeff_isUnit_exp_unit_zpow, mul_assoc]
    rw [← Finset.sum_mul] at h'
    exact (mul_eq_zero.1 h').resolve_right (one_div_ne_zero hj)
  -- hence every polynomial function sums to zero against the coefficients
  have hpoly : ∀ q : Polynomial ℚ,
      ∑ n ∈ p.coeff.support, ((p.coeff n : ℤ) : ℚ) * q.eval (n : ℚ) = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hq, hr, add_zero]
    | monomial j a =>
      simp only [Polynomial.eval_monomial]
      have h := congrArg (fun z => a * z) (hpow j)
      simp only [mul_zero, Finset.mul_sum] at h
      rw [← h]
      exact Finset.sum_congr rfl fun n _ => by ring
  -- separate the points of the support by polynomials
  by_contra hne
  obtain ⟨n₀, hn₀⟩ := Finsupp.support_nonempty_iff.2
    (fun h => hne (AddMonoidAlgebra.coeff_eq_zero.1 h))
  have h := hpoly (∏ n ∈ p.coeff.support.erase n₀, (Polynomial.X - Polynomial.C (n : ℚ)))
  rw [Finset.sum_eq_single_of_mem n₀ hn₀] at h
  · rw [Polynomial.eval_prod] at h
    rcases mul_eq_zero.1 h with h0 | h0
    · exact (Finsupp.mem_support_iff.1 hn₀) (by exact_mod_cast h0)
    · obtain ⟨n, hn, hn'⟩ := Finset.prod_eq_zero_iff.1 h0
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hn'
      exact (Finset.mem_erase.1 hn).1 (by exact_mod_cast hn'.symm)
  · intro n hn hne'
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne', hn⟩), mul_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

end WKnot
