import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic.LinearCombination

/-!
# The coefficients of the inverse of a power series with constant coefficient one

If `m * a = 1` and the constant coefficient of `a` is `1`, then `m` is the geometric series
`∑ (1 - a) ^ j`, whose terms of index `j > n` do not contribute to the coefficient of `X ^ n`.
Expanding the powers gives the coefficient of `X ^ n` in `m` as a sum over `j ≤ n` and over the
sequences `d` of `j` natural numbers with sum `n` of the products of the coefficients of
`X ^ (d i)` in `1 - a`.
-/

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The coefficient of `X ^ n` in the power `b ^ j` is the sum, over the sequences `d` of `j`
natural numbers with sum `n`, of the products of the coefficients of `X ^ (d i)` in `b`. -/
theorem coeff_pow_eq_sum_antidiagonalTuple (b : PowerSeries R) (j n : ℕ) :
    coeff n (b ^ j) = ∑ d ∈ Finset.Nat.antidiagonalTuple j n, ∏ i : Fin j, coeff (d i) b := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp [Finset.Nat.antidiagonalTuple_zero_succ, coeff_one]
  | succ j ih =>
    rw [pow_succ', coeff_mul]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => Fin.cons x.1.1 x.2)
      (fun e => ⟨(e 0, ∑ i : Fin j, e i.succ), Fin.tail e⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p, d⟩ hx
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hx.2]
      exact hx.1
    · intro e he
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at he
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
      exact ⟨he, rfl⟩
    · rintro ⟨p, d⟩ hx
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx
      have h2 : ∑ i : Fin j, (Fin.cons p.1 d : Fin (j + 1) → ℕ) i.succ = p.2 := by
        simp only [Fin.cons_succ]
        exact hx.2
      simp only [Fin.cons_zero, Fin.tail_cons, h2]
    · intro e _
      exact Fin.cons_self_tail e
    · rintro ⟨p, d⟩ _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

/-- A power series `m` with `m * a = 1` is, up to a multiple of any power of `1 - a`, a partial
sum of the geometric series of `1 - a`. -/
theorem eq_mul_pow_add_geom_sum_of_mul_eq_one {a m : PowerSeries R} (h : m * a = 1) (N : ℕ) :
    m = m * (1 - a) ^ N + ∑ j ∈ Finset.range N, (1 - a) ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih + (1 - a) ^ N * h

/-- **The coefficients of an inverse.** If `m * a = 1` and `a` has constant coefficient `1`, the
coefficient of `X ^ n` in `m` is the sum, over `j ≤ n` and over the sequences `d` of `j` natural
numbers with sum `n`, of the products of the coefficients of `X ^ (d i)` in `1 - a`. -/
theorem coeff_eq_sum_prod_coeff_one_sub {a m : PowerSeries R} (h : m * a = 1)
    (h0 : constantCoeff a = 1) (n : ℕ) :
    coeff n m =
      ∑ j ∈ Finset.range (n + 1), ∑ d ∈ Finset.Nat.antidiagonalTuple j n,
        ∏ i : Fin j, coeff (d i) (1 - a) := by
  have hX : (X : PowerSeries R) ∣ 1 - a := by
    rw [X_dvd_iff, map_sub, map_one, h0, sub_self]
  have hdvd : (X : PowerSeries R) ^ (n + 1) ∣ m * (1 - a) ^ (n + 1) :=
    (pow_dvd_pow_of_dvd hX (n + 1)).mul_left m
  have hzero : coeff n (m * (1 - a) ^ (n + 1)) = 0 :=
    X_pow_dvd_iff.1 hdvd n (Nat.lt_succ_self n)
  conv_lhs => rw [eq_mul_pow_add_geom_sum_of_mul_eq_one h (n + 1)]
  rw [map_add, hzero, zero_add, map_sum]
  exact Finset.sum_congr rfl fun j _ => coeff_pow_eq_sum_antidiagonalTuple _ j n

end PowerSeries
