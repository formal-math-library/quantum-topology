import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.ChainParameter
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.TranslateBound

/-!
# The moduli of the spoke graphs with two univalent arms

If both principal graphs are the spoke with arms of `n`, `n - 1`, `1` and `1` edges at a
quadruple point at depth `n - 1`, the modulus `d` satisfies
`(d ^ 2 - 2) * cheb d (n - 1) = 2 * d * cheb d (n - 2)`, that is `x ^ n * g x = g' x` for
`g = x ^ 2 - 2 x - 1`, `x = q ^ 2`, `d = q + q⁻¹`. These form two families of translates, by the
parity of `n`. The square of the modulus is cyclotomic only for `n = 3`, `4`, `5`, where it is
`(5 + √17) / 2`, `3 + √3` and `(5 + √21) / 2`.

## Main results

* `SmallIndexSubfactors.mem_of_spoke_modulus`: only these three `n` give a cyclotomic square.
* `SmallIndexSubfactors.sq_eq_of_spoke_modulus_four`: for `n = 4` the square is `3 + √3`.
-/

open Polynomial GapArithmetic

namespace SmallIndexSubfactors

namespace Translates

/-- The spokes with `n` even. -/
def spokeEven : Family where
  g := [-1, -2, 1]
  m₀ := 2
  s := 2
  a := [-2, 1]
  b := [-2, -2, 1]
  den := 4
  pts := [(-4, -2), (10, 12)]
  S := []
  C := [(3, 7, 2), (4, 5, 2), (5, 11, 3), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4),
    (10, 11, 2), (12, 13, 2), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2),
    (24, 73, 7), (30, 31, 3)]
  ps := [2, 11, 3, 2, 5, 2, 3, 5, 3, 2, 13, 2, 3, 7, 5, 2, 11, 2, 7, 5, 3, 2, 5, 2, 3, 7, 3, 2,
    17, 2, 3, 11, 5, 2, 5, 2, 11, 5, 3, 2, 11, 2, 3, 11, 3, 2, 7]
  exc := [0]

/-- The spokes with `n` odd. -/
def spokeOdd : Family where
  g := [-1, -2, 1]
  m₀ := 1
  s := 1
  a := [0, 1]
  b := [-4, -1, 1]
  den := 4
  pts := [(-7, -6), (10, 12)]
  S := [(4, 5, 2)]
  C := [(3, 7, 2), (5, 11, 3), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2),
    (12, 13, 2), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2), (24, 73, 7),
    (30, 31, 3)]
  ps := [2, 2, 2, 2, 2, 7, 2, 11, 2, 2, 2, 29, 2, 5, 2, 2, 2, 7, 2, 5, 2, 2, 2, 11, 2, 5, 2, 2,
    2, 23, 2, 19, 2, 2, 2, 13, 2, 17, 2, 2, 2, 7, 2, 5, 2, 2, 2, 11]
  exc := [0, 1]

/-- The check of the even spokes. -/
theorem spokeEven_check : spokeEven.check = true := by decide +kernel

/-- The check of the odd spokes. -/
theorem spokeOdd_check : spokeOdd.check = true := by decide +kernel

end Translates

/-- The equation of the spoke in `x = q ^ 2` for `d = q + q⁻¹`. -/
theorem spoke_equation {q : ℝ} (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (h : ((q + q⁻¹) ^ 2 - 2) * cheb (q + q⁻¹) (n - 1) =
      2 * (q + q⁻¹) * cheb (q + q⁻¹) (n - 2)) :
    (q ^ 2) ^ n * ((q ^ 2) ^ 2 - 2 * q ^ 2 - 1) = 1 - 2 * q ^ 2 - (q ^ 2) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel] at h
  have h1 := pow_mul_cheb hq (m + 1)
  have h2 := pow_mul_cheb hq m
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  simp only [pow_succ] at h1 h2 ⊢
  linear_combination (-(q * q * (q * q)) - 1) * h1 + (2 * (q * q) * (q * q + 1)) * h2 +
    (q ^ m * q * q * (q - q⁻¹) * q * q) * h -
    ((q - q⁻¹) * q ^ m * q * q * ((2 * q * q + q * q⁻¹ + 1) * cheb (q + q⁻¹) (m + 1) -
      2 * q * cheb (q + q⁻¹) m)) * hqq

/-- **Only three spokes have a modulus with a cyclotomic square.** -/
theorem mem_of_spoke_modulus {d : ℝ} (hd : 2 < d) {n : ℕ} (hn : 2 ≤ n)
    (h : (d ^ 2 - 2) * cheb d (n - 1) = 2 * d * cheb d (n - 2))
    (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) : n = 3 ∨ n = 4 ∨ n = 5 := by
  obtain ⟨q, hq, rfl⟩ := exists_eq_add_inv_self hd
  have hq0 : 0 < q := by linarith
  have heq := spoke_equation hq0.ne' hn h
  have hx : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hd2 : (q + q⁻¹) ^ 2 = q ^ 2 + 2 + (q ^ 2)⁻¹ := by field_simp; ring
  rw [hd2] at hcyc
  have hn2 : n ≠ 2 := by
    rintro rfl
    simp only [Nat.reduceSub, cheb_zero, cheb_one] at h
    nlinarith
  by_contra hne
  obtain ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ :
      (∃ j, j ∉ [0] ∧ n = 2 + 2 * (j + 1)) ∨ ∃ j, j ∉ [0, 1] ∧ n = 1 + 2 * (j + 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k - 2, by simp; omega, by omega⟩
    · exact Or.inr ⟨k - 1, by simp; omega, by omega⟩
  · refine Translates.spokeEven.sq_notMem_maxCyclotomic Translates.spokeEven_check hj hx ?_ hcyc
    simp [Translates.spokeEven, coeffPoly, map_ofNat]
    linear_combination heq
  · refine Translates.spokeOdd.sq_notMem_maxCyclotomic Translates.spokeOdd_check hj hx ?_ hcyc
    simp [Translates.spokeOdd, coeffPoly, map_ofNat]
    linear_combination heq

/-- For `n = 4` the square of the modulus is `3 + √3`. -/
theorem sq_eq_of_spoke_modulus_four {d : ℝ} (hd : 2 < d)
    (h : (d ^ 2 - 2) * cheb d 3 = 2 * d * cheb d 2) : d ^ 2 = 3 + √3 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [cheb_add_two, cheb_one, cheb_zero, zero_add] at h
  have h0 : d * ((d ^ 2 - 3 - √3) * (d ^ 2 - 3 + √3)) = 0 := by linear_combination h - d * h3
  rcases mul_eq_zero.1 h0 with h0 | h0
  · linarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · linarith
  · nlinarith [Real.sqrt_nonneg 3]

end SmallIndexSubfactors
