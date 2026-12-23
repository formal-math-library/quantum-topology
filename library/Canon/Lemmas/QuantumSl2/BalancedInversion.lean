import Canon.RepresentationTheory.QuantumGroup.SlTwo.IntegralForm
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inversion of the balanced `q`-exponential

For a unit `v` of a commutative ring write `[m] = (v^m - v^{-m}) / (v - v⁻¹)` for the balanced
quantum integers (`balancedInt v m`). This file proves the addition formula
`[a + b] = v^b [a] + v^{-a} [b]` and the identity

`∑_{a + b = m} (-1)^b v^{a(a-1)/2 - b(b-1)/2} / ([a]! [b]!) = 0` for `m ≥ 1`,

which says that the series `∑ v^{m(m-1)/2} x^m / [m]!` and `∑ (-1)^m v^{-m(m-1)/2} x^m / [m]!`
are inverse to each other; and it specialises the identity to `v = exp (h / 2)` in `ℚ⟦h⟧`, where
it reads: the coefficients `v^{m(m-1)/2} (v - v⁻¹)^m / [m]!` of the quasi-R-matrix of `U_h(sl₂)`
and the coefficients `(-1)^m v^{-m(m-1)/2} (v - v⁻¹)^m / [m]!` convolve to zero in every degree
`m ≥ 1`.
-/

noncomputable section

open PowerSeries Finset

section General

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `[m] (v - v⁻¹) = v^m - v^{-m}`. -/
theorem balancedInt_natCast_mul_sub (m : ℕ) :
    balancedInt v (m : ℤ) * ((v : R) - ((v⁻¹ : Rˣ) : R)) =
      (v : R) ^ m - ((v⁻¹ : Rˣ) : R) ^ m := by
  rcases m with _ | n
  · simp [balancedInt]
  · have hs : ((n + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by positivity)
    have hterm (k : ℕ) : ((v ^ (((n + 1 : ℕ) : ℤ) - 1 - 2 * k) : Rˣ) : R) *
        ((v : R) - ((v⁻¹ : Rˣ) : R)) =
        ((v ^ (((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) : Rˣ) : R) -
          ((v ^ (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
      rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_sub_one]
      congr 3 <;> push_cast <;> ring
    have e0 : ((v ^ (((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) : Rˣ) : R) = (v : R) ^ (n + 1) := by
      rw [Nat.cast_zero, mul_zero, sub_zero, zpow_natCast, Units.val_pow_eq_pow_val]
    have e1 : ((v ^ (((n + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) : Rˣ) : R) =
        ((v⁻¹ : Rˣ) : R) ^ (n + 1) := by
      rw [show ((n + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) by ring, zpow_neg,
        zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [balancedInt, hs, Int.cast_one, one_mul, Finset.sum_mul, Int.natAbs_natCast,
      Finset.sum_congr rfl fun k _ => hterm k,
      Finset.sum_range_sub' (fun k : ℕ => ((v ^ (((n + 1 : ℕ) : ℤ) - 2 * (k : ℤ)) : Rˣ) : R)),
      e0, e1]

variable [IsDomain R]

/-- The addition formula `[a + b] = v^b [a] + v^{-a} [b]`. -/
theorem balancedInt_natCast_add (hv : (v : R) - ((v⁻¹ : Rˣ) : R) ≠ 0) (a b : ℕ) :
    balancedInt v ((a + b : ℕ) : ℤ) =
      (v : R) ^ b * balancedInt v (a : ℤ) + ((v⁻¹ : Rˣ) : R) ^ a * balancedInt v (b : ℤ) := by
  apply mul_right_cancel₀ hv
  rw [add_mul, mul_assoc, mul_assoc, balancedInt_natCast_mul_sub, balancedInt_natCast_mul_sub,
    balancedInt_natCast_mul_sub]
  ring

/-- The terms of the convolution of the two exponential series. -/
private def convTerm (w : ℕ → R) (p : ℕ × ℕ) : R :=
  (-1) ^ p.2 * (v : R) ^ p.1.choose 2 * ((v⁻¹ : Rˣ) : R) ^ p.2.choose 2 * w p.1 * w p.2

/-- For `v - v⁻¹ ≠ 0` and a sequence `w` with `[a + 1] * w (a + 1) = w a`, the balanced integer `[n
+ 1]` times the convolution sum of degree `n + 1` is `v ^ n - v⁻¹ ^ n` times the convolution sum of
degree `n`. -/
private theorem balancedInt_mul_sum_convTerm (hv : (v : R) - ((v⁻¹ : Rˣ) : R) ≠ 0) (w : ℕ → R)
    (hw : ∀ a : ℕ, balancedInt v ((a + 1 : ℕ) : ℤ) * w (a + 1) = w a) (n : ℕ) :
    balancedInt v ((n + 1 : ℕ) : ℤ) * ∑ p ∈ antidiagonal (n + 1), convTerm v w p =
      ((v : R) ^ n - ((v⁻¹ : Rˣ) : R) ^ n) * ∑ p ∈ antidiagonal n, convTerm v w p := by
  have h1 : balancedInt v ((n + 1 : ℕ) : ℤ) * ∑ p ∈ antidiagonal (n + 1), convTerm v w p =
      ∑ p ∈ antidiagonal (n + 1), (v : R) ^ p.2 * balancedInt v (p.1 : ℤ) * convTerm v w p +
        ∑ p ∈ antidiagonal (n + 1),
          ((v⁻¹ : Rˣ) : R) ^ p.1 * balancedInt v (p.2 : ℤ) * convTerm v w p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (mem_antidiagonal.1 hp), balancedInt_natCast_add v hv, add_mul]
  have h2 : ∑ p ∈ antidiagonal (n + 1), (v : R) ^ p.2 * balancedInt v (p.1 : ℤ) * convTerm v w p =
      (v : R) ^ n * ∑ p ∈ antidiagonal n, convTerm v w p := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
    have h0 : balancedInt v ((0 : ℕ) : ℤ) = 0 := by simp [balancedInt]
    rw [show ((0, n + 1) : ℕ × ℕ).1 = 0 from rfl, h0, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := mem_antidiagonal.1 hp
    have hch : (p.1 + 1).choose 2 = p.1.choose 2 + p.1 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    simp only [convTerm]
    rw [hch, pow_add, ← hp', pow_add]
    linear_combination ((-1) ^ p.2 * (v : R) ^ p.1.choose 2 * ((v⁻¹ : Rˣ) : R) ^ p.2.choose 2 *
      w p.2 * (v : R) ^ p.1 * (v : R) ^ p.2) * hw p.1
  have h3 : ∑ p ∈ antidiagonal (n + 1),
      ((v⁻¹ : Rˣ) : R) ^ p.1 * balancedInt v (p.2 : ℤ) * convTerm v w p =
      -(((v⁻¹ : Rˣ) : R) ^ n * ∑ p ∈ antidiagonal n, convTerm v w p) := by
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.mul_sum, ← Finset.sum_neg_distrib]
    have h0 : balancedInt v ((0 : ℕ) : ℤ) = 0 := by simp [balancedInt]
    rw [show ((n + 1, 0) : ℕ × ℕ).2 = 0 from rfl, h0, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n := mem_antidiagonal.1 hp
    have hch : (p.2 + 1).choose 2 = p.2.choose 2 + p.2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    simp only [convTerm]
    rw [hch, pow_add, ← hp', pow_add, pow_succ]
    linear_combination ((-1) ^ p.2 * (-1) * (v : R) ^ p.1.choose 2 *
      ((v⁻¹ : Rˣ) : R) ^ p.2.choose 2 * w p.1 * ((v⁻¹ : Rˣ) : R) ^ p.1 *
        ((v⁻¹ : Rˣ) : R) ^ p.2) * hw p.2
  rw [h1, h2, h3]
  ring

/-- If `w a = 1 / [a]!`, in the sense that `[a + 1] w (a + 1) = w a`, then
`∑_{a + b = m} (-1)^b v^{a(a-1)/2} v^{-b(b-1)/2} w a w b = 0` for `m ≥ 1`. -/
theorem sum_antidiagonal_balanced_eq_zero (hv : (v : R) - ((v⁻¹ : Rˣ) : R) ≠ 0) (w : ℕ → R)
    (hw : ∀ a : ℕ, balancedInt v ((a + 1 : ℕ) : ℤ) * w (a + 1) = w a)
    (hne : ∀ m : ℕ, m ≠ 0 → balancedInt v (m : ℤ) ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    ∑ p ∈ antidiagonal m, (-1) ^ p.2 * (v : R) ^ p.1.choose 2 *
      ((v⁻¹ : Rˣ) : R) ^ p.2.choose 2 * w p.1 * w p.2 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  clear hm
  induction n with
  | zero =>
    have h := balancedInt_mul_sum_convTerm v hv w hw 0
    rw [pow_zero, pow_zero, sub_self, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (hne 1 one_ne_zero)
  | succ n ih =>
    have h := balancedInt_mul_sum_convTerm v hv w hw (n + 1)
    rw [show ∑ p ∈ antidiagonal (n + 1), convTerm v w p = 0 from ih, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (hne (n + 1 + 1) (Nat.succ_ne_zero _))

end General

namespace QuantumSl2

/-- Every integer power of `v = exp (h / 2)` has constant coefficient `1`. -/
theorem constantCoeff_vUnit_zpow (j : ℤ) :
    constantCoeff ((vUnit ^ j : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
  have h1 : Units.map (constantCoeff (R := ℚ)).toMonoidHom vUnit = 1 := by
    ext
    rw [Units.coe_map, Units.val_one]
    show constantCoeff (rescale (1 / 2 : ℚ) (exp ℚ)) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  have h2 := congrArg (fun u : ℚˣ => (u : ℚ))
    (map_zpow (Units.map (constantCoeff (R := ℚ)).toMonoidHom) vUnit j)
  rw [h1, one_zpow] at h2
  exact h2

/-- The quantum integer `[m]` at `v = exp (h / 2)` has constant coefficient `m`. -/
theorem constantCoeff_balancedInt_vUnit (m : ℕ) :
    constantCoeff (balancedInt vUnit (m : ℤ)) = m := by
  rw [balancedInt, map_mul, map_intCast, map_sum, Int.natAbs_natCast]
  simp only [constantCoeff_vUnit_zpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases m with _ | n
  · simp
  · rw [Int.sign_eq_one_of_pos (by positivity)]
    simp

/-- The quantum integers `[m]`, `m ≥ 1`, at `v = exp (h / 2)` are not zero. -/
theorem balancedInt_vUnit_ne_zero {m : ℕ} (hm : m ≠ 0) : balancedInt vUnit (m : ℤ) ≠ 0 := by
  intro h
  have h1 := constantCoeff_balancedInt_vUnit m
  rw [h, map_zero] at h1
  exact hm (by exact_mod_cast h1.symm)

/-- The series `vDiff` is `v - v⁻¹` for `v = exp (h / 2)`. -/
theorem vDiff_eq : vDiff = (vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
  ext k
  show _ = coeff k (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ))
  rw [map_sub, coeff_rescale, coeff_rescale, coeff_exp, vDiff, coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- `v - v⁻¹` is not zero. -/
theorem vDiff_ne_zero : vDiff ≠ 0 := by
  intro h
  have h1 : coeff 1 vDiff = 1 := by
    rw [vDiff, coeff_mk]
    norm_num
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- `[a + 1] / [a + 1]! = 1 / [a]!` at `v = exp (h / 2)`. -/
theorem balancedInt_mul_inv_balancedFactorial (a : ℕ) :
    balancedInt vUnit ((a + 1 : ℕ) : ℤ) * (balancedFactorial vUnit (a + 1))⁻¹ =
      (balancedFactorial vUnit a)⁻¹ := by
  have hc : constantCoeff (balancedInt vUnit ((a + 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [constantCoeff_balancedInt_vUnit]
    exact_mod_cast Nat.succ_ne_zero a
  have hf : balancedFactorial vUnit (a + 1) =
      balancedFactorial vUnit a * balancedInt vUnit ((a + 1 : ℕ) : ℤ) := by
    rw [balancedFactorial, Finset.prod_range_succ, ← balancedFactorial, Nat.cast_add,
      Nat.cast_one]
  rw [hf, PowerSeries.mul_inv_rev, ← mul_assoc, PowerSeries.mul_inv_cancel _ hc, one_mul]

/-- The quantum factorial `[m]!` at `v = exp (h / 2)` has constant coefficient `m!`. -/
theorem constantCoeff_balancedFactorial_vUnit (m : ℕ) :
    constantCoeff (balancedFactorial vUnit m) = m.factorial := by
  rw [balancedFactorial, map_prod, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by rw [Nat.cast_add, Nat.cast_one],
    constantCoeff_balancedInt_vUnit]

/-- The inverse of the quantum factorial `[m]!` at `v = exp (h / 2)` is not zero. -/
theorem inv_balancedFactorial_vUnit_ne_zero (m : ℕ) : (balancedFactorial vUnit m)⁻¹ ≠ 0 := by
  rw [Ne, PowerSeries.inv_eq_zero, constantCoeff_balancedFactorial_vUnit]
  exact_mod_cast m.factorial_ne_zero

/-- `v = exp (h / 2)` is not `1`. -/
theorem vUnit_ne_one : (vUnit : ℚ⟦X⟧) ≠ 1 := by
  intro h
  have h1 : coeff 1 (vUnit : ℚ⟦X⟧) = 1 / 2 := by
    show coeff 1 (rescale (1 / 2 : ℚ) (exp ℚ)) = 1 / 2
    rw [coeff_rescale, coeff_exp]
    simp
  rw [h, coeff_one] at h1
  norm_num at h1

/-- `v⁻¹ = exp (-h / 2)` is not `1`. -/
theorem vUnit_inv_ne_one : ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ≠ 1 := by
  intro h
  exact vUnit_ne_one (by
    have h2 : (vUnit : ℚ⟦X⟧) * ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rwa [h, mul_one] at h2)

/-- The coefficients `v^{m(m-1)/2} (v - v⁻¹)^m / [m]!` of the quasi-R-matrix and the coefficients
`(-1)^m v^{-m(m-1)/2} (v - v⁻¹)^m / [m]!` convolve to zero in every degree `m ≥ 1`. -/
theorem sum_antidiagonal_quasiR_eq_zero {m : ℕ} (hm : m ≠ 0) :
    ∑ p ∈ antidiagonal m,
      (((vUnit ^ p.1.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ p.1 *
          (balancedFactorial vUnit p.1)⁻¹) *
        ((-1) ^ p.2 * ((vUnit⁻¹ ^ p.2.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ p.2 *
          (balancedFactorial vUnit p.2)⁻¹) = 0 := by
  have h := sum_antidiagonal_balanced_eq_zero vUnit (by rw [← vDiff_eq]; exact vDiff_ne_zero)
    (fun a => (balancedFactorial vUnit a)⁻¹) balancedInt_mul_inv_balancedFactorial
    (fun m hm => balancedInt_vUnit_ne_zero hm) hm
  have h2 : ∀ p ∈ antidiagonal m,
      (((vUnit ^ p.1.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ p.1 *
          (balancedFactorial vUnit p.1)⁻¹) *
        ((-1) ^ p.2 * ((vUnit⁻¹ ^ p.2.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ p.2 *
          (balancedFactorial vUnit p.2)⁻¹) =
      vDiff ^ m * ((-1) ^ p.2 * (vUnit : ℚ⟦X⟧) ^ p.1.choose 2 *
        ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ p.2.choose 2 * (balancedFactorial vUnit p.1)⁻¹ *
          (balancedFactorial vUnit p.2)⁻¹) := by
    intro p hp
    rw [← mem_antidiagonal.1 hp, pow_add, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, h, mul_zero]

end QuantumSl2

end
