/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The angles of the base knots are independent over the rationals

For a natural number `m ≥ 1` let `θ` be an angle with `cos θ = 1 - 1/(2m)`, so that `e^{iθ}` is a
root of `m X² - (2m - 1) X + m`. If each of the numbers has a prime factor dividing none of the
others, these angles are independent over `ℚ` together with `π`: a multiplicative relation
between the roots would make `M e^{±iθ}` integral for an integer `M` prime to that factor `p`,
and so `M (2m - 1)/m` an integer.
-/

open Complex Finset
open scoped Real

namespace TopologicalFour.InfiniteRank

/-- If `z + z⁻¹ = 2 - 1/m` then `m z` is an algebraic integer. -/
theorem isIntegral_natCast_mul {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z ≠ 0)
    (h : z + z⁻¹ = 2 - 1 / (m : ℂ)) : IsIntegral ℤ ((m : ℂ) * z) := by
  refine ⟨.X ^ 2 - .C (2 * (m : ℤ) - 1) * .X + .C ((m : ℤ) ^ 2), by monicity!, ?_⟩
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  field_simp at h
  simp [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  linear_combination (m : ℂ) * h

/-- The power of an algebraic integer with a scalar: if `m z` and `m z⁻¹` are integral, so is
`m ^ |k| z ^ k`. -/
theorem isIntegral_natCast_pow_mul_zpow {z : ℂ} {m : ℕ} (h₁ : IsIntegral ℤ ((m : ℂ) * z))
    (h₂ : IsIntegral ℤ ((m : ℂ) * z⁻¹)) (k : ℤ) :
    IsIntegral ℤ (((m ^ k.natAbs : ℕ) : ℂ) * z ^ k) := by
  obtain hk | hk := k.natAbs_eq
  · rw [hk, Int.natAbs_natCast, zpow_natCast, Nat.cast_pow, ← mul_pow]
    exact h₁.pow _
  · rw [hk, Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow, Nat.cast_pow,
      ← mul_pow]
    exact h₂.pow _

/-- For `z + z⁻¹ = 2 - 1/m` with `p ∣ m`, `p ≥ 2`, and `M` prime to `p`, no positive power of `z`
and of `z⁻¹` both become integral on multiplication by `M`. -/
theorem not_isIntegral_mul_pow {z : ℂ} {m p M E : ℕ} (hm : m ≠ 0) (hp : 2 ≤ p) (hpm : p ∣ m)
    (hM : M.Coprime p) (hE : 0 < E)
    (h : z + z⁻¹ = 2 - 1 / (m : ℂ)) (h₁ : IsIntegral ℤ ((M : ℂ) * z ^ E))
    (h₂ : IsIntegral ℤ ((M : ℂ) * z⁻¹ ^ E)) : False := by
  have key : ∀ w : ℂ, IsIntegral ℤ ((M : ℂ) * w ^ E) → IsIntegral ℤ ((M : ℂ) * w) := by
    intro w hw
    refine IsIntegral.of_pow hE ?_
    obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
    have := (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (M : ℤ) ^ e)).mul hw
    rwa [show ((M : ℂ) * w) ^ (e + 1) = algebraMap ℤ ℂ ((M : ℤ) ^ e) * ((M : ℂ) * w ^ (e + 1)) by
      rw [map_pow, map_natCast]; ring]
  have hsum := (key z h₁).add (key _ h₂)
  rw [← mul_add, h, show (M : ℂ) * (2 - 1 / (m : ℂ)) =
    algebraMap ℚ ℂ ((M : ℚ) * (2 - 1 / (m : ℚ))) by simp,
    isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective, IsIntegrallyClosed.isIntegral_iff] at hsum
  obtain ⟨y, hy⟩ := hsum
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [algebraMap_int_eq, eq_intCast] at hy
  field_simp at hy
  have hd : (m : ℤ) ∣ (M : ℤ) :=
    ⟨2 * M - y, by exact_mod_cast (by linear_combination hy : (M : ℚ) = m * (2 * M - y))⟩
  exact absurd (hM.symm.eq_one_of_dvd (hpm.trans (Int.natCast_dvd_natCast.mp hd))) (by omega)

/-- **Independence of the angles**: if `cos θᵢ = 1 - 1/(2mᵢ)` and each `mᵢ` has a factor `pᵢ ≥ 2`
prime to all the other `mⱼ`, then an integer combination of the `θᵢ` is a rational multiple of `π`
only if it is trivial. -/
theorem eq_zero_of_sum_mul_angle_eq {ι : Type*} [Fintype ι] {m p : ι → ℕ} (hm : ∀ i, m i ≠ 0)
    (hp : ∀ i, 2 ≤ p i) (hpm : ∀ i, p i ∣ m i) (hco : ∀ i j, i ≠ j → (p i).Coprime (m j)) {θ : ι → ℝ}
    (hθ : ∀ i, Real.cos (θ i) = 1 - 1 / (2 * (m i : ℝ))) {n : ι → ℤ} {q : ℚ}
    (h : ∑ i, (n i : ℝ) * θ i = q * π) : n = 0 := by
  classical
  set z : ι → ℂ := fun i => exp (θ i * I) with hz
  have hz0 : ∀ i, z i ≠ 0 := fun i => exp_ne_zero _
  have hzz : ∀ i, z i + (z i)⁻¹ = 2 - 1 / (m i : ℂ) := by
    intro i
    rw [hz, ← exp_neg, ← neg_mul, ← two_cos, ← ofReal_cos, hθ]
    have : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i)
    push_cast
    field_simp
  set k : ι → ℤ := fun i => 2 * q.den * n i with hk
  have hprod : ∏ i, z i ^ k i = 1 := by
    simp_rw [hz, ← exp_int_mul]
    rw [← exp_sum, exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have : ∑ i, (k i : ℝ) * θ i = q.num * (2 * π) := by
      rw [← hq, show ∑ i, (k i : ℝ) * θ i = 2 * q.den * ∑ i, (n i : ℝ) * θ i by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; simp only [hk]; push_cast; ring, h]
      ring
    calc ∑ i, (k i : ℂ) * ((θ i : ℂ) * I) = ((∑ i, (k i : ℝ) * θ i : ℝ) : ℂ) * I := by
          push_cast; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ = (q.num : ℂ) * (2 * π * I) := by rw [this]; push_cast; ring
  funext i
  by_contra hi
  have hki : k i ≠ 0 := by simp [hk, show n i ≠ 0 from hi]
  set M := ∏ j ∈ univ.erase i, m j ^ (k j).natAbs with hM
  have hMc : M.Coprime (p i) :=
    Nat.Coprime.prod_left fun j hj => (hco i j (ne_of_mem_erase hj).symm).symm.pow_left _
  have hint : ∀ e : ℤ, (e = 1 ∨ e = -1) → IsIntegral ℤ ((M : ℂ) * z i ^ (e * k i)) := by
    intro e he
    have hsplit := Finset.mul_prod_erase univ (fun j => z j ^ (e * k j)) (mem_univ i)
    have hone : ∏ j, z j ^ (e * k j) = 1 := by
      simp_rw [mul_comm e, zpow_mul]
      rw [Finset.prod_zpow, hprod, one_zpow]
    rw [hone] at hsplit
    rw [eq_inv_of_mul_eq_one_left hsplit, ← prod_inv_distrib, hM, Nat.cast_prod,
      ← prod_mul_distrib]
    refine IsIntegral.prod _ fun j _ => ?_
    have hj := isIntegral_natCast_pow_mul_zpow
      (isIntegral_natCast_mul (hm j) (hz0 j) (hzz j))
      (isIntegral_natCast_mul (hm j) (inv_ne_zero (hz0 j))
        (by rw [inv_inv, add_comm, hzz j])) (-(e * k j))
    have he' : (-(e * k j)).natAbs = (k j).natAbs := by rcases he with rfl | rfl <;> simp
    rw [he', zpow_neg] at hj
    exact hj
  obtain hk' | hk' := (k i).natAbs_eq
  all_goals
    have h₁ := hint 1 (.inl rfl)
    have h₂ := hint (-1) (.inr rfl)
    rw [one_mul, hk'] at h₁
    rw [neg_one_mul, hk'] at h₂
    simp only [neg_neg, zpow_neg, zpow_natCast, ← inv_pow] at h₁ h₂
    exact not_isIntegral_mul_pow (hm i) (hp i) (hpm i) hMc (Int.natAbs_pos.mpr hki) (hzz i) (by assumption)
      (by assumption)

end TopologicalFour.InfiniteRank
