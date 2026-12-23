import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The residue of a Laurent series

The coefficient of `X⁻¹` in `z dX` does not depend on the coordinate: for a substitution
`X ↦ c`, where `c` generates the ideal of `X`, the series `z` and `z(c) c'` have the same residue.

## Main results

* `SatakeTheory.coeff_map_mul_derivative`
-/

namespace SatakeTheory

open PowerSeries LaurentSeries

variable {R : Type*} [CommRing R]

/-- The form `c⁻ⁿ⁻¹ dc`, for `c = X u`, has residue one for `n = 0` and none otherwise. -/
theorem coeff_pow_mul_derivative_X_mul [IsAddTorsionFree R] {u v : R⟦X⟧} (h : u * v = 1) (n : ℕ) :
    coeff n (v ^ (n + 1) * d⁄dX R (X * u)) = if n = 0 then 1 else 0 := by
  have h₁ : v ^ (n + 1) * d⁄dX R (X * u) = v ^ n + X * (v ^ (n + 1) * d⁄dX R u) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul]
    linear_combination v ^ n * h
  rw [h₁, map_add]
  cases n with
  | zero => simp
  | succ n =>
    have h₂ : d⁄dX R v = - (v ^ 2 * d⁄dX R u) := by
      have h₃ := congrArg (d⁄dX R) h
      rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul] at h₃
      linear_combination v * h₃ - d⁄dX R v * h
    have h₄ : coeff n (d⁄dX R (v ^ (n + 1))) = -((n + 1) • coeff n (v ^ (n + 2) * d⁄dX R u)) := by
      rw [derivative_pow, h₂, ← map_nsmul, ← map_neg, nsmul_eq_mul, Nat.add_sub_cancel]
      congr 1
      ring
    rw [coeff_derivative] at h₄
    rw [coeff_succ_X_mul, if_neg n.succ_ne_zero]
    refine nsmul_right_injective n.succ_ne_zero ?_
    simp only [Nat.succ_eq_add_one, smul_add, smul_zero]
    rw [nsmul_eq_mul, mul_comm, Nat.cast_succ, h₄, neg_add_cancel]

/-- The residue of `X⁻ⁿ⁻¹ p` is the coefficient of `Xⁿ` in `p`. -/
theorem coeff_single_pow_mul (n : ℕ) (p : R⟦X⟧) :
    (HahnSeries.single (-1 : ℤ) (1 : R) ^ (n + 1) * (p : R⸨X⸩)).coeff (-1) = coeff n p := by
  rw [HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - (n + 1) • (-1 : ℤ) = n by simp, coeff_coe_powerSeries]

/-- A power series has no residue. -/
theorem coeff_neg_one_coe (p : R⟦X⟧) : (p : R⸨X⸩).coeff (-1) = 0 := by
  rw [PowerSeries.coeff_coe, if_pos (by norm_num)]

/-- **Residues do not depend on the coordinate.** A substitution of a generator of the ideal of
the variable, times the derivative of that generator, keeps the residue. -/
theorem coeff_map_mul_derivative [IsAddTorsionFree R] {σ : R⸨X⸩ →+* R⸨X⸩}
    (hC : ∀ r, σ (HahnSeries.C r) = HahnSeries.C r) (hσ : ∀ p : R⟦X⟧, ∃ q : R⟦X⟧, σ p = q)
    {u v : R⟦X⟧} (h : u * v = 1) (hX : σ (X : R⟦X⟧) = (X * u : R⟦X⟧)) (z : R⸨X⸩) :
    (σ z * (d⁄dX R (X * u) : R⟦X⟧)).coeff (-1) = z.coeff (-1) := by
  set w : R⸨X⸩ := HahnSeries.single (-1 : ℤ) (1 : R) with hw'
  have hw : w * ((X : R⟦X⟧) : R⸨X⸩) = 1 := by
    rw [hw', coe_X, HahnSeries.single_mul_single]
    simp
  have hv : σ w = w * v := by
    have h₁ : σ w * (((X : R⟦X⟧) : R⸨X⸩) * u) = 1 := by
      rw [← map_mul, ← hX, ← map_mul, hw, map_one]
    have h₂ : (u : R⸨X⸩) * v = 1 := by rw [← map_mul, h, map_one]
    linear_combination w * v * h₁ - σ w * hw - σ w * w * (X : R⟦X⟧) * h₂
  suffices H : ∀ (n : ℕ) (p : R⟦X⟧), (σ (w ^ n * p) * (d⁄dX R (X * u) : R⟦X⟧)).coeff (-1) =
      (w ^ n * (p : R⸨X⸩)).coeff (-1) by
    obtain ⟨⟨p, _, n, rfl⟩, hp⟩ :=
      IsLocalization.surj (Submonoid.powers (X : R⟦X⟧)) z
    have hz : z = w ^ n * (p : R⸨X⸩) := by
      have h₁ : w ^ n * (((X : R⟦X⟧) : R⸨X⸩) ^ n) = 1 := by rw [← mul_pow, hw, one_pow]
      have h₂ : z * (((X : R⟦X⟧) : R⸨X⸩) ^ n) = p := by rw [← map_pow]; exact hp
      linear_combination w ^ n * h₂ - z * h₁
    rw [hz, H]
  intro n
  induction n with
  | zero =>
    intro p
    obtain ⟨q, hq⟩ := hσ p
    rw [pow_zero, one_mul, hq, ← map_mul, coeff_neg_one_coe, coeff_neg_one_coe]
  | succ n ih =>
    intro p
    have hp : w ^ (n + 1) * (p : R⸨X⸩) = w ^ n * ((mk fun i => coeff (i + 1) p : R⟦X⟧) : R⸨X⸩) +
        w ^ (n + 1) * ((C (constantCoeff p) : R⟦X⟧) : R⸨X⸩) := by
      conv_lhs => rw [eq_shift_mul_X_add_const p, map_add, map_mul]
      linear_combination w ^ n * ((mk fun i => coeff (i + 1) p : R⟦X⟧) : R⸨X⸩) * hw
    rw [hp, map_add, add_mul, HahnSeries.coeff_add, HahnSeries.coeff_add, ih, coeff_single_pow_mul]
    congr 1
    have h₃ : σ (w ^ (n + 1) * ((C (constantCoeff p) : R⟦X⟧) : R⸨X⸩)) *
        (d⁄dX R (X * u) : R⟦X⟧) =
        w ^ (n + 1) * (C (constantCoeff p) * (v ^ (n + 1) * d⁄dX R (X * u)) : R⟦X⟧) := by
      rw [map_mul, map_pow, hv, coe_C, hC, ← coe_C]
      simp only [map_mul, map_pow]
      ring
    rw [h₃, coeff_single_pow_mul, coeff_C_mul, coeff_pow_mul_derivative_X_mul h, coeff_C]
    split_ifs <;> simp

end SatakeTheory
