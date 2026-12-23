/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.NumberTheory.TotallyPositive
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Primes modulo squares of totally positive numbers

A square root of a rational number that is not a square has its negative as a conjugate, so it is
not totally positive.  Hence different primes stay different modulo squares of quotients of totally
positive numbers.

* `MinpolyRoots.not_isTotallyPositiveB_of_sq_eq`: square roots of rational numbers.
* `MinpolyRoots.prime_mul_sq_ne_prime_mul_sq`: the classes of two primes.
-/

open Polynomial

namespace MinpolyRoots

variable {K : Type*} [Field K] [CharZero K]

/-- A square root of a rational number that is not a square is not totally positive. -/
theorem not_isTotallyPositiveB_of_sq_eq {r : K} {c : ℚ} (hc : ¬ IsSquare c)
    (hr : r ^ 2 = algebraMap ℚ K c) : ¬ IsTotallyPositiveB r := by
  intro h
  have hi : Irreducible (X ^ 2 - C c : ℚ[X]) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => hc ⟨b, by rw [← hb, sq]⟩
  have hm : X ^ 2 - C c = minpoly ℚ r :=
    minpoly.eq_of_irreducible_of_monic hi (by simp [hr]) (monic_X_pow_sub_C c two_ne_zero)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ ℂ c) two_pos
  obtain ⟨s, hs, e₁⟩ := h z (by simp [← hm, hz])
  obtain ⟨t, ht, e₂⟩ := h (-z) (by simp [← hm, hz])
  have h₀ : ((s + t : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_add, ← e₁, ← e₂, add_neg_cancel]
  have : s + t = 0 := by exact_mod_cast h₀
  linarith

/-- Two different primes are different modulo squares of quotients of totally positive numbers. -/
theorem prime_mul_sq_ne_prime_mul_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : K} (ha : IsTotallyPositiveB a) (hb : IsTotallyPositiveB b) :
    (p : K) * a ^ 2 ≠ q * b ^ 2 := by
  intro h
  have ha₀ : a ≠ 0 := by
    rintro rfl
    obtain ⟨s, hs, e⟩ := ha 0 (by rw [minpoly.zero]; simp)
    exact hs.ne' (by exact_mod_cast e.symm)
  have hq₀ : IsTotallyPositiveB (q : K) := by
    intro z hz
    rw [← map_natCast (algebraMap ℚ K) q, minpoly.eq_X_sub_C] at hz
    refine ⟨q, Nat.cast_pos.2 hq.pos, ?_⟩
    simpa [sub_eq_zero] using hz
  have hm : ∀ x ∈ {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r}, ∀ y ∈ {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r},
      x * y ∈ {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r} := fun _ ⟨r, hr, e⟩ _ ⟨s, hs, e'⟩ =>
    ⟨r * s, mul_pos hr hs, by rw [e, e', Complex.ofReal_mul]⟩
  refine not_isTotallyPositiveB_of_sq_eq (r := q * (b * a⁻¹)) (c := p * q) ?_ ?_
    (forall_root_mul hm hq₀ (forall_root_mul hm hb (forall_root_inv
      (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r}) (fun c ⟨r, hr, e⟩ =>
        show ∃ s : ℝ, 0 < s ∧ c⁻¹ = s from ⟨r⁻¹, inv_pos.2 hr, by rw [e, Complex.ofReal_inv]⟩) ha)))
  · rw [← Nat.cast_mul, Rat.isSquare_natCast_iff]
    rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ : p ∣ c := (hp.dvd_mul.1 ⟨q, hc.symm⟩).elim id id
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1
      ⟨d * d, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hc]; ring)⟩)
  · have : (b * a⁻¹) ^ 2 * q = p := by
      rw [mul_pow, inv_pow]
      field_simp
      linear_combination -h
    rw [map_mul, map_natCast, map_natCast]
    linear_combination (q : K) * this

end MinpolyRoots
