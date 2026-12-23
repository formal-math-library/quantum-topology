/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-!
# Division by a linear form in two variables

Let `A` be a ring with enough maps to `ℂ`, and `d, e` in `A` such that `d` is not a zero divisor
and `e` is not one modulo `d`. Then `d X_u + e X_v` is not a zero divisor on `A[σ]`, and it
divides the polynomials vanishing on its zeros. So the equation of a crossing, linear in the first
column of its block, is regular and cuts out a reduced subset over any such base.

## Main results

* `MvPolynomial.eq_zero_of_linearForm_mul`, `MvPolynomial.linearForm_dvd_of_vanishing`.
-/

noncomputable section

namespace MvPolynomial

variable {A α σ : Type*} [CommRing A] {ev : α → A →+* ℂ}
  (hev : ∀ a, (∀ w, ev w a = 0) → a = 0) {d e : A} (hd : ∀ a, d * a = 0 → a = 0) {u v : σ}
  (huv : u ≠ v) {P : MvPolynomial σ A}

include hev in
/-- A polynomial whose values all vanish is zero. -/
theorem eq_zero_of_eval₂_eq_zero (h : ∀ w x, eval₂ (ev w) x P = 0) : P = 0 := by
  ext m
  rw [coeff_zero]
  refine hev _ fun w => ?_
  have : map (ev w) P = 0 := funext fun x => by rw [eval_map, h, map_zero]
  rw [← coeff_map, this, coeff_zero]

include hev hd huv in
/-- The linear form is not a zero divisor. -/
theorem eq_zero_of_linearForm_mul
    (h : ∀ w x, (ev w d * x u + ev w e * x v) * eval₂ (ev w) x P = 0) : P = 0 := by
  classical
  ext m
  rw [coeff_zero]
  refine hd _ (hev _ fun w => ?_)
  by_cases hw : ev w d = 0
  · rw [map_mul, hw, zero_mul]
  have h0 : (C (ev w d) * X u + C (ev w e) * X v) * map (ev w) P = 0 := funext fun x => by
    simpa [eval_map] using h w x
  have hne : C (ev w d) * X u + C (ev w e) * X v ≠ (0 : MvPolynomial σ ℂ) := fun e₀ => by
    have := congrArg (eval (Function.update (0 : σ → ℂ) u 1)) e₀
    simp [Function.update_of_ne huv.symm, hw] at this
  rw [map_mul, ← coeff_map, (mul_eq_zero.1 h0).resolve_left hne, coeff_zero, mul_zero]

variable (he : ∀ b, d ∣ e * b → d ∣ b)

include huv in
/-- A power of `d` times a polynomial is, modulo the linear form, free of its first variable. -/
theorem exists_pow_mul_eq_add (P : MvPolynomial σ A) :
    ∃ (N : ℕ) (Q R : MvPolynomial σ A), C (d ^ N) * P = (C d * X u + C e * X v) * Q + R ∧
      ∀ (f : A →+* ℂ) x x', (∀ s, s ≠ u → x s = x' s) → eval₂ f x R = eval₂ f x' R := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, C a, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨N, Q, R, h, hR⟩ := hp
    obtain ⟨N', Q', R', h', hR'⟩ := hq
    refine ⟨N + N', C (d ^ N') * Q + C (d ^ N) * Q', C (d ^ N') * R + C (d ^ N) * R', ?_,
      fun f x x' hx => by simp [hR f x x' hx, hR' f x x' hx]⟩
    simp only [pow_add, map_mul, map_pow] at h h' ⊢
    linear_combination C d ^ N' * h + C d ^ N * h'
  | mul_X p s hp =>
    obtain ⟨N, Q, R, h, hR⟩ := hp
    by_cases hs : s = u
    · subst hs
      refine ⟨N + 1, Q * C d * X s + R, -(R * C e * X v), ?_, fun f x x' hx => by
        simp [hR f x x' hx, hx v huv.symm]⟩
      simp only [pow_succ, map_mul, map_pow] at h ⊢
      linear_combination C d * X s * h
    · refine ⟨N, Q * X s, R * X s, ?_, fun f x x' hx => by simp [hR f x x' hx, hx s hs]⟩
      linear_combination X s * h

include hev hd he huv in
/-- The linear form divides the polynomials vanishing on its zeros. -/
theorem linearForm_dvd_of_vanishing
    (h : ∀ w x, ev w d * x u + ev w e * x v = 0 → eval₂ (ev w) x P = 0) :
    C d * X u + C e * X v ∣ P := by
  classical
  obtain ⟨N, Q, R, hN, hR⟩ := exists_pow_mul_eq_add (d := d) (e := e) huv P
  have hdC : ∀ p : MvPolynomial σ A, C d * p = 0 → p = 0 := fun p hp => by
    ext m
    rw [coeff_zero]
    exact hd _ (by rw [← coeff_C_mul, hp, coeff_zero])
  have hR0 : R = 0 := hdC R (eq_zero_of_eval₂_eq_zero hev fun w x => by
    rw [eval₂_mul, eval₂_C]
    by_cases hw : ev w d = 0
    · rw [hw, zero_mul]
    have hy : ev w d * Function.update x u (-(ev w e * x v) / ev w d) u +
        ev w e * Function.update x u (-(ev w e * x v) / ev w d) v = 0 := by
      rw [Function.update_self, Function.update_of_ne huv.symm]
      field_simp
      ring
    have e₁ := congrArg (eval₂ (ev w) (Function.update x u (-(ev w e * x v) / ev w d))) hN
    simp only [eval₂_mul, eval₂_add, eval₂_C, eval₂_X, h w _ hy, hy, mul_zero, zero_mul,
      zero_add] at e₁
    rw [hR (ev w) x (Function.update x u (-(ev w e * x v) / ev w d))
      (fun s hs => (Function.update_of_ne hs _ _).symm), ← e₁, mul_zero])
  rw [hR0, add_zero] at hN
  clear hR0 hR R
  induction N generalizing Q with
  | zero => exact ⟨Q, by simpa using hN⟩
  | succ N ih =>
    have hv : C d ∣ C e * Q * X v := ⟨C (d ^ N) * P - X u * Q, by
      simp only [pow_succ, map_mul, map_pow] at hN ⊢
      linear_combination -hN⟩
    rw [C_dvd_iff_dvd_coeff] at hv
    obtain ⟨Q', rfl⟩ : C d ∣ Q := (C_dvd_iff_dvd_coeff _ _).2 fun m => he _ (by
      have h' := hv (m + Finsupp.single v 1)
      rwa [coeff_mul_X, coeff_C_mul] at h')
    refine ih Q' (sub_eq_zero.1 (hdC _ ?_))
    simp only [pow_succ, map_mul, map_pow] at hN ⊢
    linear_combination hN

end MvPolynomial
