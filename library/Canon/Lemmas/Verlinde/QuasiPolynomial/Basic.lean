/-
Quasi-polynomials.
-/
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Quasi-polynomials

A quasi-polynomial is a polynomial on every class of remainders modulo some number.  So are its
sums.

## Main definitions

* `Verlinde.IsQuasiPolynomial f`: the function `f` on the integers is a quasi-polynomial.

## Main results

* `Verlinde.IsQuasiPolynomial.exists_add_one_sub`: the sums of a quasi-polynomial.
-/

open Polynomial

namespace Verlinde

/-- A function on the integers is a quasi-polynomial if for some `D` it is a polynomial on every
class of remainders modulo `D`. -/
def IsQuasiPolynomial (f : ℤ → ℚ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ r : ℤ, ∃ p : ℚ[X], ∀ y : ℤ, f (r + D * y) = p.eval (y : ℚ)

/-- Two quasi-polynomials have a common period. -/
theorem IsQuasiPolynomial.exists_period {f g : ℤ → ℚ} (hf : IsQuasiPolynomial f)
    (hg : IsQuasiPolynomial g) : ∃ D : ℕ, 0 < D ∧ ∀ r : ℤ, ∃ p q : ℚ[X], ∀ y : ℤ,
      f (r + D * y) = p.eval (y : ℚ) ∧ g (r + D * y) = q.eval (y : ℚ) := by
  obtain ⟨D, hD, hf⟩ := hf
  obtain ⟨E, hE, hg⟩ := hg
  refine ⟨D * E, Nat.mul_pos hD hE, fun r => ?_⟩
  obtain ⟨p, hp⟩ := hf r
  obtain ⟨q, hq⟩ := hg r
  refine ⟨p.comp (C (E : ℚ) * X), q.comp (C (D : ℚ) * X), fun y => ⟨?_, ?_⟩⟩
  · rw [show r + (D * E : ℕ) * y = r + D * (E * y) by push_cast; ring, hp]
    simp
  · rw [show r + (D * E : ℕ) * y = r + E * (D * y) by push_cast; ring, hq]
    simp

theorem IsQuasiPolynomial.add {f g : ℤ → ℚ} (hf : IsQuasiPolynomial f)
    (hg : IsQuasiPolynomial g) : IsQuasiPolynomial fun x => f x + g x := by
  obtain ⟨D, hD, h⟩ := hf.exists_period hg
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨p, q, h⟩ := h r
  exact ⟨p + q, fun y => by simp [h]⟩

theorem IsQuasiPolynomial.mul {f g : ℤ → ℚ} (hf : IsQuasiPolynomial f)
    (hg : IsQuasiPolynomial g) : IsQuasiPolynomial fun x => f x * g x := by
  obtain ⟨D, hD, h⟩ := hf.exists_period hg
  refine ⟨D, hD, fun r => ?_⟩
  obtain ⟨p, q, h⟩ := h r
  exact ⟨p * q, fun y => by simp [h]⟩

theorem isQuasiPolynomial_const (c : ℚ) : IsQuasiPolynomial fun _ => c :=
  ⟨1, one_pos, fun _ => ⟨C c, fun _ => eval_C.symm⟩⟩

theorem isQuasiPolynomial_linear (c d : ℤ) : IsQuasiPolynomial fun x => (c * x + d : ℤ) :=
  ⟨1, one_pos, fun r => ⟨C (c : ℚ) * X + C (c * r + d : ℚ), fun y => by simp; ring⟩⟩

theorem isQuasiPolynomial_dvd {D : ℕ} (hD : 0 < D) (c r : ℤ) :
    IsQuasiPolynomial fun x => if (D : ℤ) ∣ c * x - r then 1 else 0 :=
  ⟨D, hD, fun s => ⟨C (if (D : ℤ) ∣ c * s - r then 1 else 0), fun y => by
    have : c * (s + D * y) - r = (c * s - r) + D * (c * y) := by ring
    simp only [eval_C, this, dvd_add_left (dvd_mul_right (D : ℤ) _)]⟩⟩

/-- Every integer has one remainder. -/
theorem sum_dvd {D : ℕ} (hD : 0 < D) (x : ℤ) (h : ℤ → ℚ) :
    ∑ r ∈ Finset.range D, (if (D : ℤ) ∣ x - r then 1 else 0) * h r = h (x % D) := by
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x hD'.ne')
  have hrD : r < D := by exact_mod_cast hr ▸ Int.emod_lt_of_pos x hD'
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.2 hrD) fun s hs hsr => ?_, hr,
    if_pos (hr ▸ Int.dvd_self_sub_emod), one_mul]
  rw [if_neg fun h => hsr ?_, zero_mul]
  have h₁ : x % D = s % D :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)
  rw [hr, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hs)] at h₁
  exact_mod_cast h₁.symm

/-- Every polynomial is a difference of values of a polynomial. -/
theorem exists_polynomial_add_one_sub (p : ℚ[X]) :
    ∃ P : ℚ[X], ∀ x : ℚ, P.eval (x + 1) - P.eval x = p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun x => by rw [eval_add, eval_add, eval_add, ← hP, ← hQ]; ring⟩
  | monomial n a =>
    refine ⟨C (a / (n + 1)) * Polynomial.bernoulli (n + 1), fun x => ?_⟩
    have hn : (n + 1 : ℚ) ≠ 0 := by positivity
    simp only [eval_mul, eval_C, eval_monomial, add_comm x, bernoulli_eval_one_add,
      Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Every function on the integers is a difference of values of a function. -/
theorem exists_add_one_sub (f : ℤ → ℚ) : ∃ F : ℤ → ℚ, ∀ x, F (x + 1) - F x = f x := by
  refine ⟨fun x => ∑ i ∈ Finset.range x.toNat, f i - ∑ i ∈ Finset.range (-x).toNat, f (-i - 1),
    fun x => ?_⟩
  dsimp only
  obtain ⟨n, rfl | rfl⟩ := x.eq_nat_or_neg
  · rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, show (n : ℤ).toNat = n by omega,
      show (-((n : ℤ) + 1)).toNat = 0 by omega, show (-(n : ℤ)).toNat = 0 by omega,
      Finset.sum_range_succ]
    simp
  · cases n with
    | zero => simp
    | succ n =>
      rw [show (-((n + 1 : ℕ) : ℤ) + 1).toNat = 0 by omega,
        show (-((n + 1 : ℕ) : ℤ)).toNat = 0 by omega,
        show (-(-((n + 1 : ℕ) : ℤ) + 1)).toNat = n by omega,
        show (-(-((n + 1 : ℕ) : ℤ))).toNat = n + 1 by omega, Finset.sum_range_succ,
        show (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) by omega]
      ring

/-- Sums of a quasi-polynomial are values of a quasi-polynomial. -/
theorem IsQuasiPolynomial.exists_add_one_sub {f : ℤ → ℚ} (hf : IsQuasiPolynomial f) :
    ∃ F, IsQuasiPolynomial F ∧ ∀ x, F (x + 1) - F x = f x := by
  obtain ⟨D, hD, hf⟩ := hf
  obtain ⟨F, hF⟩ := Verlinde.exists_add_one_sub f
  refine ⟨F, ⟨D, hD, fun r => ?_⟩, hF⟩
  choose p hp using hf
  obtain ⟨P, hP⟩ := exists_polynomial_add_one_sub (∑ i ∈ Finset.range D, p (r + i))
  refine ⟨P + C (F r - P.eval 0), fun y => ?_⟩
  have key (y : ℤ) : F (r + D * (y + 1 : ℤ)) - P.eval ((y + 1 : ℤ) : ℚ) =
      F (r + D * y) - P.eval (y : ℚ) := by
    have h := Finset.sum_range_sub (fun i : ℕ => F (r + D * y + i)) D
    have h' : ∑ i ∈ Finset.range D, (F (r + D * y + (i + 1 : ℕ)) - F (r + D * y + i)) =
        ∑ i ∈ Finset.range D, (p (r + i)).eval (y : ℚ) := Finset.sum_congr rfl fun i _ => by
      rw [← hp, Nat.cast_succ, ← add_assoc, hF, add_right_comm]
    rw [h', ← eval_finsetSum, ← hP] at h
    push_cast at h ⊢
    rw [add_zero] at h
    rw [mul_add, mul_one, ← add_assoc]
    linear_combination -h
  have h : F (r + D * y) - P.eval (y : ℚ) = F r - P.eval 0 := by
    induction y with
    | zero => simp
    | succ n ih => exact (key n).trans ih
    | pred n ih => rw [← ih, ← key, sub_add_cancel]
  rw [eval_add, eval_C, ← h, add_sub_cancel]

end Verlinde
