/-
The square roots of `2 + φ`, for `φ` the golden ratio, are not totally positive.
-/
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.NumberTheory.TotallyPositive
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree

/-!
# The roots of `X⁴ - 5X² + 5` are not totally positive

The number `x = 2 + φ = (5 + √5) / 2`, for `φ` the golden ratio, is a root of `X² - 5X + 5`
and is totally positive, but its square roots are not: they are roots of `X⁴ - 5X² + 5`, which
is irreducible over `ℚ` by Eisenstein's criterion at `5` and is an even polynomial, so the
conjugates of a root `r` include `-r`.

* `MinpolyRoots.irreducible_quartic`: `X⁴ - 5X² + 5` is irreducible over `ℚ`.
* `MinpolyRoots.not_isTotallyPositive_of_quartic`: no root of it in a field of characteristic
  zero is totally positive.
* `MinpolyRoots.mul_sq_ne_sq_of_quadratic`: if `x² - 5x + 5 = 0`, then `x a² ≠ b²` for all
  totally positive `a` and `b`.
-/

open Polynomial

namespace MinpolyRoots

/-- The polynomial `X⁴ - 5X² + 5` is irreducible over `ℤ`, by Eisenstein's criterion at `5`. -/
theorem irreducible_quartic_int : Irreducible (X ^ 4 - 5 * X ^ 2 + 5 : ℤ[X]) := by
  have hm : (X ^ 4 - 5 * X ^ 2 + 5 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 4 - 5 * X ^ 2 + 5 : ℤ[X]).natDegree = 4 := by compute_degree!
  have hdeg : (X ^ 4 - 5 * X ^ 2 + 5 : ℤ[X]).degree = 4 := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    rfl
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(5 : ℤ)}) ?_ ?_ ?_ ?_ ?_
    hm.isPrimitive
  · exact (Ideal.span_singleton_prime (by norm_num)).2
      (Nat.prime_iff_prime_int.1 Nat.prime_five)
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [coeff_X_pow]
  · rw [hdeg]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [coeff_X_pow]

/-- The polynomial `X⁴ - 5X² + 5` is irreducible over `ℚ`. -/
theorem irreducible_quartic : Irreducible (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]) := by
  have hm : (X ^ 4 - 5 * X ^ 2 + 5 : ℤ[X]).Monic := by monicity!
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).1
    irreducible_quartic_int
  simpa using h

variable {K : Type*} [Field K] [CharZero K]

/-- The value of `X⁴ - 5X² + 5` at an element of a field of characteristic zero. -/
theorem aeval_quartic (c : K) :
    aeval c (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]) = c ^ 4 - 5 * c ^ 2 + 5 := by
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]

/-- A root of `X⁴ - 5X² + 5` in a field of characteristic zero is not totally positive: the
polynomial is irreducible and even, so the negative of a complex root is a complex root. -/
theorem not_isTotallyPositive_of_quartic {r : K} (h : r ^ 4 - 5 * r ^ 2 + 5 = 0) :
    ¬ IsTotallyPositiveB r := by
  intro hr
  have hm : (X ^ 4 - 5 * X ^ 2 + 5 : ℚ[X]).Monic := by monicity!
  have hmin : minpoly ℚ r = X ^ 4 - 5 * X ^ 2 + 5 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_quartic
      ((aeval_quartic r).trans h) hm).symm
  have hint : IsIntegral ℚ r := ⟨_, hm, (aeval_quartic r).trans h⟩
  obtain ⟨z, hz⟩ := Complex.exists_root (f := (minpoly ℚ r).map (algebraMap ℚ ℂ))
    (by rw [degree_map]; exact minpoly.degree_pos hint)
  have h1 : aeval z (minpoly ℚ r) = 0 := by
    rwa [IsRoot, eval_map_algebraMap] at hz
  have h1' : z ^ 4 - 5 * z ^ 2 + 5 = 0 := by
    rw [hmin, aeval_quartic] at h1
    exact h1
  have h2 : aeval (-z) (minpoly ℚ r) = 0 := by
    rw [hmin, aeval_quartic]
    linear_combination h1'
  obtain ⟨s, hs, e1⟩ := hr z h1
  obtain ⟨t, ht, e2⟩ := hr (-z) h2
  have h3 : ((s + t : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, ← e1, ← e2, add_neg_cancel]
  have h4 : s + t = 0 := by exact_mod_cast h3
  linarith

/-- If `x² - 5x + 5 = 0` in a field of characteristic zero, as for `x = 2 + φ` with `φ` the
golden ratio, then `x a² ≠ b²` for all totally positive `a` and `b`: the quotient `b / a` would
be a totally positive square root of `x`. -/
theorem mul_sq_ne_sq_of_quadratic {x a b : K} (hx : x ^ 2 - 5 * x + 5 = 0)
    (ha : IsTotallyPositiveB a) (hb : IsTotallyPositiveB b) : x * a ^ 2 ≠ b ^ 2 := by
  intro h
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨s, hs, e⟩ := ha 0 (by rw [minpoly.zero]; simp)
    have : s = 0 := by exact_mod_cast e.symm
    linarith
  have hr : IsTotallyPositiveB (b * a⁻¹) :=
    forall_root_mul (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
      (fun _ ⟨r, hr, e⟩ _ ⟨s, hs, e'⟩ =>
        ⟨r * s, mul_pos hr hs, by rw [e, e', Complex.ofReal_mul]⟩) hb
      (forall_root_inv (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
        (fun c ⟨r, hr, e⟩ =>
          show ∃ s : ℝ, 0 < s ∧ c⁻¹ = s from ⟨r⁻¹, inv_pos.2 hr, by rw [e, Complex.ofReal_inv]⟩)
        ha)
  have hr2 : (b * a⁻¹) ^ 2 = x := by
    rw [mul_pow, ← h, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha0), mul_one]
  refine not_isTotallyPositive_of_quartic (r := b * a⁻¹) ?_ hr
  rw [show (b * a⁻¹) ^ 4 = ((b * a⁻¹) ^ 2) ^ 2 by ring, hr2]
  exact hx

end MinpolyRoots
