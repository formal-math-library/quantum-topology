import Canon.ColoredJones.KnotFunction
import Canon.QHolonomic.MEssentialEquality
import Canon.QHolonomic.RecurrencePolynomial
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.QHolonomic.FigureEightDegree
import Canon.Lemmas.QHolonomic.FigureEightRecurrence
import Canon.Lemmas.QHolonomic.InhomogeneousOrderTwo
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The recurrence polynomial of the coloured Jones function of the figure-eight knot

The coloured Jones function of the figure-eight knot, computed from the braid word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, is Habiro's sum `QHolonomic.figureEightSeq`
(`ColoredJones.wordFunction_figureEight`). It satisfies an inhomogeneous
recurrence of order two (`QHolonomic.figureEightSeq_recurrence`) and is not a rational function of
`t ^ (2 * n)` (`QHolonomic.figureEightSeq_not_rational`); since the discriminant of the
recurrence at `t = -1` is not a square, its recurrence polynomial has degree three in `L`
(`QHolonomic.exists_isRecurrencePolynomial_of_inhomogeneous`), and at `t = -1` it is, up to a
factor in `M`, the polynomial `(L - 1) (M⁴ L² - (M⁸ - M⁶ - 2 M⁴ - M² + 1) L + M⁴)`.

## Main results

* `QHolonomic.not_isSquare_figureEight_discriminant`: the discriminant is not a square.
* `QHolonomic.exists_isRecurrencePolynomial_figureEight`: the recurrence polynomial.
-/

open scoped LaurentPolynomial

open Polynomial

namespace QHolonomic

/-- A complex polynomial with a simple root is not a square. -/
theorem not_isSquare_of_simple_root {D : ℂ[X]} {ω : ℂ} (h0 : D.eval ω = 0)
    (h1 : (derivative D).eval ω ≠ 0) : ¬ IsSquare D := by
  rintro ⟨s, rfl⟩
  apply h1
  have hs : s.eval ω = 0 := by simpa using h0
  simp [derivative_mul, hs]

/-- The discriminant of the quadratic factor of the recurrence of the figure-eight knot at
`t = -1` is not a square: it has a simple root at a primitive cube root of unity. -/
theorem not_isSquare_figureEight_discriminant :
    ¬ IsSquare (((X ^ 2 - 1) * (X ^ 4 - 1) * (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1)) ^ 2 -
      4 * ((X ^ 2 - 1) * (X ^ 4 - 1) * X ^ 4) * ((X ^ 2 - 1) * (X ^ 4 - 1) * X ^ 4) : ℂ[X]) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-3 : ℂ)
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 :=
    ⟨(-1 + z) / 2, by linear_combination (-1 / 4 : ℂ) * hz⟩
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hne1 : ω - 1 ≠ 0 := by
    intro h
    have : (3 : ℂ) = 0 := by linear_combination hω - (ω + 2) * h
    norm_num at this
  have hne0 : ω ≠ 0 := by
    rintro h
    rw [h] at hω
    norm_num at hω
  have hD : (((X ^ 2 - 1) * (X ^ 4 - 1) * (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1)) ^ 2 -
      4 * ((X ^ 2 - 1) * (X ^ 4 - 1) * X ^ 4) * ((X ^ 2 - 1) * (X ^ 4 - 1) * X ^ 4) : ℂ[X]) =
      (X ^ 2 + X + 1) * ((X ^ 2 - 1) ^ 3 * (X ^ 4 - 1) ^ 2 *
        (X ^ 8 - X ^ 6 - 4 * X ^ 4 - X ^ 2 + 1) * (X - 1) * (X ^ 3 + 1)) := by
    ring
  have hQ : (X ^ 2 + X + 1 : ℂ[X]).eval ω = 0 := by simpa using hω
  rw [hD]
  have e1 : ω ^ 2 - 1 ≠ 0 := by
    intro h
    apply hne1
    linear_combination h3 - ω * h
  have e4 : ω ^ 8 - ω ^ 6 - 4 * ω ^ 4 - ω ^ 2 + 1 = -4 * ω := by
    linear_combination (ω ^ 5 - ω ^ 3 - 4 * ω + ω ^ 2 - 1) * h3
  have hG : ((X ^ 2 - 1) ^ 3 * (X ^ 4 - 1) ^ 2 * (X ^ 8 - X ^ 6 - 4 * X ^ 4 - X ^ 2 + 1) *
      (X - 1) * (X ^ 3 + 1) : ℂ[X]).eval ω ≠ 0 := by
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, eval_add]
    rw [e4, show ω ^ 4 - 1 = ω - 1 by linear_combination ω * h3, h3]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ e1)
      (pow_ne_zero _ hne1)) (mul_ne_zero (by norm_num) hne0)) hne1) (by norm_num)
  generalize ((X ^ 2 - 1) ^ 3 * (X ^ 4 - 1) ^ 2 * (X ^ 8 - X ^ 6 - 4 * X ^ 4 - X ^ 2 + 1) *
      (X - 1) * (X ^ 3 + 1) : ℂ[X]) = G at hG ⊢
  refine not_isSquare_of_simple_root (ω := ω) (by rw [eval_mul, hQ, zero_mul]) ?_
  rw [derivative_mul, eval_add, eval_mul, eval_mul, hQ, zero_mul, add_zero]
  refine mul_ne_zero ?_ hG
  simp only [derivative_add, derivative_X_pow, derivative_X, derivative_one, eval_add, eval_mul,
    eval_pow, eval_X, eval_one, eval_C, Nat.cast_ofNat, add_zero]
  intro h
  have : (3 : ℂ) = 0 := by linear_combination 4 * hω - (2 * ω + 1) * h
  norm_num at this

/-- The coloured Jones function of the figure-eight knot, computed from the braid word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, has a recurrence polynomial whose specialisation at `t = -1` is, up to a
factor in `M`, the polynomial `(L - 1) (M⁴ L² - (M⁸ - M⁶ - 2 M⁴ - M² + 1) L + M⁴)`. -/
theorem exists_isRecurrencePolynomial_figureEight (t : ℂ[T;T⁻¹]ˣ)
    (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    ∃ β : ℂ[T;T⁻¹][X][X],
      IsRecurrencePolynomial t
        (ColoredJones.wordFunction ℂ 3 [(0, true), (1, false), (0, true), (1, false)]) β ∧
      IsMEssentiallyEqual (β.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1))))
        ((X - 1) * (C (X ^ 4) * X ^ 2 - C (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1) * X +
          C (X ^ 4))) := by
  rw [ColoredJones.wordFunction_figureEight t ht]
  obtain ⟨u, hu⟩ : ∃ u : ℂ[T;T⁻¹], (t : ℂ[T;T⁻¹]) = u := ⟨_, rfl⟩
  have hφ : (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1) : ℂ[T;T⁻¹] →+* ℂ) u = -1 := by
    rw [← hu, ht, LaurentPolynomial.eval₂_T]
    simp
  have he : u ^ 4 - 1 ≠ 0 := by
    intro h
    have h1 : t ^ (4 : ℤ) = 1 := by
      apply Units.ext
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one, hu]
      exact sub_eq_zero.mp h
    have := laurent_zpow_eq_one t ht h1
    omega
  have hX2 : (X ^ 2 - 1 : ℂ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  have hX4 : (X ^ 4 - 1 : ℂ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 0) h
  have hm₂ : ((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 12) * X ^ 4 * (C (u ^ 4) * X ^ 4 - 1)).map
      (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) = (X ^ 2 - 1) * (X ^ 4 - 1) * X ^ 4 := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, map_pow, hφ]
    norm_num
    ring
  have hm₁ : (-((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 2) *
      ((C (u ^ 4) * X ^ 4 - 1) * (C (u ^ 8) * X ^ 4 - 1) * (C (u ^ 12) * X ^ 4 - 1) -
        C (u ^ 4) * X ^ 2 * (C (u ^ 16) * X ^ 8 - 1)))).map
      (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) =
      -((X ^ 2 - 1) * (X ^ 4 - 1) * (X ^ 8 - X ^ 6 - 2 * X ^ 4 - X ^ 2 + 1)) := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_pow, hφ]
    norm_num
    ring
  have hm₀ : ((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 8) * X ^ 4 * (C (u ^ 12) * X ^ 4 - 1)).map
      (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) = (X ^ 2 - 1) * (X ^ 4 - 1) * X ^ 4 := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, map_pow, hφ]
    norm_num
    ring
  have hm : (C (u ^ 6) * X * (C (u ^ 4) * X ^ 4 - 1) * (C (u ^ 8) * X ^ 4 - 1) *
      (C (u ^ 12) * X ^ 4 - 1)).map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1)) =
      X * (X ^ 4 - 1) ^ 3 := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_one, map_pow, hφ]
    norm_num
    ring
  obtain ⟨β, hβ, a, c, ha, hc, hac⟩ := exists_isRecurrencePolynomial_of_inhomogeneous t ht
    (figureEightSeq t)
    ((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 8) * X ^ 4 * (C (u ^ 12) * X ^ 4 - 1))
    (-((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 2) *
      ((C (u ^ 4) * X ^ 4 - 1) * (C (u ^ 8) * X ^ 4 - 1) * (C (u ^ 12) * X ^ 4 - 1) -
        C (u ^ 4) * X ^ 2 * (C (u ^ 16) * X ^ 8 - 1))))
    ((C (u ^ 4) * X ^ 2 - 1) * C (u ^ 12) * X ^ 4 * (C (u ^ 4) * X ^ 4 - 1))
    (C (u ^ 6) * X * (C (u ^ 4) * X ^ 4 - 1) * (C (u ^ 8) * X ^ 4 - 1) * (C (u ^ 12) * X ^ 4 - 1))
    (u ^ 4 - 1) he
    (fun n => by
      have h := figureEightSeq_recurrence t n
      rw [hu] at h
      simp only [eval_mul, eval_sub, eval_neg, eval_pow, eval_C, eval_X, eval_one]
      exact h)
    (by rw [hm]; exact mul_ne_zero X_ne_zero (pow_ne_zero _ hX4))
    (by rw [hm₂]; exact mul_ne_zero (mul_ne_zero hX2 hX4) (pow_ne_zero _ X_ne_zero))
    (by
      rw [hm₂, hm₁, hm₀, neg_sq]
      exact not_isSquare_figureEight_discriminant)
    (figureEightSeq_not_rational t ht)
  rw [hm₂, hm₁, hm₀] at hac
  refine ⟨β, hβ, a, c * ((X ^ 2 - 1) * (X ^ 4 - 1)), ha,
    mul_ne_zero hc (mul_ne_zero hX2 hX4), ?_⟩
  rw [hac]
  simp only [map_mul, map_neg, map_sub, map_pow, map_one, map_add, map_ofNat]
  ring

end QHolonomic
