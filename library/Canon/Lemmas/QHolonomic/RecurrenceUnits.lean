/-
The recurrence polynomial is unique up to a sign and a power of the variable.
-/
import Canon.Lemmas.QHolonomic.IntegralRecurrence

/-!
# Uniqueness of the recurrence polynomial

The recurrence polynomials of a function with coefficients in `ℤ[t, t⁻¹][M]` are the multiples of
one of them by the units `±t ^ a`.

## Main results

* `QHolonomic.IsIntegralRecurrencePolynomial.iff_eq_or_eq_neg`
-/

open Polynomial
open LaurentPolynomial (T)
open scoped LaurentPolynomial

namespace QHolonomic

/-- **The recurrence polynomial is determined up to a sign and a power of `t`**: if `ℤ[t, t⁻¹]`
embeds into `R` and `α` is a recurrence polynomial of `f`, then the recurrence polynomials of `f`
are the polynomials `t ^ a α` and `-t ^ a α`. -/
theorem IsIntegralRecurrencePolynomial.iff_eq_or_eq_neg {R : Type*} [CommRing R] [IsDomain R]
    {t : Rˣ} (ht : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom R) t))
    {f : ℤ → R} {α : ℤ[T;T⁻¹][X][X]} (hα : IsIntegralRecurrencePolynomial t f α)
    (β : ℤ[T;T⁻¹][X][X]) : IsIntegralRecurrencePolynomial t f β ↔
      ∃ a : ℤ, β = C (C (T a)) * α ∨ β = -(C (C (T a)) * α) := by
  have hn (a : ℤ) : C (C (-T a)) * α = -(C (C (T a)) * α) := by rw [map_neg, map_neg]; ring
  constructor
  · intro hβ
    obtain ⟨u, rfl⟩ := hα.exists_unit_mul ht hβ
    obtain ⟨a, ha | ha⟩ := int_laurent_unit_eq u
    · exact ⟨a, .inl (by rw [ha])⟩
    · exact ⟨a, .inr (by rw [ha, hn])⟩
  · rintro ⟨a, rfl | rfl⟩
    · exact hα.unit_mul (LaurentPolynomial.isUnit_T a).unit
    · rw [← hn]
      exact hα.unit_mul (LaurentPolynomial.isUnit_T (R := ℤ) a).neg.unit

end QHolonomic
