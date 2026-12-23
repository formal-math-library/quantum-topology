/-
Laurent series with integer coefficients and the specialisation of Laurent polynomials.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Laurent series with integer coefficients

Facts on the ring `ℤ((q))` of Laurent series with integer coefficients, used for the highest
weight representations over it: the series `q + 1` is a unit, the integer `2` is not, the
coefficients of an integer multiple of a power of `q`, and the value of the specialisation
`ℤ[q, q⁻¹] → B`, `q ↦ ζ`, at the value of a Laurent polynomial.

## Main results

* `QuantumGroup.isUnit_laurentSeries_single_add_one`: `q + 1` is a unit of `ℤ((q))`.
* `QuantumGroup.two_mul_laurentSeries_ne_one`: `2` has no inverse in `ℤ((q))`.
* `QuantumGroup.coeff_intCast_mul_single`: the coefficients of `a q ^ m`.
* `QuantumGroup.RestrictedUq.specializationHom_eq`: the specialisation at `ζ` sends `f(q)` to
  `f(ζ)`.
-/

namespace QuantumGroup

/-- The series `q + 1` is a unit of `ℤ((q))`: its inverse is the alternating geometric
series. -/
theorem isUnit_laurentSeries_single_add_one :
    IsUnit (HahnSeries.single 1 1 + 1 : LaurentSeries ℤ) := by
  have h : IsUnit (PowerSeries.X + 1 : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have h2 := h.map (HahnSeries.ofPowerSeries ℤ ℤ)
  rwa [map_add, map_one, HahnSeries.ofPowerSeries_X] at h2

/-- The integer `2` has no inverse in `ℤ((q))`. -/
theorem two_mul_laurentSeries_ne_one (y : LaurentSeries ℤ) : 2 * y ≠ 1 := by
  intro h
  have h0 := congrArg (fun s : LaurentSeries ℤ => s.coeff 0) h
  have h2 : (2 * y : LaurentSeries ℤ) = (2 : ℕ) • y := by rw [nsmul_eq_mul]; norm_num
  rw [h2] at h0
  simp only [HahnSeries.coeff_nsmul, HahnSeries.coeff_one] at h0
  simp at h0
  omega

/-- The series `a q ^ m`, for integers `a` and `m`, has the coefficient `a` at `m` and `0`
elsewhere. -/
theorem coeff_intCast_mul_single (a m n : ℤ) :
    ((a : LaurentSeries ℤ) * HahnSeries.single m 1).coeff n = if n = m then a else 0 := by
  have h : (a : LaurentSeries ℤ) = HahnSeries.single 0 a := by
    rw [← HahnSeries.C_apply, ← Int.cast_id (n := a), map_intCast]
    simp
  rw [h, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single]
  split_ifs <;> rfl

/-- The specialisation `ℤ[q, q⁻¹] → B` at a unit `ζ` sends the value `f(q)` of a Laurent
polynomial `f` to its value `f(ζ)`. -/
theorem RestrictedUq.specializationHom_eq (B : Type*) [CommRing B] (ζ : Bˣ)
    (a : laurentSubalgebra ℤ ℚ) (f : LaurentPolynomial ℤ)
    (h : laurentAEval (genericParameter ℚ) f = (a : RatFunc ℚ)) :
    RestrictedUq.specializationHom B ζ a = laurentAEval ζ f :=
  adjoinUnitEval_eq _ _ ζ a f h

end QuantumGroup
