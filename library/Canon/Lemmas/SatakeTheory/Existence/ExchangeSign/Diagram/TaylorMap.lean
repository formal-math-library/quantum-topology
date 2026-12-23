import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The Taylor map of a derivation

A derivation of a field of characteristic zero moves its elements to power series, their Taylor
series.  An element with derivative one is moved by the variable.

## Main definitions

* `SatakeTheory.taylorMap`: the Taylor map.

## Main results

* `SatakeTheory.taylorMap_of_eq_one`: elements with derivative one.
-/

noncomputable section

open PowerSeries

namespace SatakeTheory

variable {k L : Type*} [CommRing k] [Field L] [Algebra k L] (D : Derivation k L L)

/-- The Taylor series of an element along a derivation. -/
def taylorSeries (a : L) : L⟦X⟧ :=
  .mk fun n => D^[n] a / n.factorial

theorem constantCoeff_taylorSeries (a : L) : constantCoeff (taylorSeries D a) = a := by
  rw [← coeff_zero_eq_constantCoeff_apply, taylorSeries, coeff_mk]
  simp

theorem taylorSeries_add (a b : L) :
    taylorSeries D (a + b) = taylorSeries D a + taylorSeries D b := by
  ext n
  rw [map_add, taylorSeries, taylorSeries, taylorSeries, coeff_mk, coeff_mk, coeff_mk,
    iterate_map_add, add_div]

theorem taylorSeries_algebraMap (c : k) :
    taylorSeries D (algebraMap k L c) = algebraMap k L⟦X⟧ c := by
  ext n
  rw [PowerSeries.algebraMap_apply]
  cases n with
  | zero => simp [constantCoeff_taylorSeries]
  | succ n =>
    rw [taylorSeries, coeff_mk, Function.iterate_succ_apply, D.map_algebraMap, iterate_map_zero]
    simp

variable [CharZero L]

/-- Taylor series are differentiated by the derivation. -/
theorem derivative_taylorSeries (a : L) : d⁄dX L (taylorSeries D a) = taylorSeries D (D a) := by
  ext n
  rw [coeff_derivative, taylorSeries, taylorSeries, coeff_mk, coeff_mk, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have : (n + 1 : L) ≠ 0 := n.cast_add_one_ne_zero
  field_simp

theorem taylorSeries_mul (a b : L) :
    taylorSeries D (a * b) = taylorSeries D a * taylorSeries D b := by
  ext n
  induction n generalizing a b with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_taylorSeries]
  | succ n ih =>
    refine mul_right_cancel₀ (n.cast_add_one_ne_zero : (n + 1 : L) ≠ 0) ?_
    rw [← coeff_derivative, ← coeff_derivative, derivative_taylorSeries, Derivation.leibniz,
      Derivation.leibniz, derivative_taylorSeries, derivative_taylorSeries, taylorSeries_add,
      map_add, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ih, ih]

/-- **The Taylor map of a derivation.** -/
def taylorMap : L →ₐ[k] L⟦X⟧ where
  toFun := taylorSeries D
  map_one' := by
    have := taylorSeries_algebraMap D 1
    rwa [map_one, map_one] at this
  map_mul' := taylorSeries_mul D
  map_zero' := by
    have := taylorSeries_algebraMap D 0
    rwa [map_zero, map_zero] at this
  map_add' := taylorSeries_add D
  commutes' := taylorSeries_algebraMap D

theorem constantCoeff_taylorMap (a : L) : constantCoeff (taylorMap D a) = a :=
  constantCoeff_taylorSeries D a

/-- An element with derivative one is moved by the variable. -/
theorem taylorMap_of_eq_one {t : L} (ht : D t = 1) : taylorMap D t = C t + X := by
  ext n
  change coeff n (taylorSeries D t) = _
  rw [taylorSeries, coeff_mk, map_add, coeff_C, coeff_X]
  match n with
  | 0 => simp
  | 1 => simp [ht]
  | n + 2 =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, D.map_one_eq_zero,
      iterate_map_zero]
    simp

end SatakeTheory
