import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Convergence of the expansion at `T = e^{c h}`

The expansion of a Laurent polynomial at `T = e^{c h}` is a power series in `h` that converges at
every complex number `h₀`, and its sum is the value of the polynomial at `T = e^{c h₀}`.

## Main statements

* `PowerSeries.hasSum_coeff_expUnit`: the series `e^{r h}` sums to `exp (r h₀)` at `h₀`.
* `LaurentPolynomial.hasSum_coeff_expExpansion`,
  `LaurentPolynomial.tendsto_sum_coeff_expExpansion`: the expansion of an integer Laurent
  polynomial at `T = e^{c h}` sums at `h₀` to its value at `T = exp (c h₀)`.
* `LaurentPolynomial.hasSum_coeff_eval₂_expUnit`,
  `LaurentPolynomial.tendsto_sum_coeff_eval₂_expUnit`: the same for complex Laurent polynomials
  expanded at `T = e^h` in the complex power series.
-/

namespace PowerSeries

/-- The exponential series `e^{r h}` converges at every complex number `h₀`, with sum
`exp (r h₀)`. -/
theorem hasSum_coeff_expUnit (r : ℚ) (h₀ : ℂ) :
    HasSum (fun k : ℕ => ((coeff k ((expUnitB r : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) : ℚ) : ℂ) *
      h₀ ^ k) (Complex.exp (r * h₀)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * h₀)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun k => ?_
  rw [coeff_coe_expUnit]
  push_cast
  rw [mul_pow]
  ring

end PowerSeries

namespace LaurentPolynomial

open PowerSeries

/-- The expansion of an integer Laurent polynomial at `T = e^{c h}` converges at every complex
`h₀`, and its sum is the value of the polynomial at `T = exp (c h₀)`. -/
theorem hasSum_coeff_expExpansion (c : ℚ) (f : ℤ[T;T⁻¹]) (h₀ : ℂ) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp (c * h₀)) :
    HasSum (fun k : ℕ => ((PowerSeries.coeff k (expExpansion c f) : ℚ) : ℂ) * h₀ ^ k)
      (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x)]
    refine (hp.add hq).congr_fun fun k => ?_
    rw [map_add, map_add]
    push_cast
    ring
  | C_mul_T m a =>
    have h1 : ((a : ℤ) : PowerSeries ℚ) = PowerSeries.C (a : ℚ) := by simp
    have h2 : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (C a * T m) =
        (a : ℂ) * Complex.exp (((m * c : ℚ) : ℂ) * h₀) := by
      rw [map_mul, eval₂_C, eval₂_T, eq_intCast, Units.val_zpow_eq_zpow_val, hx,
        ← Complex.exp_int_mul]
      push_cast
      ring_nf
    rw [h2]
    refine ((PowerSeries.hasSum_coeff_expUnit (m * c) h₀).mul_left (a : ℂ)).congr_fun fun k => ?_
    rw [expExpansion_C_mul_T_eq, h1, PowerSeries.coeff_C_mul]
    push_cast
    ring

/-- The expansion of an integer Laurent polynomial at `T = e ^ (c h)` converges at every
complex `h₀` to the value of the polynomial at `T = e ^ (c h₀)`. -/
theorem tendsto_sum_coeff_expExpansion (c : ℚ) (f : ℤ[T;T⁻¹]) (h₀ : ℂ) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp (c * h₀)) :
    Filter.Tendsto
      (fun n => ∑ k ∈ Finset.range (n + 1),
        ((PowerSeries.coeff k (expExpansion c f) : ℚ) : ℂ) * h₀ ^ k)
      Filter.atTop (nhds (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x f)) :=
  (hasSum_coeff_expExpansion c f h₀ x hx).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- The coefficients of the `m`-th power of the unit `e^h` of the complex power series are those
of the rational series `e^{m h}`. -/
theorem coeff_map_expUnit_zpow (m : ℤ) (k : ℕ) :
    PowerSeries.coeff k (((Units.map ((PowerSeries.map (algebraMap ℚ ℂ) :
        PowerSeries ℚ →+* PowerSeries ℂ) : PowerSeries ℚ →* PowerSeries ℂ)
          (PowerSeries.expUnitB 1) ^ m : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) =
      ((PowerSeries.coeff k ((expUnitB (m : ℚ) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) : ℚ) : ℂ) := by
  rw [← map_zpow, expUnit_zpow, mul_one]
  simp

/-- The expansion of a complex Laurent polynomial at `T = e^h` in the complex power series
converges at every complex `h₀`, and its sum is the value of the polynomial at `T = exp h₀`. -/
theorem hasSum_coeff_eval₂_expUnit (f : ℂ[T;T⁻¹]) (h₀ : ℂ) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp h₀) :
    HasSum (fun k : ℕ =>
        PowerSeries.coeff k (LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
          (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
            PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1)) f) * h₀ ^ k)
      (LaurentPolynomial.eval₂ (RingHom.id ℂ) x f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (LaurentPolynomial.eval₂ (RingHom.id ℂ) x)]
    refine (hp.add hq).congr_fun fun k => ?_
    rw [map_add, map_add]
    ring
  | C_mul_T m a =>
    have h2 : LaurentPolynomial.eval₂ (RingHom.id ℂ) x (C a * T m) =
        a * Complex.exp (((m : ℚ) : ℂ) * h₀) := by
      rw [map_mul, eval₂_C, eval₂_T, Units.val_zpow_eq_zpow_val, hx, ← Complex.exp_int_mul]
      simp
    rw [h2]
    refine ((PowerSeries.hasSum_coeff_expUnit m h₀).mul_left a).congr_fun fun k => ?_
    rw [map_mul, eval₂_C, eval₂_T, PowerSeries.coeff_C_mul, coeff_map_expUnit_zpow]
    ring

/-- The same for complex Laurent polynomials, expanded at `T = e ^ h` in the complex power
series. -/
theorem tendsto_sum_coeff_eval₂_expUnit (f : ℂ[T;T⁻¹]) (h₀ : ℂ) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp h₀) :
    Filter.Tendsto
      (fun n => ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (LaurentPolynomial.eval₂ (PowerSeries.C : ℂ →+* PowerSeries ℂ)
          (Units.map ((PowerSeries.map (algebraMap ℚ ℂ) : PowerSeries ℚ →+* PowerSeries ℂ) :
            PowerSeries ℚ →* PowerSeries ℂ) (PowerSeries.expUnitB 1)) f) * h₀ ^ k)
      Filter.atTop (nhds (LaurentPolynomial.eval₂ (RingHom.id ℂ) x f)) :=
  (hasSum_coeff_eval₂_expUnit f h₀ x hx).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

end LaurentPolynomial
