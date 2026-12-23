import Canon.NumberTheory.ModularForms.BoundedDenominators
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ModularForms.QExpansion

open UpperHalfPlane

namespace PowerSeries.HasBoundedDenominators

/-- `1 / 2` is not an algebraic integer: `ℤ` is integrally closed in `ℚ`. -/
theorem not_isIntegral_half : ¬ IsIntegral ℤ (1 / 2 : ℚ) := by
  intro h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [eq_intCast] at hz
  have h2 : ((2 * z : ℤ) : ℚ) = 1 := by push_cast; rw [hz]; norm_num
  have h3 : 2 * z = 1 := by exact_mod_cast h2
  omega

/-- Mathlib's cusp function of the constant function `1` is the constant `1`. -/
theorem cuspFunction_one (h : ℝ) : cuspFunction h (1 : ℍ → ℂ) = 1 := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [cuspFunction, Function.Periodic.cuspFunction] using! tendsto_const_nhds.limUnder_eq
  · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero h _ hq]

/-- `∑ qⁿ / 2` over `ℚ` has bounded denominators (`N = 2`), although no coefficient is an
algebraic integer. -/
theorem mk_half : (PowerSeries.mk fun _ : ℕ => (1 / 2 : ℚ)).HasBoundedDenominators := by
  refine ⟨2, two_pos, fun n => ?_⟩
  have h : ((2 : ℕ) : ℚ) * (1 / 2) = 1 := by norm_num
  rw [coeff_mk, h]
  exact isIntegral_one

/-- `∑ qⁿ / (n + 1)` over `ℚ` (that is, `−log(1 − q) / q`) does NOT have bounded denominators:
every coefficient has a denominator, but no single `N ≥ 1` clears them all (at `n = 2N − 1` the
cleared coefficient is `1 / 2`). -/
theorem not_mk_inv_succ :
    ¬ (PowerSeries.mk fun n : ℕ => ((n : ℚ) + 1)⁻¹).HasBoundedDenominators := by
  rintro ⟨N, hN, h⟩
  have hn := h (2 * N - 1)
  have hval : ((N : ℕ) : ℚ) * (((2 * N - 1 : ℕ) : ℚ) + 1)⁻¹ = 1 / 2 := by
    have hsucc : ((2 * N - 1 : ℕ) : ℚ) + 1 = 2 * N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hsucc]
    field_simp
  rw [coeff_mk, hval] at hn
  exact not_isIntegral_half hn

/-- The constant series `√2` over `ℝ` has bounded denominators with `N = 1`: `√2` is an algebraic
integer (a root of `X² − 2`), though no integer multiple of it is a rational integer. -/
theorem C_sqrt_two : (C (Real.sqrt 2) : PowerSeries ℝ).HasBoundedDenominators := by
  refine ⟨1, one_pos, fun n => ?_⟩
  rw [coeff_C, Nat.cast_one, one_mul]
  split_ifs
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 two_ne_zero, ?_⟩
    simp [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  · exact isIntegral_zero

/-- Agreement with Mathlib's `qExpansion`: the `q`-expansion (of any width `h`) of the constant
modular function `1 / 2` on `ℍ` has bounded denominators, with `N = 2`. -/
theorem qExpansion_half (h : ℝ) :
    (qExpansion h ((1 / 2 : ℂ) • (1 : ℍ → ℂ))).HasBoundedDenominators := by
  have han : AnalyticAt ℂ (cuspFunction h (1 : ℍ → ℂ)) 0 := by
    rw [cuspFunction_one]
    exact analyticAt_const
  rw [qExpansion_smul han, qExpansion_one]
  refine ⟨2, two_pos, fun n => ?_⟩
  rw [map_smul, coeff_one, smul_eq_mul]
  split_ifs
  · have h2 : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * 1) = 1 := by norm_num
    rw [h2]
    exact isIntegral_one
  · rw [mul_zero, mul_zero]
    exact isIntegral_zero

/-- Degenerate case: the zero series over any commutative ring has bounded denominators
(`N = 1`). -/
theorem zero {A : Type*} [CommRing A] : (0 : A⟦X⟧).HasBoundedDenominators :=
  ⟨1, one_pos, fun n => by rw [map_zero, mul_zero]; exact isIntegral_zero⟩

/-- Degenerate case: over a ring of prime characteristic `p` every series has bounded
denominators, with `N = p` (which is `0` in `A`). Denominators are a characteristic-zero notion,
as the module docstring says. -/
theorem of_charP {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p] (f : A⟦X⟧) :
    f.HasBoundedDenominators :=
  ⟨p, hp.out.pos, fun n => by rw [CharP.cast_eq_zero, zero_mul]; exact isIntegral_zero⟩

end PowerSeries.HasBoundedDenominators

