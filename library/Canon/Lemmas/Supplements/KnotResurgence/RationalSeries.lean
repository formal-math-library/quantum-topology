/-
Laurent series with rational coefficients.
-/
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent series with rational coefficients

A Laurent series with rational coefficients that is a complex combination of such series is a
rational combination of them.

## Main results

* `Supplements.extend`: the extension of the coefficients from `ℚ` to `ℂ`.
* `Supplements.mem_span_of_extend_eq_sum`
-/

noncomputable section

namespace Supplements

/-- The extension of the coefficients of Laurent series from `ℚ` to `ℂ`. -/
def extend : LaurentSeries ℚ →ₐ[ℚ] LaurentSeries ℂ :=
  RingHom.toRatAlgHom
    { toFun x := x.map (algebraMap ℚ ℂ)
      map_one' := HahnSeries.map_one (algebraMap ℚ ℂ).toMonoidWithZeroHom
      map_mul' _ _ := HahnSeries.map_mul (algebraMap ℚ ℂ : ℚ →ₙ+* ℂ)
      map_zero' := HahnSeries.map_zero (algebraMap ℚ ℂ : ZeroHom ℚ ℂ)
      map_add' _ _ := HahnSeries.map_add (algebraMap ℚ ℂ : ℚ →+ ℂ) }

theorem coeff_extend (x : LaurentSeries ℚ) (n : ℤ) : (extend x).coeff n = x.coeff n := rfl

theorem extend_injective : Function.Injective extend := RingHom.injective extend.toRingHom

/-- The powers of `q`. -/
theorem extend_single (n : ℤ) : extend (HahnSeries.single n 1) = HahnSeries.single n 1 := by
  ext m
  rw [coeff_extend, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- Multiples by rational numbers. -/
theorem extend_smul (r : ℚ) (x : LaurentSeries ℚ) :
    extend (r • x) = HahnSeries.C (r : ℂ) * extend x := by
  ext n
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, coeff_extend, coeff_extend,
    HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, Rat.cast_mul]

/-- **Descent of linear relations**: a series with rational coefficients that is a complex
combination of such series is a rational combination of them. -/
theorem mem_span_of_extend_eq_sum {κ : Type*} {x : LaurentSeries ℚ} {v : κ → LaurentSeries ℚ}
    {c : κ → ℂ} {s : Finset κ} (h : extend x = ∑ i ∈ s, c i • extend (v i)) :
    x ∈ Submodule.span ℚ (v '' s) := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have hx : x = ∑ i ∈ s, f (c i) • v i := by
    ext n
    have h₁ := congrArg (fun y : LaurentSeries ℂ => f (y.coeff n)) h
    have h₂ : f (x.coeff n : ℂ) = x.coeff n := LinearMap.congr_fun hf (x.coeff n)
    simp only [coeff_extend, h₂] at h₁
    simp only [h₁, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_extend, map_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (c i), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

end Supplements

end
