/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.Lemmas.SkeinStructure.PlaneGerm.Colength

/-!
# Taylor series in `x`

The Taylor series of an element of `ℂ{x}` determines it, takes `x` to `X` and a constant to a
constant; an element without constant term is a multiple of `x`.

## Main results

* `SkeinStructure.PlaneCurve.xExpansion_injective`: the Taylor series determines the element.
* `SkeinStructure.PlaneCurve.exists_eq_xVar_mul`: division by `x`.
-/

open SkeinStructure.PlaneGerm

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The coefficients of the Taylor series are the coefficients in `x`. -/
theorem coeff_xExpansion (a : xSeries) (m : ℕ) :
    PowerSeries.coeff m (xExpansion a) = MvPowerSeries.coeff (Finsupp.single 0 m) a.1.1 :=
  PowerSeries.coeff_mk m fun k => MvPowerSeries.coeff (Finsupp.single 0 k) a.1.1

/-- The coefficients of the Taylor series of a product with `x`. -/
theorem coeff_succ_xExpansion_xVar_mul (a : xSeries) (m : ℕ) :
    PowerSeries.coeff (m + 1) (xExpansion (xVar * a)) = PowerSeries.coeff m (xExpansion a) := by
  rw [coeff_xExpansion, coeff_xExpansion, ← pow_one xVar, coeff_xVar_pow_mul,
    if_pos (by omega), Nat.add_sub_cancel]

/-- The variable `x` has the Taylor series `X`. -/
theorem xExpansion_xVar : xExpansion xVar = PowerSeries.X := by
  refine PowerSeries.ext fun m => ?_
  classical
  rw [coeff_xExpansion, PowerSeries.coeff_X]
  simp [xVar, _root_.PlaneCurve.X, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]

/-- A constant has a constant Taylor series. -/
theorem xExpansion_algebraMap (c : ℂ) :
    xExpansion (algebraMap ℂ xSeries c) = PowerSeries.C c := by
  refine PowerSeries.ext fun m => ?_
  classical
  rw [coeff_xExpansion, PowerSeries.coeff_C]
  simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, Finsupp.single_eq_zero]

/-- A series in `x` is determined by its Taylor series. -/
theorem xExpansion_injective : Function.Injective xExpansion := by
  refine fun a b h => Subtype.ext (Subtype.ext (MvPowerSeries.ext fun d => ?_))
  by_cases hd : d 1 = 0
  · have := congrArg (PowerSeries.coeff (d 0)) h
    rw [eq_single_zero hd]
    simpa [coeff_xExpansion] using this
  · rw [a.2 d hd, b.2 d hd]

/-- A series in `x` without constant term is a multiple of `x`. -/
theorem exists_eq_xVar_mul {a : xSeries}
    (h : PowerSeries.constantCoeff (xExpansion a) = 0) : ∃ b, a = xVar * b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, (mul_zero _).symm⟩
  obtain ⟨k, u, rfl⟩ := exists_pow_mul_unit ha
  rcases k with _ | k
  · rw [pow_zero, one_mul] at h
    exact absurd h (u.isUnit.map ((PowerSeries.constantCoeff (R := ℂ)).comp xExpansion)).ne_zero
  · exact ⟨xVar ^ k * u, by rw [pow_succ', mul_assoc]⟩

end SkeinStructure.PlaneCurve

end
