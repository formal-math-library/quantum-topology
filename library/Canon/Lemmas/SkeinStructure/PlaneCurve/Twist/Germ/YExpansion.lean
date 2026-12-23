/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# The expansion of a convergent series in powers of `y`

## Main definitions

* `SkeinStructure.PlaneCurve.yExpansion`: a series in `x` and `y` as a series in `y` over `ℂ[[x]]`.

## Main results

* `SkeinStructure.PlaneCurve.yExpansion_toSeries`: on a polynomial in `y` it expands the
  coefficients.
-/

open Polynomial
open SkeinStructure.PlaneGerm (xSeries toSeries coeff_toSeries)
open _root_.PlaneCurve (convergentSeries)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The expansion of a convergent series in powers of `y`, with coefficients in `ℂ[[x]]`. -/
def yExpansion : convergentSeries →ₐ[ℂ] PowerSeries (PowerSeries ℂ) :=
  ((MvPowerSeries.renameEquiv ℂ
      (⟨![some (), none], fun o => o.elim 1 fun _ => 0, fun i => by fin_cases i <;> rfl,
        fun o => by rcases o with _ | ⟨⟨⟩⟩ <;> rfl⟩ : Fin 2 ≃ Option Unit)).trans
    (MvPowerSeries.optionEquivLeft Unit ℂ)).toAlgHom.comp convergentSeries.val

/-- The coefficient of `y ^ i x ^ j` in the expansion. -/
theorem coeff_coeff_yExpansion (g : convergentSeries) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (yExpansion g)) =
      MvPowerSeries.coeff (Finsupp.single 0 j + Finsupp.single 1 i) g.1 := by
  let e : Fin 2 ≃ Option Unit := ⟨![some (), none], fun o => o.elim 1 fun _ => 0,
    fun i => by fin_cases i <;> rfl, fun o => by rcases o with _ | ⟨⟨⟩⟩ <;> rfl⟩
  have he : (Finsupp.single () j).optionElim i =
      Finsupp.embDomain e.toEmbedding (Finsupp.single 0 j + Finsupp.single 1 i) := by
    ext (_ | ⟨⟨⟩⟩)
    · rw [show (none : Option Unit) = e.toEmbedding 1 from rfl, Finsupp.embDomain_apply_self]
      simp [e]
    · rw [show (some () : Option Unit) = e.toEmbedding 0 from rfl, Finsupp.embDomain_apply_self]
      simp [e]
  show MvPowerSeries.coeff (Finsupp.single () j) (PowerSeries.coeff i
    (MvPowerSeries.optionEquivLeft Unit ℂ (MvPowerSeries.rename e g.1))) = _
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft, he]
  exact MvPowerSeries.coeff_embDomain_rename _ _ _

/-- The expansion of the series of a polynomial is the polynomial expanded. -/
theorem yExpansion_toSeries (p : Polynomial xSeries) :
    yExpansion (toSeries p) = (p.map xExpansion : Polynomial (PowerSeries ℂ)) := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  rw [coeff_coeff_yExpansion, coeff_toSeries, Polynomial.coeff_coe, Polynomial.coeff_map]
  simp [xExpansion]

/-- The expansion of `x` is the constant series `x`. -/
@[simp]
theorem yExpansion_X_zero : yExpansion (_root_.PlaneCurve.X 0) = PowerSeries.C PowerSeries.X := by
  simp [yExpansion, _root_.PlaneCurve.X, PowerSeries.X]

/-- The expansion of `y` is the variable. -/
@[simp]
theorem yExpansion_X_one : yExpansion (_root_.PlaneCurve.X 1) = PowerSeries.X := by
  simp [yExpansion, _root_.PlaneCurve.X]

end SkeinStructure.PlaneCurve

end
