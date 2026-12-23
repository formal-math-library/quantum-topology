/-
The circle `ℝ/ℤ` as a 1-manifold modelled on the line, and the map winding twice around it.
-/
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The circle modelled on the line

The circle `ℝ/ℤ` is charted over the line by the inverses of `t ↦ t mod 1` on two windows: at
the point `0` by the window `(-1 / 2, 1 / 2)` and elsewhere by the window `(0, 1)`
(`RibbonGraphB.circleChartedSpace`, not an instance). For these charts the map
`t ↦ 2 * t mod 1` is smooth with derivative `2`, and it maps the open unit interval onto the
circle, around which it winds twice.
-/

open Set Filter

open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonGraphB

/-- The chart of the circle `ℝ/ℤ` on the window `(w, w + 1)`: the inverse of `t ↦ t mod 1`. -/
def circleCoord (w : ℝ) : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) w).symm

/-- The source of the coordinate `circleCoord w` of the circle `ℝ / ℤ` is the complement of the
point `w`. -/
theorem circleCoord_source (w : ℝ) : (circleCoord w).source = {((w : ℝ) : UnitAddCircle)}ᶜ :=
  rfl

/-- The point `-1/2` of the circle `ℝ / ℤ` is different from the point `0`. -/
theorem coe_neg_half_ne_zero : (((-1 / 2 : ℝ)) : UnitAddCircle) ≠ 0 := by
  intro h
  have h1 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := -1 / 2)
    (x := -1 / 2) (y := 0) (by norm_num) (by norm_num)).1 (by simpa using h)
  norm_num at h1

open Classical in
/-- The circle `ℝ/ℤ` charted over the line: at the point `0` by the window `(-1 / 2, 1 / 2)` and
at every other point by the window `(0, 1)`. -/
@[instance_reducible] def circleChartedSpace : ChartedSpace ℝ UnitAddCircle where
  atlas := {circleCoord (-1 / 2), circleCoord 0}
  chartAt t := if t = 0 then circleCoord (-1 / 2) else circleCoord 0
  mem_chart_source t := by
    by_cases h : t = 0
    · rw [if_pos h, circleCoord_source, h]
      exact coe_neg_half_ne_zero.symm
    · rw [if_neg h, circleCoord_source]
      simpa using h
  chart_mem_atlas t := by
    by_cases h : t = 0
    · rw [if_pos h]
      exact Or.inl rfl
    · rw [if_neg h]
      exact Or.inr rfl

attribute [local instance] circleChartedSpace

/-- Every chart of the circle is a chart on a window. -/
theorem exists_chartAt_circle (t : UnitAddCircle) : ∃ w : ℝ, chartAt ℝ t = circleCoord w := by
  by_cases h : t = 0
  · exact ⟨-1 / 2, if_pos h⟩
  · exact ⟨0, if_neg h⟩

/-- Near a point of the line that does not lie over the end of the window, the chart of the
window read through `t ↦ t mod 1` is a translation by an integer. -/
theorem circleCoord_coe_eventuallyEq (w : ℝ) {z : ℝ}
    (hz : (z : UnitAddCircle) ≠ ((w : ℝ) : UnitAddCircle)) :
    (fun y : ℝ => circleCoord w (y : UnitAddCircle)) =ᶠ[𝓝 z]
      fun y => y - (toIcoDiv one_pos w z : ℝ) := by
  have e := eventuallyEq_toIcoDiv_nhds one_pos w
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr hz)
  filter_upwards [e] with y hy
  change toIcoMod one_pos w y = _
  rw [← self_sub_toIcoDiv_zsmul, hy, zsmul_one]

/-- The map `t ↦ 2 * t mod 1` of the line to the circle is smooth, its derivative read in the
charts is `2`, and it maps the open unit interval onto the circle, winding twice around it. -/
theorem circle_twice :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) t (1 : ℝ) =
        (2 : ℝ)) ∧
      (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) '' Ioo 0 1 = univ := by
  have key : ∀ t : ℝ, ∃ n : ℝ, (fun y : ℝ => chartAt ℝ ((2 * t : ℝ) : UnitAddCircle)
      ((2 * y : ℝ) : UnitAddCircle)) =ᶠ[𝓝 t] fun y => 2 * y - n := by
    intro t
    obtain ⟨w, hw⟩ := exists_chartAt_circle ((2 * t : ℝ) : UnitAddCircle)
    have hz : ((2 * t : ℝ) : UnitAddCircle) ≠ ((w : ℝ) : UnitAddCircle) := by
      have h1 := mem_chart_source ℝ ((2 * t : ℝ) : UnitAddCircle)
      rw [hw] at h1
      exact h1
    refine ⟨(toIcoDiv one_pos w (2 * t) : ℝ), ?_⟩
    rw [hw]
    exact (circleCoord_coe_eventuallyEq w hz).comp_tendsto
      ((continuous_const.mul continuous_id).tendsto t)
  have hcont : Continuous (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) := by
    intro t
    rw [contMDiffAt_iff]
    refine ⟨hcont.continuousAt, ?_⟩
    obtain ⟨n, hn⟩ := key t
    have hd : ContDiffAt ℝ ∞ (fun y : ℝ => chartAt ℝ ((2 * t : ℝ) : UnitAddCircle)
        ((2 * y : ℝ) : UnitAddCircle)) t :=
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt.congr_of_eventuallyEq hn
    simpa [Function.comp_def, chartAt_self_eq] using hd.contDiffWithinAt
  refine ⟨hsm, fun t => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := key t
    have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) t :=
      (hsm t).mdifferentiableAt (by simp)
    have hder : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) t =
        fderiv ℝ (fun y : ℝ => chartAt ℝ ((2 * t : ℝ) : UnitAddCircle)
          ((2 * y : ℝ) : UnitAddCircle)) t := by
      rw [hmd.mfderiv]
      simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
      rfl
    rw [hder, hn.fderiv_eq]
    have h2 : HasDerivAt (fun y : ℝ => 2 * y - n) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const n
    exact h2.deriv
  · refine eq_univ_of_forall fun x => ?_
    have h1 : x ∈ ((↑) : ℝ → UnitAddCircle) '' Ico (1 / 2) (1 / 2 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact mem_univ x
    obtain ⟨r, hr, rfl⟩ := h1
    refine ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    show ((2 * (r / 2) : ℝ) : UnitAddCircle) = r
    congr 1
    ring

end RibbonGraphB
