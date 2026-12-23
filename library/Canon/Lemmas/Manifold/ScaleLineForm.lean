/-
The coordinate one-form on the line with a dilating chart.
-/
import Canon.Lemmas.Manifold.ScaleLine
import Canon.Manifold.DifferentialForm

/-!
# The coordinate one-form on the line with a dilating chart

On `Manifold.ScaleLine` the one-form `dx` reads `v ↦ v` in the identity chart and `v ↦ v / 2` in
the chart `x ↦ 2 x`. The family with these values is a smooth form, and the family with the inverse
factor, `v ↦ 2 v`, at the points where the dilating chart is preferred is not. So the smoothness of
forms uses the change of tangent coordinates in the right direction.

## Main results

* `Manifold.ScaleLine.isSmoothForm_scaledForm_iff`: the family that reads `v ↦ v` at the points
  with the identity chart and `v ↦ c v` at the others is smooth exactly when `c = 1 / 2`.
-/

open scoped Manifold ContDiff

namespace Manifold.ScaleLine

/-- The family of covectors on `ScaleLine` that reads `v ↦ v` in the preferred chart at the points
with nonnegative coordinate and `v ↦ c v` in the preferred chart at the others. -/
noncomputable def scaledForm (c : ℝ) (x : ScaleLine) : TangentSpace 𝓘(ℝ) x [⋀^Fin 1]→L[ℝ] ℝ :=
  (if 0 ≤ x.coord then (1 : ℝ) else c) •
    ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

/-- The coordinate of the point of `ScaleLine` with coordinate `z` in the preferred chart at `x₀`
is `z` or `z / 2`. -/
theorem coord_extChartAt_symm (x₀ : ScaleLine) (z : ℝ) :
    ((extChartAt 𝓘(ℝ) x₀).symm z).coord = if 0 ≤ x₀.coord then z else 2⁻¹ * z := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  split_ifs with h
  · rw [chartAt_of_nonneg h]
    rfl
  · rw [chartAt_of_neg (not_le.mp h)]
    rfl

/-- The family `scaledForm c` read in the preferred chart at `x₀`, on the vector `1`. -/
theorem formInChartB_scaledForm (c : ℝ) (x₀ : ScaleLine) (z : ℝ) :
    formInChartB 𝓘(ℝ) x₀ (scaledForm c) z =
      (if 0 ≤ x₀.coord then (if 0 ≤ z then 1 else c * 2) else (if 0 ≤ z then 2⁻¹ else c)) •
        ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ) := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  change (if 0 ≤ ((extChartAt 𝓘(ℝ) x₀).symm z).coord then (1 : ℝ) else c) *
    tangentCoordChange 𝓘(ℝ) x₀ ((extChartAt 𝓘(ℝ) x₀).symm z)
      ((extChartAt 𝓘(ℝ) x₀).symm z) (v 0) = _ * v 0
  rw [tangentCoordChange_apply, coord_extChartAt_symm]
  by_cases h₀ : 0 ≤ x₀.coord
  · by_cases hz : 0 ≤ z
    · simp only [h₀, hz, ↓reduceIte]
    · simp only [h₀, hz, ↓reduceIte, mul_assoc]
  · have h2 : 0 ≤ 2⁻¹ * z ↔ 0 ≤ z := by
      constructor <;> intro h <;> linarith
    by_cases hz : 0 ≤ z
    · simp only [h₀, hz, h2, ↓reduceIte, one_mul]
    · simp only [h₀, hz, h2, ↓reduceIte]

/-- The family that reads `v ↦ v` in the identity chart, preferred at the points with nonnegative
coordinate, and `v ↦ c v` in the chart `x ↦ 2 x`, preferred at the others, is a smooth form exactly
when `c = 1 / 2`, the factor of `dx`. -/
theorem isSmoothForm_scaledForm_iff (c : ℝ) : IsSmoothForm 𝓘(ℝ) (scaledForm c) ↔ c = 2⁻¹ := by
  constructor
  · intro h
    have htarget : (extChartAt 𝓘(ℝ) (mk 0)).target = Set.univ := by
      rw [extChartAt, chartAt_of_nonneg (x := mk 0) le_rfl]
      exact (PartialEquiv.trans_target _ _).trans (by simp [idChart])
    have hcont : Continuous fun z : ℝ ↦ formInChartB 𝓘(ℝ) (mk 0) (scaledForm c) z fun _ ↦ 1 := by
      have h0 := (h (mk 0)).continuousOn
      rw [htarget, continuousOn_univ] at h0
      exact (ContinuousAlternatingMap.apply ℝ ℝ ℝ fun _ ↦ (1 : ℝ)).continuous.comp h0
    have hval (z : ℝ) : (formInChartB 𝓘(ℝ) (mk 0) (scaledForm c) z fun _ ↦ 1) =
        if 0 ≤ z then 1 else c * 2 := by
      rw [formInChartB_scaledForm, coord_mk, if_pos le_rfl]
      exact mul_one _
    simp only [hval] at hcont
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    rw [if_pos le_rfl] at hlim
    have hconst : Filter.Tendsto (fun z : ℝ ↦ if 0 ≤ z then 1 else c * 2) (nhdsWithin 0 (Set.Iio 0))
        (nhds (c * 2)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
        (if_neg (not_le.mpr hz)).symm)
    have := tendsto_nhds_unique hlim hconst
    linarith
  · rintro rfl x₀
    refine (contDiffOn_const (c := (if 0 ≤ x₀.coord then (1 : ℝ) else 2⁻¹) •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ ℝ))).congr fun z _ ↦ ?_
    rw [formInChartB_scaledForm]
    congr 1
    split_ifs <;> norm_num

end Manifold.ScaleLine
