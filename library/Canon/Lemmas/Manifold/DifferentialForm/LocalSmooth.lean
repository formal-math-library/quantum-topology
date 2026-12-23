/-
The exterior derivative of a differential form on a manifold that is smooth near a point.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The exterior derivative of a form that is smooth near a point

The facts that hold for the exterior derivative `Manifold.extDeriv I η` of a smooth form hold
at a point for a form that is only smooth near it: the derivative is additive, it is smooth,
and its own derivative vanishes.  A form is called smooth at `x` here when, read in the chart
at `x`, it is smooth at the coordinates of `x` within the range of the model.

These are the local forms of `Manifold.extDeriv_add`, `Manifold.IsSmoothForm.extDeriv` and
`Manifold.extDeriv_extDeriv`; they serve for forms with values in a flat line bundle, which are
real forms only over the base set of a chart of the bundle.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Two forms that agree near the point of coordinates `z` in the chart at `x₀` have the same
reading in that chart near `z`. -/
theorem formInChart_eventuallyEq_of_eventuallyEq
    {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (h : ∀ᶠ y in 𝓝 ((extChartAt I x₀).symm z), η y = η' y) :
    formInChartB I x₀ η =ᶠ[𝓝[range I] z] formInChartB I x₀ η' := by
  have h1 : (extChartAt I x₀).target ∈ 𝓝[range I] z := by
    have := extChartAt_target_mem_nhdsWithin' (I := I) ((extChartAt I x₀).map_target hz)
    rwa [(extChartAt I x₀).right_inv hz] at this
  have hc : ContinuousWithinAt (extChartAt I x₀).symm (range I) z :=
    (continuousOn_extChartAt_symm x₀ z hz).mono_of_mem_nhdsWithin h1
  filter_upwards [hc.tendsto.eventually h] with z' hz'
  show (η ((extChartAt I x₀).symm z')).compContinuousLinearMap _ =
    (η' ((extChartAt I x₀).symm z')).compContinuousLinearMap _
  rw [hz']

/-- The exterior derivative is additive at a point where both forms, read in the chart at the
point, are differentiable. -/
theorem extDeriv_add_apply {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {x : M}
    (h₁ : DifferentiableWithinAt ℝ (formInChartB I x η₁) (range I) (extChartAt I x x))
    (h₂ : DifferentiableWithinAt ℝ (formInChartB I x η₂) (range I) (extChartAt I x x)) :
    extDeriv I (η₁ + η₂) x = extDeriv I η₁ x + extDeriv I η₂ x := by
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  change extDerivWithin (formInChartB I x (η₁ + η₂)) (range I) (extChartAt I x x) =
    extDerivWithin (formInChartB I x η₁) (range I) (extChartAt I x x) +
      extDerivWithin (formInChartB I x η₂) (range I) (extChartAt I x x)
  rw [formInChart_add]
  exact extDerivWithin_add hu h₁ h₂

/-- A form that is smooth at the point `x` of coordinates `z` in the chart at `x₀` is smooth at
`z` when read in the chart at `x₀`. -/
theorem contDiffWithinAt_formInChart {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (h : ContDiffWithinAt ℝ ∞ (formInChartB I ((extChartAt I x₀).symm z) η) (range I)
      (extChartAt I ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x₀ η) (range I) z := by
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  have heq := formInChart_eventuallyEq_pullback η x₀ hz
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I ((extChartAt I x₀).symm z)).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, mem_extChartAt_source _⟩
  have hφ : ContDiffWithinAt ℝ ∞
      (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z :=
    contDiffWithinAt_ext_coord_change _ x₀ hsrc
  have h1 : ContDiffWithinAt ℝ ∞ (fun z' => formInChartB I ((extChartAt I x₀).symm z) η
      ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) z')) (range I) z :=
    ContDiffWithinAt.comp (g := formInChartB I ((extChartAt I x₀).symm z) η) (t := range I) z
      h hφ fun _ _ => mem_range_self _
  have h2 : ContDiffWithinAt ℝ ∞ (fun z' => fderivWithin ℝ
      (extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) (range I) z')
      (range I) z := hφ.fderivWithin_right I.uniqueDiffOn (by simp) hzr
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt (h1.prodMk h2)

/-- The exterior derivative read in the chart at `x₀` is, at the coordinates `z` of a point at
which the form is differentiable, the exterior derivative of the form read in the chart at
`x₀`. -/
theorem formInChart_extDeriv_of_differentiableWithinAt
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hd : DifferentiableWithinAt ℝ (formInChartB I ((extChartAt I x₀).symm z) η) (range I)
      (extChartAt I ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))) :
    formInChartB I x₀ (extDeriv I η) z = extDerivWithin (formInChartB I x₀ η) (range I) z := by
  set x : M := (extChartAt I x₀).symm z with hx
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, mem_extChartAt_source x⟩
  have hd' : DifferentiableWithinAt ℝ (formInChartB I x η) (range I)
      ((extChartAt I x ∘ (extChartAt I x₀).symm) z) := hd
  have hpull := extDerivWithin_pullback (r := ∞) hd'
    (contDiffWithinAt_ext_coord_change x x₀ hsrc)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    I.uniqueDiffOn (I.range_subset_closure_interior hzr) hzr
    (fun _ _ => mem_range_self _)
  rw [(formInChart_eventuallyEq_pullback η x₀ hz).extDerivWithin_eq_of_mem hzr, hpull]
  have e2 : fderivWithin ℝ (extChartAt I x ∘ (extChartAt I x₀).symm) (range I) z =
      tangentCoordChange I x₀ x x := by
    rw [tangentCoordChange_def, hx, (extChartAt I x₀).right_inv hz]
  rw [e2]
  rfl

/-- Near the coordinates of a point of an open set on which the form is smooth, the exterior
derivative read in the chart at the point is the exterior derivative of the form read in that
chart. -/
theorem formInChart_extDeriv_eventuallyEq {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {U : Set M} (hU : IsOpen U)
    (h : ∀ y ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I y η) (range I) (extChartAt I y y))
    {x : M} (hx : x ∈ U) :
    formInChartB I x (extDeriv I η) =ᶠ[𝓝[range I] (extChartAt I x x)]
      extDerivWithin (formInChartB I x η) (range I) := by
  have hc : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)
  have hU' : (extChartAt I x).symm ⁻¹' U ∈ 𝓝[range I] (extChartAt I x x) :=
    hc.preimage_mem_nhdsWithin (hU.mem_nhds (by rwa [extChartAt_to_inv]))
  filter_upwards [extChartAt_target_mem_nhdsWithin x, hU'] with z hz hzU
  exact formInChart_extDeriv_of_differentiableWithinAt x hz
    ((h _ hzU).differentiableWithinAt (by simp))

/-- The exterior derivative of a form that is smooth on an open set is smooth at every point of
that set. -/
theorem contDiffWithinAt_formInChart_extDeriv
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {U : Set M} (hU : IsOpen U)
    (h : ∀ y ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I y η) (range I) (extChartAt I y y))
    {x : M} (hx : x ∈ U) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x (extDeriv I η)) (range I) (extChartAt I x x) := by
  have hzr : extChartAt I x x ∈ range I := mem_range_self _
  have h1 : ContDiffWithinAt ℝ ∞ (fun z => fderivWithin ℝ (formInChartB I x η) (range I) z)
      (range I) (extChartAt I x x) := (h x hx).fderivWithin_right I.uniqueDiffOn (by simp) hzr
  have h2 : ContDiffWithinAt ℝ ∞ (extDerivWithin (formInChartB I x η) (range I)) (range I)
      (extChartAt I x x) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E V).contDiff.comp_contDiffWithinAt
      h1
  have heq := formInChart_extDeriv_eventuallyEq hU h hx
  exact h2.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hzr)

/-- The exterior derivative of the exterior derivative of a form vanishes at every point of an
open set on which the form is smooth. -/
theorem extDeriv_extDeriv_apply {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {U : Set M}
    (hU : IsOpen U)
    (h : ∀ y ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I y η) (range I) (extChartAt I y y))
    {x : M} (hx : x ∈ U) : extDeriv I (extDeriv I η) x = 0 := by
  have hzr : extChartAt I x x ∈ range I := mem_range_self _
  change extDerivWithin (formInChartB I x (extDeriv I η)) (range I) (extChartAt I x x) = 0
  rw [(formInChart_extDeriv_eventuallyEq hU h hx).extDerivWithin_eq_of_mem hzr]
  exact extDerivWithin_extDerivWithin_apply (h x hx)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
    I.uniqueDiffOn (I.range_subset_closure_interior hzr) hzr

end Manifold
