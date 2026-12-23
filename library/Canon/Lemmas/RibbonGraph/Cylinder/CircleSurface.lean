/-
The cylinder over the circle `ℝ/ℤ` as an oriented surface modelled on the plane.
-/
import Canon.Lemmas.RibbonGraph.Cylinder.CircleChart
import Canon.RibbonGraph.Surface.Diagram

/-!
# The cylinder over the circle

The product of the circle `ℝ/ℤ` with the line is charted over the plane by the charts of the
circle times the identity of the line (`RibbonGraphB.circleCylinderChartedSpace`, not an
instance). A change of these charts is, near each point where it is defined, a translation of
the first coordinate by an integer, so the charts make the product a smooth surface
(`RibbonGraphB.circleCylinder_isManifold`) with an oriented atlas
(`RibbonGraphB.circleCylinder_isOrientedAtlas`).
-/

open Set Filter

open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonGraphB

attribute [local instance] circleChartedSpace

/-- The cylinder over the circle `ℝ/ℤ` charted over the plane: its charts are the charts of the
circle times the identity of the line. -/
@[instance_reducible] def circleCylinderChartedSpace :
    ChartedSpace (ℝ × ℝ) (UnitAddCircle × ℝ) :=
  prodChartedSpace ℝ UnitAddCircle ℝ ℝ

attribute [local instance] circleCylinderChartedSpace

/-- The chart of the cylinder over the circle at a point is the chart of the circle at its first
coordinate times the identity of the line. -/
theorem chartAt_circleCylinder (p : UnitAddCircle × ℝ) :
    chartAt (ℝ × ℝ) p = (chartAt ℝ p.1).prod (OpenPartialHomeomorph.refl ℝ) :=
  rfl

/-- Every chart of the cylinder over the circle is a chart on a window times the identity. -/
theorem exists_of_mem_atlas_circleCylinder
    {e : OpenPartialHomeomorph (UnitAddCircle × ℝ) (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) (UnitAddCircle × ℝ)) :
    ∃ w : ℝ, e = (circleCoord w).prod (OpenPartialHomeomorph.refl ℝ) := by
  obtain ⟨f, hf, g, hg, rfl⟩ := he
  rw [chartedSpaceSelf_atlas] at hg
  subst hg
  rcases hf with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A change of charts of the cylinder over the circle is, near each point where it is defined,
a translation of the first coordinate. -/
theorem circleCylinder_transition {e e' : OpenPartialHomeomorph (UnitAddCircle × ℝ) (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) (UnitAddCircle × ℝ)) (he' : e' ∈ atlas (ℝ × ℝ) (UnitAddCircle × ℝ))
    {p : ℝ × ℝ} (hp : p ∈ (e.symm ≫ₕ e').source) :
    ∃ n : ℝ, (e.symm ≫ₕ e' : ℝ × ℝ → ℝ × ℝ) =ᶠ[𝓝 p] fun q => q - (n, (0 : ℝ)) := by
  obtain ⟨w, rfl⟩ := exists_of_mem_atlas_circleCylinder he
  obtain ⟨w', rfl⟩ := exists_of_mem_atlas_circleCylinder he'
  have hz : ((p.1 : ℝ) : UnitAddCircle) ≠ ((w' : ℝ) : UnitAddCircle) := hp.2.1
  refine ⟨(toIcoDiv one_pos w' p.1 : ℝ), ?_⟩
  filter_upwards [(circleCoord_coe_eventuallyEq w' hz).comp_tendsto (continuous_fst.tendsto p)]
    with q hq
  refine Prod.ext ?_ ?_
  · exact hq.trans (by simp)
  · show q.2 = q.2 - 0
    rw [sub_zero]

/-- The cylinder over the circle is a smooth surface. -/
theorem circleCylinder_isManifold : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (UnitAddCircle × ℝ) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rintro p ⟨hp, -⟩
  obtain ⟨n, hn⟩ := circleCylinder_transition he he' hp
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q - (n, (0 : ℝ))) p :=
    (contDiff_id.sub contDiff_const).contDiffAt
  exact (h1.congr_of_eventuallyEq hn).contDiffWithinAt

/-- The atlas of the cylinder over the circle is oriented: the differential of every change of
charts is the identity. -/
theorem circleCylinder_isOrientedAtlas : IsOrientedAtlas (UnitAddCircle × ℝ) where
  det_pos e he e' he' p hp := by
    obtain ⟨n, hn⟩ := circleCylinder_transition he he' hp
    have h : fderiv ℝ (e.symm ≫ₕ e') p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [hn.fderiv_eq, fderiv_sub_const]
      exact fderiv_id
    rw [h]
    simp [ContinuousLinearMap.det]

end RibbonGraphB
