import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Pulling back a manifold structure along a local homeomorphism

The source of a local homeomorphism into a manifold, such as a covering space, is a manifold for
which the map is a local diffeomorphism.

## Main definitions

* `IsLocalHomeomorph.pullbackChartedSpace_o`: the charts.

## Main results

* `IsLocalHomeomorph.isManifold_pullback`;
* `IsLocalHomeomorph.isLocalDiffeomorph_pullback`.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology

noncomputable section

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M X : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X] {f : X → M}

/-- A homeomorphism between open sets agreeing with the local homeomorphism, about a point. -/
def chartOn (hf : IsLocalHomeomorph f) (q : X) : OpenPartialHomeomorph X H :=
  (hf.localInverseAt q).symm.trans (chartAt H (f q))

/-- The charts of the source: local branches of the map followed by charts of the target. -/
@[instance_reducible]
def pullbackChartedSpace_o (hf : IsLocalHomeomorph f) : ChartedSpace H X where
  atlas := range hf.chartOn
  chartAt := hf.chartOn
  mem_chart_source q := by simp [chartOn]
  chart_mem_atlas q := mem_range_self q

theorem chartOn_apply (hf : IsLocalHomeomorph f) (q x : X) :
    hf.chartOn q x = chartAt H (f q) (f x) := by
  simp [chartOn]

theorem chartOn_source (hf : IsLocalHomeomorph f) {q x : X}
    (hx : x ∈ (hf.chartOn (H := H) q).source) : f x ∈ (chartAt H (f q)).source := by
  simpa [chartOn] using hx.2

/-- The inverse of a chart of the source, followed by the map, is that of the target. -/
theorem apply_chartOn_symm (hf : IsLocalHomeomorph f) {q : X} {w : H}
    (hw : w ∈ (hf.chartOn (H := H) q).target) :
    f ((hf.chartOn q).symm w) = (chartAt H (f q)).symm w := by
  conv_rhs => rw [← (hf.chartOn q).right_inv hw, hf.chartOn_apply]
  rw [(chartAt H (f q)).left_inv (hf.chartOn_source ((hf.chartOn q).map_target hw))]

/-- The pulled back atlas is as smooth as that of the target. -/
theorem isManifold_pullback [IsManifold I n M] (hf : IsLocalHomeomorph f) :
    letI := hf.pullbackChartedSpace_o (H := H)
    IsManifold I n X := by
  let _ := hf.pullbackChartedSpace_o (H := H)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
  have h : ((chartAt H (f q)).symm.trans (chartAt H (f q'))) ∈ contDiffGroupoid n I :=
    HasGroupoid.compatible (chart_mem_atlas H _) (chart_mem_atlas H _)
  refine ((h.1).mono ?_).congr ?_
  · rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    refine ⟨⟨?_, ?_⟩, hz₃⟩
    · have h₁ := (chartAt H (f q)).map_source (hf.chartOn_source ((hf.chartOn q).map_target hz₁))
      rwa [← hf.chartOn_apply, (hf.chartOn q).right_inv hz₁] at h₁
    · show (chartAt H (f q)).symm (I.symm z) ∈ (chartAt H (f q')).source
      rw [← hf.apply_chartOn_symm hz₁]
      exact hf.chartOn_source hz₂
  · rintro z ⟨⟨hz₁, -⟩, -⟩
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans]
    rw [hf.chartOn_apply, hf.apply_chartOn_symm hz₁]

/-- For the pulled back atlas the map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_pullback [IsManifold I n M] (hf : IsLocalHomeomorph f) :
    letI := hf.pullbackChartedSpace_o (H := H)
    IsLocalDiffeomorph I I n f := by
  let _ := hf.pullbackChartedSpace_o (H := H)
  have := hf.isManifold_pullback (I := I) (n := n)
  intro q
  have hcs : chartAt H q = hf.chartOn q := rfl
  refine ⟨{ toPartialEquiv := ((chartAt H q).trans (chartAt H (f q)).symm).toPartialEquiv
            open_source := ((chartAt H q).trans (chartAt H (f q)).symm).open_source
            open_target := ((chartAt H q).trans (chartAt H (f q)).symm).open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · exact contMDiffOn_chart_symm.comp (contMDiffOn_chart.mono inter_subset_left) fun x hx => hx.2
  · exact contMDiffOn_chart_symm.comp (contMDiffOn_chart.mono fun x hx => hx.1) fun x hx => hx.2
  · refine ⟨mem_chart_source H q, ?_⟩
    show chartAt H q q ∈ (chartAt H (f q)).symm.source
    rw [hcs, hf.chartOn_apply]
    exact (chartAt H (f q)).map_source (mem_chart_source H _)
  · rintro x ⟨hx, -⟩
    show f x = (chartAt H (f q)).symm (chartAt H q x)
    rw [hcs, hf.chartOn_apply, (chartAt H (f q)).left_inv (hf.chartOn_source hx)]

end IsLocalHomeomorph
