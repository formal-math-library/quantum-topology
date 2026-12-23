/-
Smooth extension of a differential form from a dense set.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Smooth extension of a form from a dense set

Two forms that are smooth at a point and agree on a dense set agree at the point.  So a form given
on a dense set has a smooth extension as soon as it has one near every point.

## Main results

* `Manifold.IsSmoothFormOn.eq_of_dense`: uniqueness.
* `Manifold.exists_isSmoothForm_of_local`: existence.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {k : ℕ} {U D : Set M} {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- Forms that are smooth on an open set and agree on a dense set agree on the open set. -/
theorem IsSmoothFormOn.eq_of_dense (hU : IsOpen U) (h : IsSmoothFormOn I U η)
    (h' : IsSmoothFormOn I U η') (hD : Dense D) (he : ∀ x ∈ U ∩ D, η x = η' x) {x : M}
    (hx : x ∈ U) : η x = η' x := by
  set φ := extChartAt I x with hφ
  let S : Set E := φ.target ∩ φ.symm ⁻¹' (U ∩ D)
  have hS : S ⊆ range I := inter_subset_left.trans (extChartAt_target_subset_range x)
  have hcl : φ x ∈ closure S := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    have hW : φ.source ∩ φ ⁻¹' V ∩ U ∈ 𝓝 x :=
      inter_mem (inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds hV)) (hU.mem_nhds hx)
    obtain ⟨y, ⟨⟨hys, hyV⟩, hyU⟩, hyD⟩ := mem_closure_iff_nhds.1 (hD x) _ hW
    refine ⟨φ y, hyV, φ.map_source hys, ?_⟩
    show φ.symm (φ y) ∈ U ∩ D
    rw [φ.left_inv hys]
    exact ⟨hyU, hyD⟩
  have : (𝓝[S] (φ x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 := ((h x hx).continuousWithinAt.mono hS).tendsto
  have h2 := ((h' x hx).continuousWithinAt.mono hS).tendsto
  have h3 : formInChartB I x η =ᶠ[𝓝[S] (φ x)] formInChartB I x η' := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [formInChartB, formInChartB, he _ hz.2]
  have h4 := tendsto_nhds_unique (h1.congr' h3) h2
  exact ContinuousAlternatingMap.ext fun v => (formInChart_self x η v).symm.trans
    ((DFunLike.congr_fun h4 v).trans (formInChart_self x η' v))

/-- **Smooth extension of a form from a dense set**: local extensions give a global one. -/
theorem exists_isSmoothForm_of_local (hD : Dense D)
    (h : ∀ x : M, ∃ (U : Set M) (θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ), IsOpen U ∧
      x ∈ U ∧ IsSmoothFormOn I U θ ∧ ∀ y ∈ U ∩ D, θ y = η y) :
    ∃ θ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm I θ ∧ ∀ x ∈ D, θ x = η x := by
  choose U θ hU hx hθ he using h
  refine ⟨fun x => θ x x, IsSmoothFormOn.isSmoothForm fun x _ => ?_,
    fun x hxD => he x x ⟨hx x, hxD⟩⟩
  refine (hθ x).congr (η' := fun x => θ x x) (hU x) (fun y hy => ?_) x (hx x)
  exact ((hθ y).mono inter_subset_left).eq_of_dense ((hU y).inter (hU x))
    ((hθ x).mono inter_subset_right) hD
    (fun z hz => (he y z ⟨hz.1.1, hz.2⟩).trans (he x z ⟨hz.1.2, hz.2⟩).symm) ⟨hx y, hy⟩

end Manifold
