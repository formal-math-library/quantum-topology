/-
Smooth one-forms with values in a vector bundle.
-/
import Canon.Lemmas.Manifold.ChernWeil.ChartField
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Smooth one-forms with values in a vector bundle

* `ChernWeil.contMDiffAt_hom_of_chartField`: a one-form is smooth near a point if its values on the
  fields with constant coordinates in a chart are.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A one-form with values in a bundle is smooth if its values on the fields of a chart are. -/
theorem contMDiffAt_hom_of_chartField {L : (x : M) → TangentSpace I x →L[ℝ] V x} {x₀ : M}
    (h : ∀ v : E, CMDiffAt ∞ (T% (fun x => L x (chartField I x₀ v x))) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x => (⟨x, L x⟩ : TotalSpace (E →L[ℝ] F) fun x => TangentSpace I x →L[ℝ] V x)) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let e := finBasis ℝ E
  have hsm : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ (fun x => ∑ k,
      ((e.coord k).toContinuousLinearMap).smulRight
        (trivializationAt F V x₀ ⟨x, L x (chartField I x₀ (e k) x)⟩).2) x₀ :=
    contMDiffAt_finsetSum fun k _ => ((ContinuousLinearMap.smulRightL ℝ E F
      (e.coord k).toContinuousLinearMap).contDiff.contMDiff.contMDiffAt).comp x₀
        ((contMDiffAt_section x₀).1 (h (e k)))
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀), (chartAt H x₀).open_source.mem_nhds
      (mem_chart_source H x₀)] with x hx hx'
  have hT : (trivializationAt E (TangentSpace I) x₀).symmL ℝ x = tangentCoordChange I x₀ x x :=
    TangentBundle.symmL_trivializationAt_eq_core hx'
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : ∀ w : E, ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ x x₀ x (L x) w =
      (trivializationAt F V x₀ ⟨x, L x (chartField I x₀ w x)⟩).2 := fun w => by
    rw [ContinuousLinearMap.inCoordinates, hT]
    exact congrFun ((trivializationAt F V x₀).coe_linearMapAt_of_mem (R := ℝ) hx) _
  conv_lhs => rw [← e.sum_repr v, map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, hv]
  rfl

end ChernWeil
