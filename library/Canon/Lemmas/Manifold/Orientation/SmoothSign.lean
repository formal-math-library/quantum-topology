/-
The local sign of a smooth map which preserves orientation.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.LocalDegree
import Canon.Manifold.Orientation.LocalSign

/-!
# Local signs of smooth maps

## Main results

* `Manifold.Orientation.hasLocalSign_of_preservesAt`: a map of `ℝⁿ` into an oriented manifold which
  is differentiable at a point, and preserves orientation there, has the local sign `1`.
-/

open Set Topology Filter Module
open scoped Manifold

noncomputable section

namespace Manifold.Orientation

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
  {f : EuclideanSpace ℝ (Fin n) → M} {y : EuclideanSpace ℝ (Fin n)}

/-- **A smooth positive map has local sign one.** -/
theorem hasLocalSign_of_preservesAt (h : (Orientation.euclidean n).PreservesAt o f y)
    (hd : MDifferentiableAt (𝓡 n) I f y) (hc : ∀ᶠ z in 𝓝 y, ContinuousAt f z) :
    o.HasLocalSign f y 1 := by
  obtain ⟨A, hA, hAo⟩ := h
  let A₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
  refine ⟨A₀, Or.inl ⟨rfl, (reindex_finCongr_self _ _).symm.trans hAo⟩, ?_⟩
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) I f y
  have hder : HasFDerivAt (fun z => extChartAt I (f y) (f z)) D y := by
    have := hd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_def, id_eq, modelWithCornersSelf_coe, range_id] at this
    exact hasFDerivWithinAt_univ.1 this
  refine isOrientationPreservingAt_of_hasFDerivAt_id ?_ ?_
  · refine ((A₀.symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp y
        hder).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show A₀.symm (D v) = v
    exact (congrArg A₀.symm (hA v)).symm.trans (A₀.symm_apply_apply v)
  · have hs : ∀ᶠ z in 𝓝 y, f z ∈ (extChartAt I (f y)).source :=
      hc.self_of_nhds.preimage_mem_nhds (extChartAt_source_mem_nhds (f y))
    filter_upwards [hc, hs] with z hz hzs
    exact A₀.symm.toContinuousLinearEquiv.continuous.continuousAt.comp
      (ContinuousAt.comp (g := extChartAt I (f y)) ((continuousOn_extChartAt _).continuousAt
        ((isOpen_extChartAt_source _).mem_nhds hzs)) hz)

end Manifold.Orientation

end
