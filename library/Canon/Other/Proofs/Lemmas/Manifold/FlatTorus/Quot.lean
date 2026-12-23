import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus

/-!
# The projection of Euclidean space onto the flat torus

The projection is smooth and its differential is the identity in the charts of the torus.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.FlatTorus

variable {d : ℕ}

/-- The projection is smooth, with identity differential. -/
theorem hasMFDerivAt_quot (x : EuclideanSpace ℝ (Fin d)) :
    HasMFDerivAt (𝓡 d) (𝓡 d) quot x (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  have hq : Continuous (quot (d := d)) := isOpenQuotientMap_quot.continuous
  refine ⟨hq.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  exact (((hasFDerivAt_id x).add_const _).congr_of_eventuallyEq
    (chart_change_eventuallyEq (a := x) (fun i => by simp)
      (mem_chart_source (EuclideanSpace ℝ (Fin d)) (quot x)))).hasFDerivWithinAt

theorem contMDiff_quot : ContMDiff (𝓡 d) (𝓡 d) ∞ (quot (d := d)) := fun x => by
  have hq : Continuous (quot (d := d)) := isOpenQuotientMap_quot.continuous
  rw [contMDiffAt_iff]
  refine ⟨hq.continuousAt, ?_⟩
  simp only [mfld_simps]
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    (chart_change_eventuallyEq (a := x) (fun i => by simp)
      (mem_chart_source (EuclideanSpace ℝ (Fin d)) (quot x)))).contDiffWithinAt

end Canon.FlatTorus

end
