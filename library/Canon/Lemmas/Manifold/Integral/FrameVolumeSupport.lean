/-
The integral of a top form of compact support over a manifold with a frame.
-/
import Canon.Lemmas.Manifold.Integral.FrameVolumeIntegrable

/-!
# Top forms of compact support on a parallelised manifold

On a three-manifold without boundary, compact or not, the integral of a form of top degree which
is continuous in charts and whose value on a smooth frame has compact support is the integral of
that value for the volume of the frame, since such a value is integrable.

## Main results

* `Manifold.integral_eq_integral_frameVolume_three_of_hasCompactSupport`: the formula.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The case of a three-manifold with a frame indexed by `Fin 3`. -/
theorem integral_eq_integral_frameVolume_three_of_hasCompactSupport {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M]
    [BorelSpace M] (o : Orientation I M) {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {α : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hs : HasCompactSupport fun x => α x ![e 0 x, e 1 x, e 2 x]) :
    integral I o α = ∫ x, α x ![e 0 x, e 1 x, e 2 x] ∂frameVolume e := by
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hval : (fun x => α x fun i => e ((finCongr h3).symm (Fin.cast h3 i)) x) =
      fun x => α x ![e 0 x, e 1 x, e 2 x] := by
    funext x
    congr 1
    funext i
    fin_cases i <;> rfl
  have := isLocallyFiniteMeasure_frameVolume he
  have hc := continuous_apply_frame I o he (finCongr h3) ho hα h3
  rw [hval] at hc
  rw [integral_eq_integral_frameVolume_of_hasCompactSupport I o he (finCongr h3) ho h3
    (by rw [hval]; exact hc.integrable_of_hasCompactSupport hs) (by rw [hval]; exact hs), hval]

end Manifold
