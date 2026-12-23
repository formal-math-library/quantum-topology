/-
The slice and the constant functions inside the triples of class `L²_1`.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces.Basic

/-!
# The volume of a manifold with a frame is positive

* `SeibergWitten.frameVolume_real_univ_pos`: the volume of the manifold is positive.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

variable (he : IsLocalFrameOn I E ∞ e univ)

omit [T2Space M] in
/-- The volume of the manifold is positive. -/
theorem frameVolume_real_univ_pos [Nonempty M] (he : IsLocalFrameOn I E ∞ e univ) :
    0 < (frameVolume e).real univ := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)

end SeibergWitten
