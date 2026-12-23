/-
The splitting of the configurations into the slice and the exact one-forms.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.CompactResolvent

/-!
# Exact forms as square integrable pairs

* `SeibergWitten.exactPair`: the differential of a function of class `L²_1`, as a square integrable
  one-form in pairs.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The differential of a function of class `L²_1`, as a square integrable one-form in pairs. -/
def exactPair (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) :=
  ((ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).compLpL 2 (frameVolume e) ∘L
    (frameSobolevJets ℝ he).subtypeL

omit [T2Space M] [CompactSpace M] in
theorem coeFn_exactPair (he : IsLocalFrameOn I E ∞ e univ) (v : ↥(frameSobolevJets ℝ he)) :
    ⇑(exactPair he v) =ᵐ[frameVolume e] fun x => (0, (v.1 x).2) :=
  ((ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).coeFn_compLp v.1

end SeibergWitten
