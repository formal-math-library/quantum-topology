/-
The `L⁴` class of a configuration agrees with the published Sobolev embedding.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Published3.Manifold.SobolevEmbedding

/-!
# The class in `L⁴` of a configuration of class `L²_1`

The continuous linear map of the proofs that sends a Seiberg–Witten configuration of class `L²_1` to
its class in `L⁴` is the published Sobolev embedding, for the exponent `4` and functions with values
in the pairs of a spinor and a one-form.

## Main results

* `Published3.Links.ConfigurationFour.configurationFour_eq`: the two maps are equal.
-/

open Set Module Manifold Quaternion
open scoped ContDiff

namespace Published3.Links.ConfigurationFour

attribute [local instance] SeibergWitten.fact_one_le_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The class in `L⁴` of a configuration of class `L²_1` is its image under the published Sobolev
embedding. -/
theorem configurationFour_eq (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ) :
    SeibergWitten.configurationFour hE he =
      Published3.Manifold.frameSobolevToLp (V := ℍ[ℝ] × (Fin 3 → ℝ)) he (p := 4)
        ENNReal.ofNat_ne_top (by rw [hE]; norm_num) :=
  ContinuousLinearMap.ext fun _ => rfl

end Published3.Links.ConfigurationFour
