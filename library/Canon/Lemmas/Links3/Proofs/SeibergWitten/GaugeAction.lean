/-
The gauge action on configurations: the version of the proofs is the official one.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reading
import Canon.Published3.SeibergWitten.GaugeAction

/-!
# The gauge action on Seiberg-Witten configurations

The image `SeibergWitten.gaugeField` of a configuration under a map to the circle is the official
one, `Published3.SeibergWitten.gaugeAction`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace Published3.Links.GaugeAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The two gauge actions agree, for every map `g` and every configuration. -/
theorem gaugeField_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (g : M → ℂ) (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) :
    SeibergWitten.gaugeField he u g c = Published3.SeibergWitten.gaugeAction he u g c :=
  rfl

end Published3.Links.GaugeAction
