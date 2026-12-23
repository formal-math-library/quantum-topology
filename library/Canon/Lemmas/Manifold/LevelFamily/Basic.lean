/-
The time field.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The time field

* `Manifold.contMDiff_timeField`: the time field on the product with the line is smooth.
-/

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The time field on the product with the line is smooth. -/
theorem contMDiff_timeField :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun p : ℝ × M => (⟨p, ((1 : ℝ), (0 : E))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × M => (⟨p.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_modelSpace_constField 𝓘(ℝ, ℝ) (1 : ℝ)).comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => zeroSection E (TangentSpace I) p.2) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M)).comp (h1.prodMk h2)

end Manifold
