/-
First lemmas: following the regular levels of a family of functions.
-/
import Canon.Lemmas.Manifold.LevelFamily.Basic

/-!
# Following the regular levels of a family of functions: first lemmas
-/

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A field on the manifold, placed on the product with the line, is smooth. -/
theorem contMDiffOn_verticalField {Z : (x : M) → TangentSpace I x} {U : Set M}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun p : ℝ × M => (⟨p, ((0 : ℝ), Z p.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
      (univ ×ˢ U) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × M => zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) p.1) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))).comp contMDiff_fst
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M)).comp_contMDiffOn
      (h1.contMDiffOn.prodMk (hZ.comp contMDiffOn_snd fun p hp => hp.2))

end Manifold
