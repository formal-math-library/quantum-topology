/-
Complex structures on Heegaard surfaces carried by a diffeomorphism.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.HeegaardCodeDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Complex structures on Heegaard surfaces under diffeomorphisms

## Main results

* `FloerAnalysis.isSurfaceComplexStructure_map`: a diffeomorphism of oriented manifolds which
  preserves orientation carries complex structures on Heegaard surfaces along.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A diffeomorphism which preserves orientation carries complex structures on Heegaard
surfaces to such structures on the image surfaces. -/
theorem isSurfaceComplexStructure_map {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {ι : S → M}
    (h : HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι) {o' : Manifold.Orientation I' N}
    (φ : M ≃ₘ^∞⟮I, I'⟯ N) (hφ : o.Preserves o' φ) :
    HeegaardFloer.IsSurfaceComplexStructure o' g (φ '' H₁) (φ '' H₂) (φ ∘ ι) := by
  refine ⟨h.isHeegaardSplitting.image φ.toHomeomorph, φ.toHomeomorph.isEmbedding.comp h.isEmbedding,
    φ.contMDiff.comp h.contMDiff, fun x => ?_, ?_, fun c c' s t ε hc hc' hx => ?_⟩
  · rw [mfderiv_comp x (φ.contMDiff.mdifferentiable (by simp) _)
      (h.contMDiff.mdifferentiable (by simp) _)]
    exact ((φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (h.injective_mfderiv x)
  · rw [range_comp, h.range_eq]
    exact image_inter φ.injective
  · refine h.frame c c' s t ε hc hc' ?_
    have := hx.map_diffeomorph φ.symm hφ.diffeomorph_symm
    simpa [Function.comp_def, image_image] using this

end FloerAnalysis
