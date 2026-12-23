/-
The immersion criterion for manifolds with boundary over the model `ℝⁿ × [0, ∞)`.
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Back
import Canon.Lemmas.Manifold.HalfSpaceImmersion

/-!
# Immersions of manifolds with boundary over a product model

The charts of the total space of a cobordism take their values in `ℝⁿ × [0, ∞)`.  Also for this
model a smooth map with injective differentials is an immersion.

## Main results

* `Manifold.IsImmersion.comp_diffeomorph_of_model`: an immersion read through a change of the model.
* `Manifold.isSmoothEmbedding_collar_of_injective_mfderiv`: the embedding criterion.
-/

open Set Function Bordism.HQFTBridge
open scoped Manifold ContDiff

namespace Manifold

section Model

variable {E E' F H H' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace H'] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {J : ModelWithCorners ℝ F G} {M M' N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N] [ChartedSpace G N] {k : ℕ∞ω} [IsManifold I k M]

/-- An immersion stays one when its source is read through a diffeomorphism to a manifold over
another model, which a linear map identifies with the first one. -/
theorem IsImmersion.comp_diffeomorph_of_model {f : M' → N} (hf : IsImmersion I' J k f)
    (φ : Diffeomorph I I' M M' k) (η : H ≃ₜ H') (L : E ≃L[ℝ] E') (hη : ∀ x, I' (η x) = L (I x)) :
    IsImmersion I J k (f ∘ φ) := by
  obtain ⟨K, _, _, hK⟩ := hf
  refine ⟨K, inferInstance, inferInstance, fun x => ?_⟩
  have h := hK (φ x)
  have h1 : ContMDiff I I' k η := contMDiff_of_intertwine hη k
  have h2 : ContMDiff I' I k η.symm := contMDiff_of_intertwine (φ := η.symm) (L := L.symm)
    (intertwine_symm hη) k
  let c : OpenPartialHomeomorph M H := φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.domChart ≫ₕ
    η.symm.toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas I k M := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact h2.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        φ.contMDiff.contMDiffOn fun y hy => by simpa [c] using hy)
    · exact φ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
          h1.contMDiffOn fun y hy => by simpa [c] using hy)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (h.continuousAt.comp φ.continuous.continuousAt)
    ((L.prodCongr (.refl ℝ K)).trans h.equiv) c h.codChart
    (by simpa [c] using h.mem_domChart_source) h.mem_codChart_source hc h.codChart_mem_maximalAtlas ?_
  intro z hz
  obtain ⟨w, rfl⟩ : z ∈ range I := by
    rw [OpenPartialHomeomorph.extend_target] at hz
    exact hz.2
  have hw : η w ∈ h.domChart.target := by simpa [c] using hz
  have hm : L (I w) ∈ (h.domChart.extend I').target := by
    rw [OpenPartialHomeomorph.extend_target, ← hη]
    exact ⟨by simpa using hw, mem_range_self _⟩
  have h3 := h.writtenInCharts hm
  simp only [comp_apply, ← hη, OpenPartialHomeomorph.extend_coe_symm, I'.left_inv] at h3
  simp [c, ← hη, ← h3]

end Model

variable {n : ℕ} {W N : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- **Embedding criterion.** An injective smooth map with injective differentials from a compact
manifold with boundary into a Hausdorff manifold without boundary is a smooth embedding. -/
theorem isSmoothEmbedding_collar_of_injective_mfderiv [CompactSpace W] [T2Space N]
    (hn : n + 1 ≤ Module.finrank ℝ E) {f : W → N}
    (hf : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ f) (hf' : Injective f)
    (hd : ∀ x, Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) f x)) :
    IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ f := by
  let φ := unrechartedDiffeomorph n W ∞
  have hg : IsImmersion (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (f ∘ φ.symm) := by
    refine HalfSpace.isImmersion_of_injective_mfderiv hn (hf.comp φ.symm.contMDiff) fun x => ?_
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
      (φ.symm.contMDiff.mdifferentiableAt (by simp))]
    exact (hd _).comp (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  exact ⟨hg.comp_diffeomorph_of_model φ (rechartHomeomorph n).symm (rechartCLE n).symm
    (intertwine_symm (model_rechartHomeomorph n)),
    (hf.continuous.isClosedEmbedding hf').isEmbedding⟩

end Manifold
