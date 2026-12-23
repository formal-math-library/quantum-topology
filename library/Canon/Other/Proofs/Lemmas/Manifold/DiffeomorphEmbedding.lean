import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth embeddings composed with diffeomorphisms

## Main results

* `Canon.isSmoothEmbedding_diffeomorph_comp`, `Canon.isSmoothEmbedding_comp_diffeomorph`: a
  smooth embedding followed or preceded by a diffeomorphism is a smooth embedding.
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- A smooth embedding followed by a diffeomorphism of the target is a smooth embedding. -/
theorem isSmoothEmbedding_diffeomorph_comp {f : M → N} (hf : Manifold.IsSmoothEmbedding I J ∞ f)
    (T : N ≃ₘ⟮J, J⟯ N) : Manifold.IsSmoothEmbedding I J ∞ (T ∘ f) := by
  have hi := hf.isImmersion.isImmersionOfComplement_complement
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := hf.isImmersion.complement) fun x => ?_,
    T.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  have h := hi x
  have hT : T.toHomeomorph.symm.toOpenPartialHomeomorph ≫ₕ h.codChart ∈
      IsManifold.maximalAtlas J ∞ N :=
    (T.toHomeomorph.symm.toOpenPartialHomeomorph ≫ₕ h.codChart).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        T.symm.contMDiff.contMDiffOn fun _ hy => hy.2)
      (T.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono fun _ hy => hy.1))
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (T.continuous.comp hf.isEmbedding.continuous).continuousAt h.equiv h.domChart
    (T.toHomeomorph.symm.toOpenPartialHomeomorph ≫ₕ h.codChart) h.mem_domChart_source
    ⟨mem_univ _, by simpa using h.mem_codChart_source⟩ h.domChart_mem_maximalAtlas hT fun u hu => ?_
  simpa [comp_def, OpenPartialHomeomorph.extend] using h.writtenInCharts hu

omit [IsManifold J ∞ N] in
/-- A diffeomorphism followed by a smooth embedding is a smooth embedding. -/
theorem isSmoothEmbedding_comp_diffeomorph {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] {f : M → N} (hf : Manifold.IsSmoothEmbedding I J ∞ f) (T : M' ≃ₘ⟮I, I⟯ M) :
    Manifold.IsSmoothEmbedding I J ∞ (f ∘ T) := by
  have hi := hf.isImmersion.isImmersionOfComplement_complement
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := hf.isImmersion.complement) fun x => ?_,
    hf.isEmbedding.comp T.toHomeomorph.isEmbedding⟩
  have h := hi (T x)
  have hT : T.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.domChart ∈
      IsManifold.maximalAtlas I ∞ M' :=
    (T.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.domChart).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        T.contMDiff.contMDiffOn fun _ hy => hy.2)
      (T.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono fun _ hy => hy.1))
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (hf.isEmbedding.continuous.comp T.continuous).continuousAt h.equiv
    (T.toHomeomorph.toOpenPartialHomeomorph ≫ₕ h.domChart) h.codChart
    ⟨mem_univ _, h.mem_domChart_source⟩ h.mem_codChart_source hT h.codChart_mem_maximalAtlas
    fun u hu => ?_
  simpa [comp_def, OpenPartialHomeomorph.extend] using
    h.writtenInCharts (by simpa [OpenPartialHomeomorph.extend] using hu)

end Canon
