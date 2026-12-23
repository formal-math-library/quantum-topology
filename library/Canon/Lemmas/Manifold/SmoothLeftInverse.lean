/-
Smooth embeddings from smooth left inverses.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Smooth embeddings from smooth left inverses

A smooth map with a smooth left inverse on an open set containing its image is a smooth embedding.

## Main results

* `Manifold.isSmoothEmbedding_of_contMDiffOn_leftInverse`: for manifolds modelled on vector spaces;
* `Manifold.isSmoothEmbedding_prod_of_contMDiffOn_leftInverse`: from a product manifold;
* `Manifold.isSmoothEmbedding_prod_prod_of_contMDiffOn_leftInverse`: between product manifolds.
-/

open Function Topology
open scoped Manifold ContDiff

namespace Manifold

/-- A smooth map with a smooth left inverse on an open set containing its image is a smooth
embedding. -/
theorem isSmoothEmbedding_of_contMDiffOn_leftInverse {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E' N] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E') n N] (hn : n ≠ 0) {f : M → N} {g : N → M} {U : Set N} (hU : IsOpen U)
    (hfU : ∀ x, f x ∈ U) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n f)
    (hg : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) n g U) (hgf : ∀ x, g (f x) = x) :
    IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') n f := by
  refine ⟨isImmersion_of_injective_mfderiv hn hf fun x => ?_, ?_⟩
  · have h := mfderiv_comp x
      (((hg _ (hfU x)).contMDiffAt (hU.mem_nhds (hfU x))).mdifferentiableAt hn)
      (hf.mdifferentiableAt hn)
    rw [show g ∘ f = id from funext hgf, mfderiv_id] at h
    exact Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) g (f x))
      fun v => (DFunLike.congr_fun h v).symm
  · let f' : M → U := fun x => ⟨f x, hfU x⟩
    exact IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding (f := fun w : U => g w)
      (g := f') hgf hg.continuousOn.domRestrict (hf.continuous.subtype_mk _))

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace (ModelProd E₁ E₂) M] [TopologicalSpace N]
  {n : ℕ∞ω} [hM : IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) n M] {f : M → N} {g : N → M} {U : Set N}

/-- A smooth map from a product manifold with a smooth left inverse on an open set containing its
image is a smooth embedding. -/
theorem isSmoothEmbedding_prod_of_contMDiffOn_leftInverse {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') n N]
    (hn : n ≠ 0) (hU : IsOpen U) (hfU : ∀ x, f x ∈ U)
    (hf : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E') n f)
    (hg : ContMDiffOn 𝓘(ℝ, E') (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) n g U) (hgf : ∀ x, g (f x) = x) :
    IsSmoothEmbedding (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E') n f := by
  simp only [← modelWithCornersSelf_prod] at hM hf hg ⊢
  let : ChartedSpace (E₁ × E₂) M := ‹ChartedSpace (ModelProd E₁ E₂) M›
  have : IsManifold 𝓘(ℝ, E₁ × E₂) n M := hM
  exact isSmoothEmbedding_of_contMDiffOn_leftInverse (E := E₁ × E₂) hn hU hfU hf hg hgf

/-- A smooth map between product manifolds with a smooth left inverse on an open set containing its
image is a smooth embedding. -/
theorem isSmoothEmbedding_prod_prod_of_contMDiffOn_leftInverse {E₃ E₄ : Type*}
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] [NormedAddCommGroup E₄]
    [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] [ChartedSpace (ModelProd E₃ E₄) N]
    [hN : IsManifold (𝓘(ℝ, E₃).prod 𝓘(ℝ, E₄)) n N] (hn : n ≠ 0) (hU : IsOpen U)
    (hfU : ∀ x, f x ∈ U)
    (hf : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₃).prod 𝓘(ℝ, E₄)) n f)
    (hg : ContMDiffOn (𝓘(ℝ, E₃).prod 𝓘(ℝ, E₄)) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) n g U)
    (hgf : ∀ x, g (f x) = x) :
    IsSmoothEmbedding (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₃).prod 𝓘(ℝ, E₄)) n f := by
  simp only [← modelWithCornersSelf_prod] at hN hf hg ⊢
  let : ChartedSpace (E₃ × E₄) N := ‹ChartedSpace (ModelProd E₃ E₄) N›
  have : IsManifold 𝓘(ℝ, E₃ × E₄) n N := hN
  simp only [modelWithCornersSelf_prod (E := E₁)] at hf hg ⊢
  exact isSmoothEmbedding_prod_of_contMDiffOn_leftInverse (E' := E₃ × E₄) hn hU hfU hf hg hgf

end Manifold
