/-
Embeddings of spaces in the plane.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Embeddings in the plane

## Main results

* `Published5.exists_isEmbedding_of_sphere`: a space that embeds in the sphere without one of its
  points embeds in the plane.
* `Published5.exists_isEmbedding_of_polar`: a compact space on which a positive function and an angle
  are coordinates embeds in the plane.
-/

open Metric Set Topology

namespace Published5

/-- A space that embeds in the sphere without one of its points embeds in the plane. -/
theorem exists_isEmbedding_of_sphere {S : Type*} [TopologicalSpace S]
    {f : S → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hf : IsEmbedding f)
    {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : v ∉ range f) :
    ∃ g : S → ℂ, IsEmbedding g := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmem : ∀ x, f x ∈ (stereographic' 2 v).source := fun x => by
    rw [stereographic'_source]
    exact fun h => hv ⟨x, h⟩
  have h1 : IsEmbedding fun x => (⟨f x, hmem x⟩ : (stereographic' 2 v).source) :=
    IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf
  exact ⟨_, Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isEmbedding.comp
    ((stereographic' 2 v).isOpenEmbedding_restrict.isEmbedding.comp h1)⟩

/-- A compact space on which a positive function and an angle are coordinates embeds in the plane. -/
theorem exists_isEmbedding_of_polar {S : Type*} [TopologicalSpace S] [CompactSpace S] {r : S → ℝ}
    {z : S → Circle} (hr : Continuous r) (hz : Continuous z) (h0 : ∀ x, 0 < r x)
    (h : ∀ x y, r x = r y → z x = z y → x = y) : ∃ f : S → ℂ, IsEmbedding f := by
  have hcont : Continuous fun x => (r x : ℂ) * (z x : ℂ) := by fun_prop
  refine ⟨_, (hcont.isClosedEmbedding fun x y hxy => ?_).isEmbedding⟩
  have hxy' : (r x : ℂ) * (z x : ℂ) = (r y : ℂ) * (z y : ℂ) := hxy
  have h1 : r x = r y := by
    have h2 := congrArg norm hxy'
    rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (h0 x).le, Real.norm_of_nonneg (h0 y).le] at h2
  refine h x y h1 (Circle.ext ?_)
  rw [h1] at hxy'
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h0 y).ne') hxy'

end Published5
