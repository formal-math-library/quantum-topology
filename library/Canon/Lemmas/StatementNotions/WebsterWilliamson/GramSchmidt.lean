import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# The Gram–Schmidt process in families

The Gram–Schmidt process, with or without normalisation, takes a continuous family of linearly
independent tuples to a continuous family.
-/

open InnerProductSpace

noncomputable section

namespace WebsterWilliamson

variable {𝕜 E ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι] [TopologicalSpace X]

/-- The orthogonal tuple of independent vectors depends continuously on them. -/
theorem continuous_gramSchmidt {f : X → ι → E} (hf : Continuous f)
    (h : ∀ x, LinearIndependent 𝕜 (f x)) (i : ι) : Continuous fun x ↦ gramSchmidt 𝕜 (f x) i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  have hi := (continuous_apply i).comp hf
  simp_rw [gramSchmidt_def 𝕜 _ i, Submodule.starProjection_singleton]
  refine hi.sub (continuous_finsetSum _ fun j hj ↦ ?_)
  have hj := ih j (Finset.mem_Iio.1 hj)
  refine ((hj.inner hi).div₀ (RCLike.continuous_ofReal.comp (hj.norm.pow 2)) fun x ↦ ?_).smul hj
  simpa using gramSchmidt_ne_zero j (h x)

/-- The orthonormal tuple of independent vectors depends continuously on them. -/
theorem continuous_gramSchmidtNormed {f : X → ι → E} (hf : Continuous f)
    (h : ∀ x, LinearIndependent 𝕜 (f x)) (i : ι) :
    Continuous fun x ↦ gramSchmidtNormed 𝕜 (f x) i := by
  have hi := continuous_gramSchmidt hf h i
  refine ((RCLike.continuous_ofReal.comp hi.norm).inv₀ fun x ↦ ?_).smul hi
  simpa using gramSchmidt_ne_zero i (h x)

end WebsterWilliamson
