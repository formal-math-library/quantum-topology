/-
The stacking product at `A = -1` is the product of the skein algebra.
-/
import Canon.Skein.StackingProductNegOne
import Canon.Lemmas.Skein.BilinearOfLinks

/-!
# The stacking product at `A = -1` and the skein algebra

The stacking product of the skein module of a thickened surface at `A = -1`, the bilinear map
with prescribed values on the classes of framed links, is the product of the skein algebra of
the surface over the complex numbers at the parameter `-1`.
-/

open scoped Manifold ContDiff

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F)

/-- The stacking product at `A = -1` is the product `Skein.SkeinAlgebra.mul` of the skein algebra
of the surface, over the complex numbers at the parameter `-1`. -/
theorem stackingProductNegOne_eq_mul [T2Space F] : stackingProductNegOne o = mul o ℂ (-1) :=
  bilinear_ext o ℂ (-1) fun γ δ =>
    ((existsUnique_bilinear_ofSet_stack o ℂ (-1)).exists.choose_spec γ δ).trans
      ((mk_mul_mk o ℂ (-1) γ δ).trans
        (congrArg _ (FramedLink.ofSet_exp_union_neg_exp γ δ).symm)).symm

/-- The stacking product at `A = -1` of two elements is their product in the skein algebra. -/
theorem stackingProductNegOne_apply [T2Space F] (x y : SkeinAlgebra o ℂ (-1)) :
    stackingProductNegOne o x y = x * y := by
  rw [stackingProductNegOne_eq_mul]
  rfl

end Skein.SkeinAlgebra
