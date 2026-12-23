import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.CStarFusion

/-!
# Unitary fusion categories by norms

The positivity law of a unitary fusion category is that of a C*-category, so a unitary fusion
category is the same thing as a fusion category that is a C*-tensor category.

## Main results

* `TensorCat.isUnitaryFusion_iff_isCStarTensorCategory`
-/

universe v u

namespace TensorCat

open CategoryTheory

/-- **Unitary fusion categories by norms.** A fusion category with a dagger is a unitary fusion
category if and only if it is a C*-tensor category: the spaces of morphisms are complete for norms
with `‖f ≫ g‖ ≤ ‖f‖ ‖g‖` and `‖f ≫ f†‖ = ‖f‖²`, the dagger respects the tensor product, and the
constraints are unitary. -/
theorem isUnitaryFusion_iff_isCStarTensorCategory {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] :
    IsUnitaryFusion C ↔ IsCStarTensorCategory C :=
  ⟨fun _ => isCStarFusion_iff_isCStarTensorCategory.1 (FurtherNotions.isCStarFusion C), fun h =>
    (isCStarFusion_iff_isCStarTensorCategory.2 h).toIsUnitaryFusion⟩

end TensorCat
