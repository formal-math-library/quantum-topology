import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.TensorCat.Modular

/-!
# The dimensions of the pivotal structure of a twist

For a ribbon structure `θ` on a braided category, the dimensions of the spherical structure
`TensorCat.twistPivotal θ` are the dimensions with respect to `θ`
(`TensorCat.IsRibbon.scalarDim_twistPivotal`).
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a ribbon structure `θ`, the dimension of an object for the spherical structure `u ∘ θ`
is its dimension with respect to `θ`. -/
theorem IsRibbon.scalarDim_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    @PivotalCategoryB.scalarDim C _ _ _ k _ _ _ (twistPivotal θ h.1) X = ribbonScalarDim k θ X :=
  congrArg (endScalar k) (h.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 X)).symm

end TensorCat
