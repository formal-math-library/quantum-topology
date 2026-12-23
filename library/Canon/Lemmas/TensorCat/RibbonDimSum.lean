import Canon.TensorCat.Modular
import Canon.Lemmas.Semisimple.HandlePower
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# Dimensions of direct sums and tensor products

The dimension with respect to an automorphism `θ` of the identity functor of a braided
monoidal category with duals (`TensorCat.ribbonDim`, and its scalar `TensorCat.ribbonScalarDim`
when the endomorphisms of the unit object are the scalars) is additive over finite biproducts;
for a twist it is multiplicative over tensor products, and for a ribbon structure it takes the
same value on an object and on its dual. Hence the dimension of `⨁ V i ⊗ (V i)*` is the sum of
the squares of the dimensions of the `V i`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- The dimension of a finite biproduct is the sum of the dimensions of the summands. -/
theorem ribbonDim_biproduct (θ : 𝟭 C ≅ 𝟭 C) {J : Type w} [Fintype J] (f : J → C)
    [HasBiproduct f] : ribbonDim θ (⨁ f) = ∑ j, ribbonDim θ (f j) :=
  ribbonDim_eq_sum_of_decomposition θ Finset.univ f (biproduct.π f) (biproduct.ι f)
    (Semisimple.sum_biproduct_π_comp_ι f) fun j _ => biproduct.ι_π_self f j

variable (k : Type*) [Field k] [Linear k C]
  (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hU

/-- The scalar dimension of a finite biproduct is the sum of the scalar dimensions of the
summands, when the endomorphisms of the unit object are the scalars. -/
theorem ribbonScalarDim_biproduct (θ : 𝟭 C ≅ 𝟭 C) {J : Type w} [Fintype J] (f : J → C)
    [HasBiproduct f] : ribbonScalarDim k θ (⨁ f) = ∑ j, ribbonScalarDim k θ (f j) := by
  rw [ribbonScalarDim, ribbonDim_biproduct, endScalar_sum hU]
  rfl

omit [MonoidalPreadditive C] in
/-- For a twist, the scalar dimension is multiplicative. -/
theorem IsTwist.ribbonScalarDim_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C) :
    ribbonScalarDim k θ (X ⊗ Y) = ribbonScalarDim k θ X * ribbonScalarDim k θ Y := by
  rw [ribbonScalarDim, ribbonDim_tensor hθ, endScalar_comp hU]
  rfl

/-- For a ribbon structure, the scalar dimension of `⨁ V i ⊗ W i`, where `W i` is a right dual
of `V i`, is the sum of the squares of the scalar dimensions of the `V i`. -/
theorem IsRibbon.ribbonScalarDim_biproduct_tensor_dual {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {J : Type w} [Fintype J] (V W : J → C) [∀ j, ExactPairing (V j) (W j)]
    [HasBiproduct fun j => V j ⊗ W j] :
    ribbonScalarDim k θ (⨁ fun j => V j ⊗ W j) = ∑ j, ribbonScalarDim k θ (V j) ^ 2 := by
  rw [ribbonScalarDim_biproduct k hU]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hθ.1.ribbonScalarDim_tensor k hU, sq]
  congr 1
  exact congrArg (endScalar k) (ribbonDim_eq_of_exactPairing hθ (V j) (W j))

end TensorCat
