/-
The endofunctor bimodule of a composite is the relative product of those of the factors.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralBraiding
import Canon.Lemmas.TensorCat.KongZheng.General.EndUniversal

/-!
# The endofunctors of a composite as a relative product

* `TensorCat.FinBimodCat.Composite.nonempty_relativeProduct_endBimodule_of_isIndecomposable`: for a
  composite `P` of `M` and `N` over an indecomposable category, the monoidal bimodule of
  endofunctors of `P` is the relative product of those of `M` and of `N`.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open DrinfeldCenter (linearMonoidalCat)

universe w v

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

/-- The bimodule of endofunctors of a composite over an indecomposable category is the relative
product of the bimodules of endofunctors of the factors. -/
theorem nonempty_relativeProduct_endBimodule_of_isIndecomposable {k : Type w} [Field k]
    [IsAlgClosed k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
    {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)
    [IsFiniteAbelian k (linearMonoidalCat k B.carrier)]
    (hB : MonoidalCategory.IsIndecomposable B.carrier) :
    Nonempty (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule P.endBimodule) := by
  have := M.isFiniteAbelian_endCat
  have := N.isFiniteAbelian_endCat
  have := P.isFiniteAbelian_endCat
  have h := c.isRightExactBilinear_endProdFunctor_of_isLocallyFinite
  exact ⟨{
    balanced := c.endBalancedFunctor h
    isRelativeDeligneProduct :=
      c.isRelativeDeligneProduct_endBalancedFunctor_of_isIndecomposable hB h
    monoidal := c.endProdMonoidal
    balancing_tensor_left x₁ x₂ b y₁ y₂ := by
      erw [uncurry_endProdFunctor_map, uncurry_endProdFunctor_map]
      exact congrArg (mopFunctor (EndMonoidal P)).map
        (c.endBalancing_tensor_left x₁.unmop x₂.unmop b y₁.unmop y₂.unmop _
          (braid_right_app x₁ x₂ b) _ (fun _ => rfl))
    balancing_tensor_right x₁ x₂ b y₁ y₂ := by
      erw [uncurry_endProdFunctor_map, uncurry_endProdFunctor_map]
      exact congrArg (mopFunctor (EndMonoidal P)).map
        (c.endBalancing_tensor_right x₁.unmop x₂.unmop b y₁.unmop y₂.unmop _
          (fun _ => rfl) _ (braid_left_app y₁ y₂ b))
    centralIso := c.endCentralIso
    centralIso_isMonoidal := c.isMonoidal_endCentralIso
    centralIso_halfBraiding p x y := c.endCentralIso_halfBraiding p x y }⟩

end TensorCat.FinBimodCat.Composite
