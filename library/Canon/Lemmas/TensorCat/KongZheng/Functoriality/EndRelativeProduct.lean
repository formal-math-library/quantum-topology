/-
The endofunctor bimodule of a composite is the relative product of those of the factors.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralBraiding
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndUniversal

/-!
# The endofunctors of a composite as a relative product

* `TensorCat.FinBimodCat.Composite.nonempty_relativeProduct_endBimodule`: for semisimple
  bimodule categories over indecomposable multifusion categories and a composite `P` of `M`
  and `N`, the monoidal bimodule of endofunctors of `P` is the relative product of those of `M`
  and of `N`.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory CategoryTheory.Limits MonoidalCategory BalancedFunctor

open DrinfeldCenter (linearMonoidalCat)

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)
  [IsMultifusion k A.carrier] [IsMultifusion k B.carrier] [IsMultifusion k C.carrier]
  [IsSemisimple M.carrier] [IsSemisimple N.carrier] [IsSemisimple P.carrier]

include c in
/-- The bimodule of endofunctors of a composite is the relative product of the bimodules of
endofunctors of the factors. -/
theorem nonempty_relativeProduct_endBimodule (hA : MonoidalCategory.IsIndecomposable A.carrier)
    (hB : MonoidalCategory.IsIndecomposable B.carrier)
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hM : ∃ m : M.carrier, ¬ IsZero m) (hN : ∃ n : N.carrier, ¬ IsZero n)
    (hP : ∃ p : P.carrier, ¬ IsZero p) :
    Nonempty (CentralBimodule.RelativeProduct M.endBimodule N.endBimodule P.endBimodule) := ⟨{
  balanced := c.endBalancedFunctor c.isRightExactBilinear_endProdFunctor_of_isMultifusion
  isRelativeDeligneProduct :=
    c.isRelativeDeligneProduct_endBalancedFunctor hA hB hC hM hN hP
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
