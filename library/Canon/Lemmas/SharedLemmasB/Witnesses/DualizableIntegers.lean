/-
A higher category whose objects are fully dualizable and that is not fully dualizable.
-/
import Canon.HigherCat.FullyDualizableCategory.Sanity

/-!
# Fully dualizable objects do not make a fully dualizable category

The integers with their order are a symmetric monoidal category, and an `(∞, 2)`-category with
identity 2-morphisms only. Each of its objects is the image of an object of the integers with
identity morphisms only, where all duals and adjoints exist, so it is fully dualizable. The morphism
`0 ≤ 1` has no adjoint, so the category is not.

## Main results

* `SharedLemmasB.forall_isFullyDualizable_and_not_isFullyDualizableCategory`
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace SharedLemmasB

/-- The integers with identity morphisms only, inside the integers with their order. -/
def ofDiscrete : DiscreteOrder (Multiplicative ℤ) →* Multiplicative ℤ where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **All objects of the ordered integers are fully dualizable, the category is not.** -/
theorem forall_isFullyDualizable_and_not_isFullyDualizableCategory :
    (∀ x, IsFullyDualizable (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) x) ∧
      ¬ IsFullyDualizableCategory (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) := by
  refine ⟨fun x => ?_,
    isSymmetricMonoidalComplete_and_not_isFullyDualizableCategory_int_extension.2⟩
  have hD := isFullyDualizableCategory_orderedGamma_discreteOrder_int_extension
  have hf : Monotone ofDiscrete := fun a b (h : a = b) => le_of_eq h
  let y : Multiplicative ℤ := orderedGamma.element x
  refine ⟨_, Functor.whiskerRight (orderedGamma.map ofDiscrete hf) (extensionFunctor 1),
    orderedGamma.object (M := DiscreteOrder (Multiplicative ℤ)) y, hD.1.1,
    ((isFullyDualizableCategory_iff_hasDuals _ Nat.two_pos).1 hD).2, ?_⟩
  have e := (orderedGamma.map_object ofDiscrete hf y).trans (orderedGamma.object_element x)
  exact (congrArg (IsEquivalentObj _ · x) e).mpr (IsEquivalentObj.refl _ x)

end SharedLemmasB
