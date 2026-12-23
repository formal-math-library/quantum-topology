/-
The balanced transformations and relative tensor products of the proofs on the Morita theory of
tensor categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.TensorCat.RelativeDeligneTensorProduct

/-!
# Relative tensor products of the Morita theory

The balanced transformations of the proofs are the natural transformations that intertwine the
balancings, and a balanced functor of the proofs is a relative tensor product exactly when it
exhibits its target as the relative Deligne tensor product.

## Main results

* `Published3.Links.balancedTransformationEquiv`: balanced transformations between categories of
  `Pr`.
* `Published3.Links.balancedTransformationEquivHom`: balanced transformations between linear
  categories.
* `Published3.Links.isRelativeTensor_iff`: relative tensor products.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory

section Pr

variable {k : Type w} [CommRing k] {A M N E : Pr.{w, v, u} k} [MonoidalCategory A]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]

/-- The balanced transformations of the proofs are the natural transformations that intertwine
the balancings. -/
def balancedTransformationEquiv (F G : Canon.BalancedFunctor k A M N E) :
    Canon.BalancedTransformation F G ≃
      {η : F.toFunctor ⟶ G.toFunctor // Pr.IsBalancedNatTrans A η F.balance G.balance} where
  toFun η := ⟨η.toNatTrans, η.comm⟩
  invFun η := ⟨η.1, η.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Pr

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balanced transformations of the proofs are the morphisms of balanced functors, with the
same components. -/
def balancedTransformationEquivHom (F G : Canon.BalancedFunctor k C M N L) :
    Canon.BalancedTransformation F G ≃
      (TensorCat.BalancedFunctor.ofOther F ⟶ TensorCat.BalancedFunctor.ofOther G) where
  toFun η := { natTrans := η.toNatTrans, comm := η.comm }
  invFun η := { toNatTrans := η.natTrans, comm := η.comm }
  left_inv _ := rfl
  right_inv _ := rfl

end Linear

/-- A balanced functor of the proofs is a relative tensor product exactly when it exhibits its
target as the relative Deligne tensor product. -/
theorem isRelativeTensor_iff {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C]
    [MonoidalCategory C] {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] {P : Type (max u v)} [Category.{v} P] [Abelian P] [Linear k P]
    (B : Canon.BalancedFunctor k C M N P) :
    B.IsRelativeTensor ↔
      TensorCat.IsRelativeDeligneTensorProduct k (TensorCat.BalancedFunctor.ofOther B) := by
  have key (L : Type (max u v)) [Category.{v} L] [Abelian L] [Linear k L] :
      (TensorCat.BalancedFunctor.rightExactLinearEquivalence k P L).functor ⋙ B.postcomp L =
        (TensorCat.BalancedFunctor.ofOther B).postcompFunctor L ⋙
          (TensorCat.BalancedFunctor.otherEquivalence k C M N L).functor := rfl
  refine ⟨fun h => ⟨⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩, fun h L _ _ _ => ?_⟩
  · have := h L
    have : ((TensorCat.BalancedFunctor.ofOther B).postcompFunctor L ⋙
        (TensorCat.BalancedFunctor.otherEquivalence k C M N L).functor).IsEquivalence :=
      key L ▸ inferInstance
    exact Functor.isEquivalence_of_comp_right _
      (TensorCat.BalancedFunctor.otherEquivalence k C M N L).functor
  · have := h.2 L
    have : ((TensorCat.BalancedFunctor.rightExactLinearEquivalence k P L).functor ⋙
        B.postcomp L).IsEquivalence := (key L).symm ▸ inferInstance
    exact Functor.isEquivalence_of_comp_left
      (TensorCat.BalancedFunctor.rightExactLinearEquivalence k P L).functor _

end Published3.Links
