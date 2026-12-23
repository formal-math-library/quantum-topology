/-
Over vector spaces a relative Deligne tensor product is a Deligne tensor product of the
underlying linear categories.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.RelativeDeligne
import Canon.TensorCat.TC.Composite
import Canon.TensorCat.TC.Vect

/-!
# Relative Deligne tensor products over vector spaces

Let finite-dimensional vector spaces over a field `k` act on the linear categories `M`, from
the right, and `N`, from the left, by actions that are right exact and linear in each
variable. Over vector spaces a balancing is no extra structure on a right exact bilinear
functor `M × N → L`: there is one (`TensorCat.FiniteModules.vectBalancedFunctor`), and every
natural transformation of balanced functors commutes with the balancings
(`TensorCat.FiniteModules.balancing_comm_of_natTrans`). So the functor that forgets the
balancing, from balanced functors to right exact bilinear functors, is an equivalence, and a
universal balanced functor is a universal right exact bilinear functor.

* `TensorCat.IsRelativeDeligneProduct.isDeligneTensorProduct_vect`: the functor of two
  variables under a relative Deligne tensor product over vector spaces is a Deligne tensor
  product.
* `TensorCat.FinBimodCat.Composite.isDeligneTensorProduct_vect`: the same for a composite of
  finite bimodule categories along the tensor category of vector spaces.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- **Over vector spaces a relative Deligne tensor product is a Deligne tensor product.** Let
finite-dimensional vector spaces over `k` act on `M` from the right and on `N` from the left,
both actions being right exact and linear in each variable. If the balanced functor
`T : M × N → P` is a relative Deligne tensor product over vector spaces, then its underlying
functor of two variables is a Deligne tensor product of `M` and `N`. -/
theorem IsRelativeDeligneProduct.isDeligneTensorProduct_vect
    {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction (FGModuleCat.{w} k) M]
    {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    {T : BalancedFunctor k (FGModuleCat.{w} k) M N P} (hT : IsRelativeDeligneProduct k T) :
    IsDeligneTensorProduct k T.functor where
  isRightExactBilinear := T.isRightExactBilinear
  abelian := hT.abelian
  isEquivalence L _ _ _ := by
    have := hT.isEquivalence L
    -- the two postcomposition functors agree after forgetting the balancings
    have hmap : ∀ {G G' : (rightExactLinear k P L).FullSubcategory} (θ : G ⟶ G'),
        ((T.postcompFunctor L).map θ).natTrans =
          ((postcompBilinear k L T.functor T.isRightExactBilinear).map θ).hom := fun _ => rfl
    refine
      { faithful := ⟨fun {G G'} {θ θ'} h => ?_⟩
        full := ⟨fun {G G'} β => ?_⟩
        essSurj := ⟨fun F => ?_⟩ }
    · refine (T.postcompFunctor L).map_injective (BalancedFunctor.Hom.ext ?_)
      rw [hmap, hmap, h]
    · -- every transformation of the underlying functors is balanced
      obtain ⟨θ, hθ⟩ := (T.postcompFunctor L).map_surjective
        (⟨β.hom, FiniteModules.balancing_comm_of_natTrans (S := k) hM
          ((T.postcompFunctor L).obj G) ((T.postcompFunctor L).obj G') β.hom⟩ :
          (T.postcompFunctor L).obj G ⟶ (T.postcompFunctor L).obj G')
      exact ⟨θ, ObjectProperty.hom_ext _ ((hmap θ).symm.trans (congrArg (·.natTrans) hθ))⟩
    · -- every right exact bilinear functor has a balancing
      obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := T.postcompFunctor L)
        (FiniteModules.vectBalancedFunctor hM hN F.property)
      exact ⟨G, ⟨ObjectProperty.isoMk _ (BalancedFunctor.functorIso e)⟩⟩

/-- **A composite along vector spaces is a Deligne tensor product.** Let `M` be a finite
bimodule category from `A` to the finite tensor category of finite-dimensional vector spaces
over `k` and `N` one from vector spaces to `B`. Then the universal functor `M × N → P` of
every composite `P` of the two is a Deligne tensor product of the underlying linear
categories. -/
theorem FinBimodCat.Composite.isDeligneTensorProduct_vect
    {A B : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A (FinTensorCat.vect k)}
    {N : FinBimodCat k (FinTensorCat.vect k) B} {P : FinBimodCat k A B}
    (c : FinBimodCat.Composite M N P) : IsDeligneTensorProduct k c.functor.functor := by
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  exact IsRelativeDeligneProduct.isDeligneTensorProduct_vect (M := M.carrier) (N := N.carrier)
    (P := P.carrier) M.rightAction_bilinear N.leftAction_bilinear c.isRelativeDeligneProduct

end TensorCat
