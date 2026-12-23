import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleFunctors
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport

/-!
# Isomorphisms of bimodule functors

The bimodule functors of the proofs are the 1-morphisms of the official bicategory of finite
bimodule categories.  An isomorphism between two of them is an invertible 2-morphism.  The proofs
make one from an isomorphism of the underlying functors that is compatible with both actions.

## Main definition

* `Published3.Links.BimoduleIsomorphisms.isoEquiv`: the bijection between the isomorphisms.

## Main result

* `Published3.Links.BimoduleIsomorphisms.isoEquiv_symm_isoOfNatIso`: the 2-morphism of a natural
  isomorphism.
-/

universe w v u

open CategoryTheory TensorCat MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Published3.Links.BimoduleIsomorphisms

open BimoduleFunctors (functorEquiv)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- The isomorphisms between two bimodule functors are the invertible 2-morphisms of the bicategory
of finite bimodule categories. -/
noncomputable def isoEquiv (F G : M ⟶ N) : (F ≅ G) ≃ (functorEquiv F ≅ functorEquiv G) where
  toFun e :=
    { hom := FinBimodCat.toOtherTransformation e.hom
      inv := FinBimodCat.toOtherTransformation e.inv
      hom_inv_id := congrArg FinBimodCat.toOtherTransformation e.hom_inv_id
      inv_hom_id := congrArg FinBimodCat.toOtherTransformation e.inv_hom_id }
  invFun e :=
    { hom := FinBimodCat.toOtherTransformation.symm e.hom
      inv := FinBimodCat.toOtherTransformation.symm e.inv
      hom_inv_id := FinBimodCat.toOtherTransformation.injective e.hom_inv_id
      inv_hom_id := FinBimodCat.toOtherTransformation.injective e.inv_hom_id }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The isomorphism of a natural isomorphism** that is compatible with both actions is the
invertible 2-morphism with this natural isomorphism. -/
theorem isoEquiv_symm_isoOfNatIso {F G : M ⟶ N}
    (i : (functorEquiv F).toFunctor ≅ (functorEquiv G).toFunctor)
    (hl : ∀ c m, μₗ (functorEquiv F).toFunctor c m ≫ i.hom.app (c ⊙ₗ m) =
      c ⊴ₗ i.hom.app m ≫ μₗ (functorEquiv G).toFunctor c m)
    (hr : ∀ m d, μᵣ (functorEquiv F).toFunctor m d ≫ i.hom.app (m ⊙ᵣ d) =
      i.hom.app m ⊵ᵣ d ≫ μᵣ (functorEquiv G).toFunctor m d) :
    ((isoEquiv F G).symm (Canon.BimoduleFunctor.isoOfNatIso i hl hr)).hom.1 = i.hom :=
  rfl

end Published3.Links.BimoduleIsomorphisms
