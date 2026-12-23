import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleFunctors
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory

/-!
# Whiskering and associators of bimodule functors

The bimodule functors between finite bimodule categories and their transformations are the same in
the proofs and in the official bicategory of finite bimodule categories. The bijection of the
transformations respects whiskering with a functor on either side and the associators.
-/

universe w v u

open CategoryTheory TensorCat
open FinBimodCat (toOtherTransformation)
open scoped Bicategory

namespace Published3.Links.BimoduleWhiskering

open BimoduleFunctors (functorEquiv)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N P Q : FinBimodCat k C D}

/-- **Whiskering** a bimodule transformation with a bimodule functor on the left is the left
whiskering of the bicategory of finite bimodule categories. -/
theorem toOtherTransformation_whiskerLeft (F : M ⟶ N) {G H : N ⟶ P} (η : G ⟶ H) :
    toOtherTransformation (F ◁ η) =
      Canon.BimoduleFunctor.whiskerLeft (functorEquiv F) (toOtherTransformation η) :=
  rfl

/-- **Whiskering** a bimodule transformation with a bimodule functor on the right is the right
whiskering of the bicategory of finite bimodule categories. -/
theorem toOtherTransformation_whiskerRight {F G : M ⟶ N} (η : F ⟶ G) (H : N ⟶ P) :
    toOtherTransformation (η ▷ H) =
      Canon.BimoduleFunctor.whiskerRight (toOtherTransformation η) (functorEquiv H) :=
  rfl

/-- **The associator** of bimodule functors is that of the bicategory of finite bimodule
categories, in both directions. -/
theorem toOtherTransformation_associator (F : M ⟶ N) (G : N ⟶ P) (H : P ⟶ Q) :
    toOtherTransformation (α_ F G H).hom =
        (Canon.BimoduleFunctor.associator (functorEquiv F) (functorEquiv G)
          (functorEquiv H)).hom ∧
      toOtherTransformation (α_ F G H).inv =
        (Canon.BimoduleFunctor.associator (functorEquiv F) (functorEquiv G)
          (functorEquiv H)).inv :=
  ⟨rfl, rfl⟩

end Published3.Links.BimoduleWhiskering
