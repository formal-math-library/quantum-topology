import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleFunctors
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleCode

/-!
# Composition of bimodule functors on both sides

A bimodule functor before and one after carry the bimodule functors between two bimodule categories
to those between two others.  In the official bicategory of finite bimodule categories this is
composition on both sides, and whiskering on both sides for the transformations.
-/

universe w v u

open CategoryTheory TensorCat
open FinBimodCat (toOtherTransformation)
open scoped Bicategory

namespace Published3.Links.BimoduleConjugation

open BimoduleFunctors (functorEquiv)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M M' N N' : FinBimodCat k C D}
  (P : M' ⟶ M) (Q : N ⟶ N')

/-- **Composition on both sides** of a bimodule functor is that of the bicategory of finite bimodule
categories. -/
theorem conjugate_obj (F : M ⟶ N) :
    (Canon.BimoduleFunctor.conjugate (functorEquiv P) (functorEquiv Q)).obj (functorEquiv F) =
      functorEquiv ((P ≫ F) ≫ Q) :=
  rfl

/-- **Whiskering on both sides** of a bimodule transformation is that of the bicategory of finite
bimodule categories. -/
theorem conjugate_map {F G : M ⟶ N} (η : F ⟶ G) :
    (Canon.BimoduleFunctor.conjugate (functorEquiv P) (functorEquiv Q)).map
        (toOtherTransformation η) = toOtherTransformation ((P ◁ η) ▷ Q) :=
  rfl

end Published3.Links.BimoduleConjugation
