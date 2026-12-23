/-
The unitors of bimodule functors in the proofs are those of the official bicategory.
-/
import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleFunctors
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HomCategory

/-!
# The unitors of bimodule functors

The composites of a bimodule functor with the identities are isomorphic to this functor by the
identity transformation, in the proofs and in the official bicategory of finite bimodule categories.
-/

universe w v u

open CategoryTheory TensorCat Bicategory
open Published3.Links.BimoduleFunctors (functorEquiv)

namespace Published3.Links.BimoduleLeftUnitor

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- **The left unitor of a bimodule functor** in the proofs is the left unitor in the bicategory of
finite bimodule categories, in both directions. -/
theorem leftUnitor_eq (F : M ⟶ N) :
    (Canon.BimoduleFunctor.leftUnitor (functorEquiv F)).hom =
        FinBimodCat.toOtherTransformation (λ_ F).hom ∧
      (Canon.BimoduleFunctor.leftUnitor (functorEquiv F)).inv =
        FinBimodCat.toOtherTransformation (λ_ F).inv :=
  ⟨rfl, rfl⟩

/-- **The right unitor of a bimodule functor** in the proofs is the right unitor in the bicategory
of finite bimodule categories, in both directions. -/
theorem rightUnitor_eq (F : M ⟶ N) :
    (Canon.BimoduleFunctor.rightUnitor (functorEquiv F)).hom =
        FinBimodCat.toOtherTransformation (ρ_ F).hom ∧
      (Canon.BimoduleFunctor.rightUnitor (functorEquiv F)).inv =
        FinBimodCat.toOtherTransformation (ρ_ F).inv :=
  ⟨rfl, rfl⟩

end Published3.Links.BimoduleLeftUnitor
