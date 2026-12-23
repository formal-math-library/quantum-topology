import Canon.Other.Proofs.Category.BraidedModuleCategory
import Canon.Other.Proofs.Category.CoendAlgebra
import Canon.Other.Proofs.Category.InternalEndAlgebra

/-!
# The moment map of internal endomorphisms in a braided module category

In a braided module category the loop of an object around `N`, evaluated against the dual, gives a
map from the coend algebra to the algebra of internal endomorphisms of `N`.

## Main definitions

* `Canon.IsEndomorphismMomentMap`: the quantum moment map of an object of a braided module category.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]

/-- An algebra map from the coend algebra to an algebra `C` is the quantum moment map of `N`: `C` is
the algebra of internal endomorphisms of `N` and, evaluated on `N`, the pair of `V` lets `V` act and
loop once around `N`, then contracts it with its dual.


-/
def IsEndomorphismMomentMap (N : M) (C : Mon A) (F : CoendAlgebra A) (f : F.toMon ⟶ C) : Prop :=
  ∃ e : ((actionRight A N).op ⋙ yoneda.obj N).RepresentableBy C.X, IsCompositionRep e ∧
    ∀ (V : A) [HasRightDual V], (F.ι V ≫ f.hom) ⊵ₗ N ≫ internalEval e =
      (αₗ (Vᘁ : A) V N).hom ≫ (Vᘁ : A) ⊴ₗ (BraidedModuleCategory.loop V N).hom ≫
        (αₗ (Vᘁ : A) V N).inv ≫ ExactPairing.evaluation V (Vᘁ : A) ⊵ₗ N ≫ (λₗ[A] N).hom

end Canon

end
