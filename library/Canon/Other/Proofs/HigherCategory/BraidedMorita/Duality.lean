import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product

/-!
# Duals of braided tensor categories

A dual of a braided tensor category `A` in the symmetric monoidal Morita 4-category is a braided
tensor category `D` with an evaluation out of the product of `A` and `D`, a coevaluation into the
product of `D` and `A`, and the two zigzag identities up to equivalence of 1-morphisms.

An algebra over a product is the same as one with a central structure for each factor, so the
evaluation is also a 1-morphism from `A` to the braiding reverse of `D` and the coevaluation one
in the other direction. The zigzag identities say that these two are inverse to each other.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v v' u u'

variable {k : Type w} [CommRing k]

namespace CentralAlgebra

variable {A B : BraidedTensorCat.{w, v, u} k}

/-- The monoidal functor from pairs of objects of `A` and `B` to the centre of an `A`-`B`-central
algebra: the tensor product of the two central functors, whose images centralize each other. -/
noncomputable abbrev pairFunctor (C : CentralAlgebra A B) :
    A.carrier × B.carrier ⥤ DrinfeldCenter C.carrier :=
  C.central.left.prod C.central.right ⋙ tensor (DrinfeldCenter C.carrier)

end CentralAlgebra

section

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {P : Type u} [Category.{v} P] [MonoidalCategory P]
  {E : Type u'} [Category.{v'} E] [MonoidalCategory E]
  {E' : Type u'} [Category.{v'} E'] [MonoidalCategory E']

/-- The central functor `G` of the product `P` in `E'` restricts along `box` to the central
functor `F` of pairs in `E`: a monoidal equivalence `e : E ⥤ E'` and a monoidal isomorphism carry
the half-braidings of `F` to those of `G ∘ box`. This is how one tensor category is at the same time
an algebra over a product and one with a central functor for each factor. -/
def IsCentralFlip (box : X ⥤ P) [box.Monoidal] (F : X ⥤ DrinfeldCenter E) [F.Monoidal]
    (G : P ⥤ DrinfeldCenter E') [G.Monoidal] : Prop :=
  ∃ (e : E ⥤ E') (_ : e.Monoidal) (_ : e.IsEquivalence)
    (θ : F ⋙ DrinfeldCenter.forget E ⋙ e ≅ box ⋙ G ⋙ DrinfeldCenter.forget E')
    (_ : NatTrans.IsMonoidal θ.hom),
    ∀ (x : X) (m : E),
      μ e (F.obj x).1 m ≫ e.map ((F.obj x).2.β m).hom ≫ δ e m (F.obj x).1 ≫
          e.obj m ◁ θ.hom.app x =
        θ.hom.app x ▷ e.obj m ≫ ((G.obj (box.obj x)).2.β (e.obj m)).hom

end

/-- A dual of a braided tensor category `A`: a braided tensor category `dual`, products
`A ⊠ dual` and `dual ⊠ A`, an evaluation from the first to the unit and a coevaluation from the
unit to the second, each also given over the factors, and the two zigzags up to equivalence of
1-morphisms.


-/
structure BraidedDuality (A : BraidedTensorCat.{w, w, w + 1} k) where
  /-- The dual. -/
  dual : BraidedTensorCat.{w, w, w + 1} k
  /-- The product of `A` and the dual. -/
  evSource : BraidedTensorCat.{w, w, w + 1} k
  /-- It is a product. -/
  evSourceProduct : BraidedTensorCatProduct A dual evSource
  /-- The product of the dual and `A`. -/
  coevTarget : BraidedTensorCat.{w, w, w + 1} k
  /-- It is a product. -/
  coevTargetProduct : BraidedTensorCatProduct dual A coevTarget
  /-- The evaluation. -/
  ev : CentralAlgebra evSource (BraidedTensorCat.vect k)
  /-- The coevaluation. -/
  coev : CentralAlgebra (BraidedTensorCat.vect k) coevTarget
  /-- The evaluation over the factors. -/
  evFactors : CentralAlgebra A dual.rev
  /-- The coevaluation over the factors. -/
  coevFactors : CentralAlgebra dual.rev A
  evFlip : IsCentralFlip evSourceProduct.box evFactors.pairFunctor ev.central.left
  coevFlip : IsCentralFlip coevTargetProduct.box coevFactors.pairFunctor coev.central.right
  /-- The composite of evaluation and coevaluation at `A`. -/
  zigzagComposite : CentralAlgebra A A
  /-- It is a composite. -/
  zigzagComposition : CentralAlgebraComposition evFactors coevFactors zigzagComposite
  /-- The zigzag at `A`. -/
  zigzag : CentralAlgebraEquivalence zigzagComposite (CentralAlgebra.id A)
  /-- The composite of coevaluation and evaluation at the dual. -/
  zigzagDualComposite : CentralAlgebra dual.rev dual.rev
  /-- It is a composite. -/
  zigzagDualComposition : CentralAlgebraComposition coevFactors evFactors zigzagDualComposite
  /-- The zigzag at the dual. -/
  zigzagDual : CentralAlgebraEquivalence zigzagDualComposite (CentralAlgebra.id dual.rev)

/-- A braided tensor category has a dual in the Morita 4-category.


-/
def BraidedTensorCat.HasDual (A : BraidedTensorCat.{w, w, w + 1} k) : Prop :=
  Nonempty (BraidedDuality A)

end Canon
