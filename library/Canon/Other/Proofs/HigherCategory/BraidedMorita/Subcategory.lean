import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.HigherCategory.BraidedMorita.InducedFunctor

/-!
# Sub-4-categories of the Morita 4-category of braided tensor categories

A collection of cells of the Morita 4-category of braided tensor categories is given by its
objects, 1-morphisms, 2-morphisms and 3-morphisms, all transformations between the latter being
kept. It is a sub-4-category when it is closed under units, identities, composition at each level
and the monoidal product. Braided fusion categories, multifusion algebras, finite semisimple
bimodules and compact-preserving functors form such a collection.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable (k : Type w) [Field k]

/-- Some of the objects, 1-morphisms, 2-morphisms and 3-morphisms of the Morita 4-category of
braided tensor categories over `k`, all transformations between the chosen 3-morphisms being kept.
Being closed under units, composition and products is the separate property `IsClosed`.

-/
structure BraidedMoritaCells where
  /-- The objects. -/
  object : BraidedTensorCat.{w, w, w + 1} k → Prop
  /-- The 1-morphisms. -/
  algebra : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, CentralAlgebra A B → Prop
  /-- The 2-morphisms. -/
  bimodule : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k} {C D : CentralAlgebra A B},
    CenteredBimodule C D → Prop
  /-- The 3-morphisms. -/
  functor : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k} {C D : CentralAlgebra A B}
    {M N : CenteredBimodule C D}, CenteredBimodule.Hom M N → Prop

namespace BraidedMoritaCells

/-- The collection of braided fusion categories, multifusion central algebras, finite semisimple
centred bimodules and compact-preserving functors.


-/
def braidedFusion : BraidedMoritaCells k where
  object A := A.IsBraidedFusion
  algebra C := C.IsMultifusion
  bimodule M := M.IsFiniteSemisimple
  functor F := IsCompactPreserving F.functor.toFunctor

variable {k}

/-- A collection of cells is a sub-4-category closed under the monoidal product: it contains the
unit and the identities, and at each level a composite or product of cells of the collection
exists and each one belongs to it.


-/
structure IsClosed (S : BraidedMoritaCells k) : Prop where
  /-- The unit is an object. -/
  unit : S.object (BraidedTensorCat.vect k)
  /-- The identity of an object is a 1-morphism. -/
  id_algebra : ∀ A : BraidedTensorCat.{w, w, w + 1} k, S.object A →
    S.algebra (CentralAlgebra.id A)
  /-- The identity bimodule of a 1-morphism is a 2-morphism. -/
  id_bimodule : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object B → ∀ C : CentralAlgebra A B, S.algebra C →
      S.bimodule C.identityBimodule
  /-- The identity functor of a bimodule of the collection. -/
  id_functor : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A → S.object B →
    ∀ {C D : CentralAlgebra A B}, S.algebra C → S.algebra D →
      ∀ M : CenteredBimodule C D, S.bimodule M →
        ∃ H : CenteredBimodule.Hom M M,
          H.functor = BimoduleFunctor.id k C.carrier D.carrier M.carrier ∧ S.functor H
  /-- Products of objects. -/
  product : ∀ A B : BraidedTensorCat.{w, w, w + 1} k, S.object A → S.object B →
    (∃ P, Nonempty (BraidedTensorCatProduct A B P) ∧ S.object P) ∧
      ∀ P, Nonempty (BraidedTensorCatProduct A B P) → S.object P
  /-- Composites of 1-morphisms. -/
  algebra_comp : ∀ {A B E : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object B → S.object E → ∀ (C : CentralAlgebra A B) (D : CentralAlgebra B E),
      S.algebra C → S.algebra D →
      (∃ T, Nonempty (CentralAlgebraComposition C D T) ∧ S.algebra T) ∧
        ∀ T, Nonempty (CentralAlgebraComposition C D T) → S.algebra T
  /-- Products of 1-morphisms. -/
  algebra_product : ∀ {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object A' → S.object B → S.object B' →
    ∀ (πA : BraidedTensorCatProduct A A' PA) (πB : BraidedTensorCatProduct B B' PB)
      (C : CentralAlgebra A B) (D : CentralAlgebra A' B'), S.algebra C → S.algebra D →
      (∃ E, Nonempty (CentralAlgebraProduct πA πB C D E) ∧ S.algebra E) ∧
        ∀ E, Nonempty (CentralAlgebraProduct πA πB C D E) → S.algebra E
  /-- Vertical composites of 2-morphisms. -/
  bimodule_comp : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object B → ∀ {C D E : CentralAlgebra A B}, S.algebra C → S.algebra D →
    S.algebra E → ∀ (M : CenteredBimodule C D) (N : CenteredBimodule D E),
      S.bimodule M → S.bimodule N →
      (∃ P, M.IsComposite N P ∧ S.bimodule P) ∧
        ∀ P, M.IsComposite N P → S.bimodule P
  /-- Horizontal composites of 2-morphisms. -/
  bimodule_hcomp : ∀ {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k}, S.object A₁ →
    S.object A₂ → S.object A₃ →
    ∀ {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
      (γ : CentralAlgebraComposition C₁ C₂ X) (γ' : CentralAlgebraComposition D₁ D₂ Y),
      S.algebra C₁ → S.algebra C₂ → S.algebra D₁ → S.algebra D₂ →
      ∀ (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂),
        S.bimodule M → S.bimodule N →
        (∃ Z, Nonempty (HorizontalComposition γ γ' M N Z) ∧ S.bimodule Z) ∧
          ∀ Z, Nonempty (HorizontalComposition γ γ' M N Z) → S.bimodule Z
  /-- Products of 2-morphisms. -/
  bimodule_product : ∀ {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object A' → S.object B → S.object B' →
    ∀ {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
      {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}
      (π : CentralAlgebraProduct πA πB C D E) (π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁),
      S.algebra C → S.algebra C₁ → S.algebra D → S.algebra D₁ →
      ∀ (M : CenteredBimodule C C₁) (N : CenteredBimodule D D₁),
        S.bimodule M → S.bimodule N →
        (∃ Z, Nonempty (CenteredBimoduleProduct π π₁ M N Z) ∧ S.bimodule Z) ∧
          ∀ Z, Nonempty (CenteredBimoduleProduct π π₁ M N Z) → S.bimodule Z
  /-- Composites of 3-morphisms along 2-morphisms. -/
  functor_comp : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object B → ∀ {C D : CentralAlgebra A B}, S.algebra C → S.algebra D →
    ∀ {M N L : CenteredBimodule C D}, S.bimodule M → S.bimodule N →
    S.bimodule L → ∀ (F : CenteredBimodule.Hom M N) (G : CenteredBimodule.Hom N L),
      S.functor F → S.functor G →
        ∃ H : CenteredBimodule.Hom M L, H.functor = F.functor.comp G.functor ∧ S.functor H
  /-- Composites of 3-morphisms along 1-morphisms. -/
  functor_vcomp : ∀ {A B : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object B → ∀ {C D E : CentralAlgebra A B}, S.algebra C → S.algebra D →
    S.algebra E →
    ∀ {M M' : CenteredBimodule C D} {N N' : CenteredBimodule D E} {P P' : CenteredBimodule C E}
      (T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier)
      (T' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
        P'.carrier),
      T.toBalancedFunctor.IsBalancedDeligneKellyProduct →
      T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft →
      T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight →
      T'.toBalancedFunctor.IsBalancedDeligneKellyProduct →
      T'.CarriesCentering M'.centeredLeft N'.centeredLeft P'.centeredLeft →
      T'.CarriesCentering M'.centeredRight N'.centeredRight P'.centeredRight →
      S.bimodule M → S.bimodule N → S.bimodule M' →
      S.bimodule N' →
      ∀ (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N'),
        S.functor F → S.functor G →
        (∃ H, IsVerticallyInduced T T' F G H ∧ S.functor H) ∧
          ∀ H, IsVerticallyInduced T T' F G H → S.functor H
  /-- Composites of 3-morphisms along objects. -/
  functor_hcomp : ∀ {A₁ A₂ A₃ : BraidedTensorCat.{w, w, w + 1} k}, S.object A₁ →
    S.object A₂ → S.object A₃ →
    ∀ {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
      {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y},
      S.algebra C₁ → S.algebra C₂ → S.algebra D₁ → S.algebra D₂ →
      ∀ {M M' : CenteredBimodule C₁ D₁} {N N' : CenteredBimodule C₂ D₂}
        {Z Z' : CenteredBimodule X Y} (h : HorizontalComposition γ γ' M N Z)
        (h' : HorizontalComposition γ γ' M' N' Z'),
        S.bimodule M → S.bimodule N → S.bimodule M' →
        S.bimodule N' →
        ∀ (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N'),
          S.functor F → S.functor G →
          (∃ H, IsHorizontallyInduced h h' F G H ∧ S.functor H) ∧
            ∀ H, IsHorizontallyInduced h h' F G H → S.functor H
  /-- Products of 3-morphisms. -/
  functor_product : ∀ {A A' B B' PA PB : BraidedTensorCat.{w, w, w + 1} k}, S.object A →
    S.object A' → S.object B → S.object B' →
    ∀ {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
      {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}
      {π : CentralAlgebraProduct πA πB C D E} {π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁},
      S.algebra C → S.algebra C₁ → S.algebra D → S.algebra D₁ →
      ∀ {M M' : CenteredBimodule C C₁} {N N' : CenteredBimodule D D₁}
        {Z Z' : CenteredBimodule E E₁} (b : CenteredBimoduleProduct π π₁ M N Z)
        (b' : CenteredBimoduleProduct π π₁ M' N' Z'),
        S.bimodule M → S.bimodule N → S.bimodule M' →
        S.bimodule N' →
        ∀ (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N'),
          S.functor F → S.functor G →
          (∃ H, IsProductFunctor b b' F G H ∧ S.functor H) ∧
            ∀ H, IsProductFunctor b b' F G H → S.functor H

end BraidedMoritaCells

/-- A sub-4-category of the symmetric monoidal Morita 4-category BrTens of braided tensor
categories over `k`. Its cells are some of those of BrTens: braided tensor categories as objects,
central algebras as 1-morphisms, centred bimodule categories as 2-morphisms and functors of centred
bimodules as 3-morphisms, with every natural transformation between two of the latter as a
4-morphism. It contains the unit and the identities and is closed under the composition of BrTens
at each level and under its monoidal product, the Deligne–Kelly product.


-/
structure BraidedMoritaSubcategory (k : Type w) [Field k] extends BraidedMoritaCells k where
  /-- The cells are closed under units, identities, every composition and the monoidal product. -/
  isClosed : toBraidedMoritaCells.IsClosed

end Canon
