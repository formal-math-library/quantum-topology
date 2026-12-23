import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable
import Canon.Other.Proofs.HigherCategory.TensorMorita.External
import Canon.Other.Proofs.HigherCategory.TensorMorita.Horizontal

/-!
# Sub-3-categories of the Morita 3-category and their dualisability

A symmetric monoidal sub-3-category of the Morita 3-category of finite tensor categories is given
by classes of cells in each dimension, closed under identities, all compositions and the monoidal
product. It is fully dualisable when, within it, objects have duals and the morphisms of
dimensions one and two have adjoints.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w

attribute [local instance] BimoduleCategory.regular

/-- A symmetric monoidal sub-3-category of the Morita 3-category: one class of cells in each
dimension from zero to three, each containing the ends of its members, the identities, the
composites in every direction and the monoidal products.


-/
structure MoritaSubcategory (k : Type w) [Field k] where
  /-- The objects. -/
  obj : FiniteTensorCat.{w, w, w + 1} k → Prop
  /-- The 1-morphisms. -/
  bimodule {C D : FiniteTensorCat.{w, w, w + 1} k} :
    FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier → Prop
  /-- The 2-morphisms. -/
  functor {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier} :
    BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier → Prop
  /-- The 3-morphisms. -/
  transformation {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} : (F ⟶ G) → Prop
  /-- The source and the target of a 1-morphism are objects. -/
  bimodule_ends {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier} :
    bimodule M → obj C ∧ obj D
  /-- The source and the target of a 2-morphism are 1-morphisms. -/
  functor_ends {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} :
    functor F → bimodule M ∧ bimodule N
  /-- The source and the target of a 3-morphism are 2-morphisms. -/
  transformation_ends {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} {η : F ⟶ G} :
    transformation η → functor F ∧ functor G
  /-- The unit of the monoidal product is an object. -/
  obj_vect : obj (FiniteTensorCat.vect k)
  /-- Deligne products of objects are objects. -/
  obj_product {C C' P : FiniteTensorCat.{w, w, w + 1} k} :
    obj C → obj C' → FiniteTensorCat.ExternalProduct C C' P → obj P
  /-- The identity of an object is a 1-morphism. -/
  bimodule_id {C : FiniteTensorCat.{w, w, w + 1} k} :
    obj C → bimodule (FiniteTensorCat.regularBimodule k C)
  /-- Composites of 1-morphisms are 1-morphisms. -/
  bimodule_comp {C D E : FiniteTensorCat.{w, w, w + 1} k}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier} :
    bimodule M → bimodule N →
      IsBimoduleComposite k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier →
        bimodule P
  /-- Deligne products of 1-morphisms are 1-morphisms. -/
  bimodule_product {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
    {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier} :
    bimodule M → bimodule M' → FiniteBimoduleCat.ExternalProduct eC eD M M' R → bimodule R
  /-- An equivalence out of a 1-morphism is a 2-morphism, so that its target is a 1-morphism. -/
  functor_equivalence {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} :
    bimodule M → F.IsBimoduleEquivalence → functor F
  /-- Composites of 2-morphisms along a 1-morphism are 2-morphisms. -/
  functor_comp {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {G : BimoduleFunctor k C.carrier D.carrier N.carrier P.carrier} :
    functor F → functor G → functor (F.comp G)
  /-- Composites of 2-morphisms along an object are 2-morphisms. -/
  functor_horizontal {C D E : FiniteTensorCat.{w, w, w + 1} k}
    {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {P P' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier P'.carrier}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier} :
    B.toBalancedFunctor.IsRelativeTensor → B'.toBalancedFunctor.IsRelativeTensor →
      functor F → functor G → BimoduleFunctor.HorizontalComposite B B' F G H → functor H
  /-- Deligne products of 2-morphisms are 2-morphisms. -/
  functor_product {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
    {F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier} :
    functor F → functor F' → BimoduleFunctor.ExternalProduct eM eN F F' H → functor H
  /-- An isomorphism out of a 2-morphism is a 3-morphism, so that its target is a 2-morphism and
  identities are 3-morphisms. -/
  transformation_iso {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (e : F ≅ G) :
    functor F → transformation e.hom
  /-- Composites of 3-morphisms along a 2-morphism are 3-morphisms. -/
  transformation_comp {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F G H : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} {η : F ⟶ G} {θ : G ⟶ H} :
    transformation η → transformation θ → transformation (η ≫ θ)
  /-- Composites of 3-morphisms along a 1-morphism are 3-morphisms. -/
  transformation_comp₁ {C D : FiniteTensorCat.{w, w, w + 1} k}
    {M N P : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {F F' : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k C.carrier D.carrier N.carrier P.carrier}
    {η : F ⟶ F'} {θ : G ⟶ G'} (ζ : F.comp G ⟶ F'.comp G') :
    transformation η → transformation θ →
      (∀ m : M.carrier, ζ.toNatTrans.app m =
        G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m)) →
        transformation ζ
  /-- Composites of 3-morphisms along an object are 3-morphisms. -/
  transformation_horizontal {C D E : FiniteTensorCat.{w, w, w + 1} k}
    {M M' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {N N' : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
    {P P' : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
    {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
    {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier P'.carrier}
    {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
    {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
    {H H₁ : BimoduleFunctor k C.carrier E.carrier P.carrier P'.carrier}
    {η : F ⟶ F₁} {θ : G ⟶ G₁} {ζ : H ⟶ H₁}
    (h : BimoduleFunctor.HorizontalComposite B B' F G H)
    (h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁) :
    B.toBalancedFunctor.IsRelativeTensor → B'.toBalancedFunctor.IsRelativeTensor →
      transformation η → transformation θ → h.IsHorizontalTransformation h₁ η θ ζ →
        transformation ζ
  /-- Deligne products of 3-morphisms are 3-morphisms. -/
  transformation_product {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}
    {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
    {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
    {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
    {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}
    {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
    {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
    {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K}
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K) :
    transformation η → transformation η' → h.IsExternalTransformation h' η η' ζ →
      transformation ζ

namespace MoritaSubcategory

variable {k : Type w} [Field k]

/-- One sub-3-category is contained in another when each class of its cells is contained in the
corresponding class of the other. -/
instance : LE (MoritaSubcategory k) where
  le S T :=
    (∀ C : FiniteTensorCat.{w, w, w + 1} k, S.obj C → T.obj C) ∧
    (∀ (C D : FiniteTensorCat.{w, w, w + 1} k) (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier),
      S.bimodule M → T.bimodule M) ∧
    (∀ (C D : FiniteTensorCat.{w, w, w + 1} k) (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
      (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
        S.functor F → T.functor F) ∧
    ∀ (C D : FiniteTensorCat.{w, w, w + 1} k) (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
      (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) (η : F ⟶ G),
        S.transformation η → T.transformation η

/-- A sub-3-category is locally full when each of its hom 2-categories is a full sub-2-category:
it has all bimodule functors between its 1-morphisms and all transformations between its
2-morphisms. Which bimodule categories it has between two of its objects is not restricted.

-/
def IsLocallyFull (S : MoritaSubcategory k) : Prop :=
  (∀ (C D : FiniteTensorCat.{w, w, w + 1} k)
    (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier),
      S.bimodule M → S.bimodule N → S.functor F) ∧
  ∀ (C D : FiniteTensorCat.{w, w, w + 1} k)
    (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) (η : F ⟶ G),
      S.functor F → S.functor G → S.transformation η

/-- A sub-3-category is fully dualisable when it has duals for objects and adjoints for 1- and
2-morphisms: every object has a duality whose dual, evaluation and coevaluation belong to it,
every 1-morphism has a left and a right adjoint in it with unit and counit in it, and so has
every 2-morphism.


-/
def IsFullyDualizable (S : MoritaSubcategory k) : Prop :=
  (∀ C : FiniteTensorCat.{w, w, w + 1} k, S.obj C → ∃ X : TensorDuality C, S.obj X.P ∧ S.bimodule X.ev ∧ S.bimodule X.coev ∧
    ∃ (E : FiniteTensorCat.{w, w, w + 1} k) (e : E.carrier ⥤ X.D.carrierᴹᵒᵖ) (_ : e.Monoidal),
      S.obj E ∧ e.IsEquivalence ∧ IsRightExactLinear k (e ⋙ unmopFunctor X.D.carrier)) ∧
  (∀ (C D : FiniteTensorCat.{w, w, w + 1} k) (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier), S.bimodule M →
    (∃ (N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier) (a : BimoduleAdjunction M N),
      S.bimodule N ∧
        S.functor (M := FiniteTensorCat.regularBimodule k C) (N := a.unitTarget) a.unit ∧
        S.functor (M := a.counitSource) (N := FiniteTensorCat.regularBimodule k D) a.counit) ∧
    ∃ (N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier C.carrier) (a : BimoduleAdjunction N M),
      S.bimodule N ∧
        S.functor (M := FiniteTensorCat.regularBimodule k D) (N := a.unitTarget) a.unit ∧
        S.functor (M := a.counitSource) (N := FiniteTensorCat.regularBimodule k C) a.counit) ∧
  ∀ (C D : FiniteTensorCat.{w, w, w + 1} k) (M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier), S.functor F →
    (∃ (G : BimoduleFunctor k C.carrier D.carrier N.carrier M.carrier)
      (a : BimoduleFunctorAdjunction F G),
      S.functor G ∧ S.transformation a.unit ∧ S.transformation a.counit) ∧
    ∃ (G : BimoduleFunctor k C.carrier D.carrier N.carrier M.carrier)
      (a : BimoduleFunctorAdjunction G F),
      S.functor G ∧ S.transformation a.unit ∧ S.transformation a.counit

end MoritaSubcategory

end Canon
