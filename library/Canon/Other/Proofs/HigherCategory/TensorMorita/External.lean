import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Products.Basic

/-!
# Deligne products as the monoidal product of the Morita 3-category

The monoidal product of finite tensor categories, of bimodule categories, of bimodule functors and
of bimodule transformations is Deligne's tensor product. Each is recorded as a relation.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w

variable {k : Type w} [Field k]

/-- Data exhibiting the finite tensor category `P` as the Deligne product of `C` and `C'`: a
monoidal functor out of `C × C'` which is universal among bilinear right exact bifunctors.

-/
structure FiniteTensorCat.ExternalProduct (C C' P : FiniteTensorCat.{w, w, w + 1} k) where
  /-- The functor to the product. -/
  box : C.carrier × C'.carrier ⥤ P.carrier
  /-- It is monoidal for the componentwise tensor product. -/
  [monoidal : box.Monoidal]
  /-- It is a Deligne product. -/
  isDeligneProduct : IsDeligneProduct k (Functor.curry.obj box)

instance {C C' P : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' P) :
    e.box.Monoidal :=
  e.monoidal

variable {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}

/-- Data exhibiting the bimodule category `R` between Deligne products `P` and `Q` as the Deligne
product of a `C`-`D`-bimodule category `M` and a `C'`-`D'`-bimodule category `M'`: a Deligne
product `M × M' ⟶ R` with coherent comparisons saying that the products act componentwise.

-/
structure FiniteBimoduleCat.ExternalProduct
    (eC : FiniteTensorCat.ExternalProduct C C' P) (eD : FiniteTensorCat.ExternalProduct D D' Q)
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier)
    (R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier) where
  /-- The functor to the product. -/
  box : M.carrier × M'.carrier ⥤ R.carrier
  /-- It is a Deligne product. -/
  isDeligneProduct : IsDeligneProduct k (Functor.curry.obj box)
  /-- The left action is componentwise. -/
  leftIso (c : C.carrier × C'.carrier) (m : M.carrier × M'.carrier) :
    eC.box.obj c ⊙ₗ box.obj m ≅ box.obj (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2)
  /-- The comparison of the left actions is natural. -/
  leftIso_naturality {c c' : C.carrier × C'.carrier} (f : c ⟶ c')
      {m m' : M.carrier × M'.carrier} (g : m ⟶ m') :
    (eC.box.map f ⊙ₗₘ box.map g) ≫ (leftIso c' m').hom =
      (leftIso c m).hom ≫
        box.map ((f.1 ⊙ₗₘ g.1, f.2 ⊙ₗₘ g.2) :
          (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2) ⟶ (c'.1 ⊙ₗ m'.1, c'.2 ⊙ₗ m'.2))
  /-- Associativity of the comparison of the left actions. -/
  leftIso_assoc (c c' : C.carrier × C'.carrier) (m : M.carrier × M'.carrier) :
    Functor.LaxMonoidal.μ eC.box c c' ⊵ₗ box.obj m ≫ (leftIso (c ⊗ c') m).hom ≫
        box.map (((MonoidalLeftAction.actionAssocIso c.1 c'.1 m.1).hom,
          (MonoidalLeftAction.actionAssocIso c.2 c'.2 m.2).hom) :
          ((c ⊗ c').1 ⊙ₗ m.1, (c ⊗ c').2 ⊙ₗ m.2) ⟶
            (c.1 ⊙ₗ c'.1 ⊙ₗ m.1, c.2 ⊙ₗ c'.2 ⊙ₗ m.2)) =
      (MonoidalLeftAction.actionAssocIso (eC.box.obj c) (eC.box.obj c') (box.obj m)).hom ≫
        eC.box.obj c ⊴ₗ (leftIso c' m).hom ≫ (leftIso c (c'.1 ⊙ₗ m.1, c'.2 ⊙ₗ m.2)).hom
  /-- Unitality of the comparison of the left actions. -/
  leftIso_unit (m : M.carrier × M'.carrier) :
    Functor.LaxMonoidal.ε eC.box ⊵ₗ box.obj m ≫ (leftIso (𝟙_ _) m).hom ≫
        box.map (((MonoidalLeftAction.actionUnitIso m.1).hom,
          (MonoidalLeftAction.actionUnitIso m.2).hom) :
          ((𝟙_ (C.carrier × C'.carrier)).1 ⊙ₗ m.1, (𝟙_ (C.carrier × C'.carrier)).2 ⊙ₗ m.2) ⟶
            (m.1, m.2)) =
      (MonoidalLeftAction.actionUnitIso (box.obj m)).hom
  /-- The right action is componentwise. -/
  rightIso (m : M.carrier × M'.carrier) (d : D.carrier × D'.carrier) :
    box.obj m ⊙ᵣ eD.box.obj d ≅ box.obj (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2)
  /-- The comparison of the right actions is natural. -/
  rightIso_naturality {m m' : M.carrier × M'.carrier} (g : m ⟶ m')
      {d d' : D.carrier × D'.carrier} (f : d ⟶ d') :
    (box.map g ⊙ᵣₘ eD.box.map f) ≫ (rightIso m' d').hom =
      (rightIso m d).hom ≫
        box.map ((g.1 ⊙ᵣₘ f.1, g.2 ⊙ᵣₘ f.2) :
          (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2) ⟶ (m'.1 ⊙ᵣ d'.1, m'.2 ⊙ᵣ d'.2))
  /-- Associativity of the comparison of the right actions. -/
  rightIso_assoc (m : M.carrier × M'.carrier) (d d' : D.carrier × D'.carrier) :
    box.obj m ⊴ᵣ Functor.LaxMonoidal.μ eD.box d d' ≫ (rightIso m (d ⊗ d')).hom ≫
        box.map (((MonoidalRightAction.actionAssocIso m.1 d.1 d'.1).hom,
          (MonoidalRightAction.actionAssocIso m.2 d.2 d'.2).hom) :
          (m.1 ⊙ᵣ (d ⊗ d').1, m.2 ⊙ᵣ (d ⊗ d').2) ⟶
            ((m.1 ⊙ᵣ d.1) ⊙ᵣ d'.1, (m.2 ⊙ᵣ d.2) ⊙ᵣ d'.2)) =
      (MonoidalRightAction.actionAssocIso (box.obj m) (eD.box.obj d) (eD.box.obj d')).hom ≫
        (rightIso m d).hom ⊵ᵣ eD.box.obj d' ≫ (rightIso (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2) d').hom
  /-- Unitality of the comparison of the right actions. -/
  rightIso_unit (m : M.carrier × M'.carrier) :
    box.obj m ⊴ᵣ Functor.LaxMonoidal.ε eD.box ≫ (rightIso m (𝟙_ _)).hom ≫
        box.map (((MonoidalRightAction.actionUnitIso m.1).hom,
          (MonoidalRightAction.actionUnitIso m.2).hom) :
          (m.1 ⊙ᵣ (𝟙_ (D.carrier × D'.carrier)).1, m.2 ⊙ᵣ (𝟙_ (D.carrier × D'.carrier)).2) ⟶
            (m.1, m.2)) =
      (MonoidalRightAction.actionUnitIso (box.obj m)).hom
  /-- The comparisons carry the middle isomorphisms of `M` and `M'` to that of `R`. -/
  middle (c : C.carrier × C'.carrier) (m : M.carrier × M'.carrier)
      (d : D.carrier × D'.carrier) :
    (leftIso c m).hom ⊵ᵣ eD.box.obj d ≫ (rightIso (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2) d).hom ≫
        box.map (((BimoduleCategory.middle k c.1 m.1 d.1).hom,
          (BimoduleCategory.middle k c.2 m.2 d.2).hom) :
          ((c.1 ⊙ₗ m.1) ⊙ᵣ d.1, (c.2 ⊙ₗ m.2) ⊙ᵣ d.2) ⟶
            (c.1 ⊙ₗ (m.1 ⊙ᵣ d.1), c.2 ⊙ₗ (m.2 ⊙ᵣ d.2))) =
      (BimoduleCategory.middle k (eC.box.obj c) (box.obj m) (eD.box.obj d)).hom ≫
        eC.box.obj c ⊴ₗ (rightIso m d).hom ≫ (leftIso c (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2)).hom

variable {eC : FiniteTensorCat.ExternalProduct C C' P}
  {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {M' N' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier}
  {R S : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier}

/-- Data exhibiting `H : R ⟶ S` as the Deligne product of `F : M ⟶ N` and `F' : M' ⟶ N'`: a
natural isomorphism with the componentwise functor on the objects `m ⊠ m'`, commuting with both
actions.

-/
structure BimoduleFunctor.ExternalProduct
    (eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R)
    (eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S)
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (F' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier)
    (H : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier) where
  /-- The comparison with the componentwise functor. -/
  iso : eM.box ⋙ H.toFunctor ≅ F.toFunctor.prod F'.toFunctor ⋙ eN.box
  /-- It commutes with the left actions. -/
  leftAction (c : C.carrier × C'.carrier) (m : M.carrier × M'.carrier) :
    μₗ H.toFunctor (eC.box.obj c) (eM.box.obj m) ≫ H.toFunctor.map (eM.leftIso c m).hom ≫
        iso.hom.app (c.1 ⊙ₗ m.1, c.2 ⊙ₗ m.2) =
      eC.box.obj c ⊴ₗ iso.hom.app m ≫
        (eN.leftIso c (F.toFunctor.obj m.1, F'.toFunctor.obj m.2)).hom ≫
          eN.box.map ((μₗ F.toFunctor c.1 m.1, μₗ F'.toFunctor c.2 m.2) :
            (c.1 ⊙ₗ F.toFunctor.obj m.1, c.2 ⊙ₗ F'.toFunctor.obj m.2) ⟶
              (F.toFunctor.obj (c.1 ⊙ₗ m.1), F'.toFunctor.obj (c.2 ⊙ₗ m.2)))
  /-- It commutes with the right actions. -/
  rightAction (m : M.carrier × M'.carrier) (d : D.carrier × D'.carrier) :
    μᵣ H.toFunctor (eM.box.obj m) (eD.box.obj d) ≫ H.toFunctor.map (eM.rightIso m d).hom ≫
        iso.hom.app (m.1 ⊙ᵣ d.1, m.2 ⊙ᵣ d.2) =
      iso.hom.app m ⊵ᵣ eD.box.obj d ≫
        (eN.rightIso (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) d).hom ≫
          eN.box.map ((μᵣ F.toFunctor m.1 d.1, μᵣ F'.toFunctor m.2 d.2) :
            (F.toFunctor.obj m.1 ⊙ᵣ d.1, F'.toFunctor.obj m.2 ⊙ᵣ d.2) ⟶
              (F.toFunctor.obj (m.1 ⊙ᵣ d.1), F'.toFunctor.obj (m.2 ⊙ᵣ d.2)))

variable {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
  {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}

/-- The transformation `ζ` is the Deligne product of `η` and `η'`: on an object `m ⊠ m'` it is
`η m ⊠ η' m'`, read through the two comparisons.

-/
def BimoduleFunctor.ExternalProduct.IsExternalTransformation
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
    {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
    {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
    (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
    (h' : BimoduleFunctor.ExternalProduct eM eN G G' K)
    (η : F ⟶ G) (η' : F' ⟶ G') (ζ : H ⟶ K) : Prop :=
  ∀ m : M.carrier × M'.carrier,
    ζ.toNatTrans.app (eM.box.obj m) ≫ h'.iso.hom.app m =
      h.iso.hom.app m ≫ eN.box.map ((η.toNatTrans.app m.1, η'.toNatTrans.app m.2) :
        (F.toFunctor.obj m.1, F'.toFunctor.obj m.2) ⟶ (G.toFunctor.obj m.1, G'.toFunctor.obj m.2))

end Canon
