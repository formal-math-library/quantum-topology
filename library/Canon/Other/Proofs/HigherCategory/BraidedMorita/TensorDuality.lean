import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorOpposite

/-!
# Duals of tensor categories

A dual of a tensor category `C` in the symmetric monoidal Morita 3-category is a tensor category
`D` with an evaluation, a bimodule from the product of `C` and `D` to vector spaces, a
coevaluation, a bimodule from vector spaces to the product of `D` and `C`, and the two zigzag
identities up to equivalence of bimodules.

An action of a product is the same as commuting actions of the factors, so moving the action of
`D` to the other side turns the evaluation into a bimodule from `C` to the multiplication opposite
of `D`, and the coevaluation into one in the other direction. The zigzag identities say that these
two are inverse to each other.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

variable {k : Type w} [CommRing k]

namespace TensorCatBimodule

universe v u

variable {C D : TensorCat.{w, v, u} k}

instance (E : TensorCatBimodule C D.mop) : MonoidalRightAction D.carrierᴹᵒᵖ E.carrier :=
  E.rightAction

instance (E : TensorCatBimodule C D.mop) : BimoduleCategory k C.carrier D.carrierᴹᵒᵖ E.carrier :=
  E.bimodule

instance (G : TensorCatBimodule D.mop C) : MonoidalLeftAction D.carrierᴹᵒᵖ G.carrier :=
  G.leftAction

instance (G : TensorCatBimodule D.mop C) : BimoduleCategory k D.carrierᴹᵒᵖ C.carrier G.carrier :=
  G.bimodule

end TensorCatBimodule

/-- The bimodule `E'` over `P` and vector spaces is `E`, a bimodule over `C` and the opposite of
`D`, with the action of `D` moved to the left through `box`: a linear equivalence of categories
and coherent natural isomorphisms `e ((c ⊙ₗ m) ⊙ᵣ mop d) ≅ box (c, d) ⊙ₗ e m`. -/
structure TensorCatBimodule.LeftFlip {C D P : TensorCat.{w, w, w + 1} k}
    (box : C.carrier × D.carrier ⥤ P.carrier) [box.Monoidal] (E : TensorCatBimodule C D.mop)
    (E' : TensorCatBimodule P (BraidedTensorCat.vect k).toTensorCat) where
  /-- The equivalence of the underlying categories. -/
  equiv : E.carrier ≌ E'.carrier
  /-- It is linear. -/
  linear : equiv.functor.Linear k
  /-- The comparison of the actions. -/
  iso (c : C.carrier) (d : D.carrier) (m : E.carrier) :
    equiv.functor.obj ((c ⊙ₗ m) ⊙ᵣ mop d) ≅ box.obj (c, d) ⊙ₗ equiv.functor.obj m
  /-- It is natural in the object of `C`. -/
  naturality_left {c c' : C.carrier} (f : c ⟶ c') (d : D.carrier) (m : E.carrier) :
    equiv.functor.map ((f ⊵ₗ m) ⊵ᵣ mop d) ≫ (iso c' d m).hom =
      (iso c d m).hom ≫ box.map (Prod.mkHom f (𝟙 d)) ⊵ₗ equiv.functor.obj m
  /-- It is natural in the object of `D`. -/
  naturality_right (c : C.carrier) {d d' : D.carrier} (g : d ⟶ d') (m : E.carrier) :
    equiv.functor.map ((c ⊙ₗ m) ⊴ᵣ g.mop) ≫ (iso c d' m).hom =
      (iso c d m).hom ≫ box.map (Prod.mkHom (𝟙 c) g) ⊵ₗ equiv.functor.obj m
  /-- It is natural in the object acted on. -/
  naturality (c : C.carrier) (d : D.carrier) {m m' : E.carrier} (h : m ⟶ m') :
    equiv.functor.map ((c ⊴ₗ h) ⊵ᵣ mop d) ≫ (iso c d m').hom =
      (iso c d m).hom ≫ box.obj (c, d) ⊴ₗ equiv.functor.map h
  /-- It respects tensor products. -/
  assoc (c c' : C.carrier) (d d' : D.carrier) (m : E.carrier) :
    (iso (c ⊗ c') (d ⊗ d') m).hom ≫
        (Functor.Monoidal.μIso box (c, d) (c', d')).inv ⊵ₗ equiv.functor.obj m ≫
        (MonoidalLeftAction.actionAssocIso _ _ (equiv.functor.obj m)).hom =
      equiv.functor.map
          ((MonoidalRightAction.actionAssocIso ((c ⊗ c') ⊙ₗ m) (mop d') (mop d)).hom ≫
            ((MonoidalLeftAction.actionAssocIso c c' m).hom ⊵ᵣ mop d' ≫
              (BimoduleCategory.middle k c (c' ⊙ₗ m) (mop d')).hom) ⊵ᵣ mop d) ≫
        (iso c d ((c' ⊙ₗ m) ⊙ᵣ mop d')).hom ≫ box.obj (c, d) ⊴ₗ (iso c' d' m).hom
  /-- It respects units. -/
  unit (m : E.carrier) :
    (iso (𝟙_ C.carrier) (𝟙_ D.carrier) m).hom ≫
        (Functor.Monoidal.εIso box).inv ⊵ₗ equiv.functor.obj m ≫
        (MonoidalLeftAction.actionUnitIso (equiv.functor.obj m)).hom =
      equiv.functor.map ((MonoidalRightAction.actionUnitIso _).hom ≫
        (MonoidalLeftAction.actionUnitIso m).hom)

/-- The bimodule `G'` over vector spaces and `P` is `G`, a bimodule over the opposite of `D` and
`C`, with the action of `D` moved to the right through `box`: a linear equivalence of categories
and coherent natural isomorphisms `e ((mop d ⊙ₗ m) ⊙ᵣ c) ≅ e m ⊙ᵣ box (d, c)`. -/
structure TensorCatBimodule.RightFlip {C D P : TensorCat.{w, w, w + 1} k}
    (box : D.carrier × C.carrier ⥤ P.carrier) [box.Monoidal] (G : TensorCatBimodule D.mop C)
    (G' : TensorCatBimodule (BraidedTensorCat.vect k).toTensorCat P) where
  /-- The equivalence of the underlying categories. -/
  equiv : G.carrier ≌ G'.carrier
  /-- It is linear. -/
  linear : equiv.functor.Linear k
  /-- The comparison of the actions. -/
  iso (d : D.carrier) (c : C.carrier) (m : G.carrier) :
    equiv.functor.obj ((mop d ⊙ₗ m) ⊙ᵣ c) ≅ equiv.functor.obj m ⊙ᵣ box.obj (d, c)
  /-- It is natural in the object of `D`. -/
  naturality_left {d d' : D.carrier} (g : d ⟶ d') (c : C.carrier) (m : G.carrier) :
    equiv.functor.map ((g.mop ⊵ₗ m) ⊵ᵣ c) ≫ (iso d' c m).hom =
      (iso d c m).hom ≫ equiv.functor.obj m ⊴ᵣ box.map (Prod.mkHom g (𝟙 c))
  /-- It is natural in the object of `C`. -/
  naturality_right (d : D.carrier) {c c' : C.carrier} (f : c ⟶ c') (m : G.carrier) :
    equiv.functor.map ((mop d ⊙ₗ m) ⊴ᵣ f) ≫ (iso d c' m).hom =
      (iso d c m).hom ≫ equiv.functor.obj m ⊴ᵣ box.map (Prod.mkHom (𝟙 d) f)
  /-- It is natural in the object acted on. -/
  naturality (d : D.carrier) (c : C.carrier) {m m' : G.carrier} (h : m ⟶ m') :
    equiv.functor.map ((mop d ⊴ₗ h) ⊵ᵣ c) ≫ (iso d c m').hom =
      (iso d c m).hom ≫ equiv.functor.map h ⊵ᵣ box.obj (d, c)
  /-- It respects tensor products. -/
  assoc (d d' : D.carrier) (c c' : C.carrier) (m : G.carrier) :
    (iso (d ⊗ d') (c ⊗ c') m).hom ≫
        equiv.functor.obj m ⊴ᵣ (Functor.Monoidal.μIso box (d, c) (d', c')).inv ≫
        (MonoidalRightAction.actionAssocIso (equiv.functor.obj m) _ _).hom =
      equiv.functor.map
          ((MonoidalRightAction.actionAssocIso ((mop d' ⊗ mop d) ⊙ₗ m) c c').hom ≫
            ((MonoidalLeftAction.actionAssocIso (mop d') (mop d) m).hom ⊵ᵣ c ≫
              (BimoduleCategory.middle k (mop d') (mop d ⊙ₗ m) c).hom) ⊵ᵣ c') ≫
        (iso d' c' ((mop d ⊙ₗ m) ⊙ᵣ c)).hom ≫ (iso d c m).hom ⊵ᵣ box.obj (d', c')
  /-- It respects units. -/
  unit (m : G.carrier) :
    (iso (𝟙_ D.carrier) (𝟙_ C.carrier) m).hom ≫
        equiv.functor.obj m ⊴ᵣ (Functor.Monoidal.εIso box).inv ≫
        (MonoidalRightAction.actionUnitIso (equiv.functor.obj m)).hom =
      equiv.functor.map ((MonoidalRightAction.actionUnitIso _).hom ≫
        (MonoidalLeftAction.actionUnitIso m).hom)

/-- A dual of a tensor category `C`: a tensor category `dual`, products `C ⊠ dual` and
`dual ⊠ C`, an evaluation from the first to vector spaces and a coevaluation from vector spaces to
the second, each also given over the factors, and the two zigzags up to equivalence of bimodules.


-/
structure TensorCatDuality (C : TensorCat.{w, w, w + 1} k) where
  /-- The dual. -/
  dual : TensorCat.{w, w, w + 1} k
  /-- The product of `C` and the dual. -/
  evSource : TensorCat.{w, w, w + 1} k
  /-- It is a product. -/
  evSourceProduct : TensorCatProduct C dual evSource
  /-- The product of the dual and `C`. -/
  coevTarget : TensorCat.{w, w, w + 1} k
  /-- It is a product. -/
  coevTargetProduct : TensorCatProduct dual C coevTarget
  /-- The evaluation. -/
  ev : TensorCatBimodule evSource (BraidedTensorCat.vect k).toTensorCat
  /-- The coevaluation. -/
  coev : TensorCatBimodule (BraidedTensorCat.vect k).toTensorCat coevTarget
  /-- The evaluation over the factors. -/
  evFactors : TensorCatBimodule C dual.mop
  /-- The coevaluation over the factors. -/
  coevFactors : TensorCatBimodule dual.mop C
  /-- The evaluation is a flip of its form over the factors. -/
  evFlip : TensorCatBimodule.LeftFlip evSourceProduct.box evFactors ev
  /-- The coevaluation is a flip of its form over the factors. -/
  coevFlip : TensorCatBimodule.RightFlip coevTargetProduct.box coevFactors coev
  /-- The zigzag at `C`. -/
  zigzag : evFactors.IsComposite coevFactors C.regularBimodule
  /-- The zigzag at the dual. -/
  zigzagDual : coevFactors.IsComposite evFactors dual.mop.regularBimodule

/-- A tensor category has a dual in the Morita 3-category.


-/
def TensorCat.HasDual (C : TensorCat.{w, w, w + 1} k) : Prop :=
  Nonempty (TensorCatDuality C)

end Canon
