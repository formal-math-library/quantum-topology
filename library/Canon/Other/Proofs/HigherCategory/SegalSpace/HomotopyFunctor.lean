import Canon.Other.Proofs.Category.GammaCategory.Map
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalHomotopy

/-!
# The functor of homotopy categories induced by a map of symmetric monoidal Segal spaces

A map of diagrams of Segal spaces over finite pointed sets induces a map of the diagrams of
homotopy categories, hence a braided monoidal functor between the categories at `⟨1⟩`.

## Main definitions

* `Canon.GammaSpace.homotopyFunctor`: the symmetric monoidal functor induced by a map of
  Gamma-spaces, with `homotopyMap` the underlying functor.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

namespace GammaSpace

variable {A B : GammaSpace.{0} 1}

/-- The maps of levels of a map of Gamma-objects, as maps of simplicial spaces. -/
def segalSpacesMap (F : A ⟶ B) : A.segalSpaces ⟶ B.segalSpaces where
  app m := Functor.whiskerLeft _ ((Functor.curry.map F).app m)
  naturality _ _ f := congrArg (Functor.whiskerLeft _) ((Functor.curry.map F).naturality f)

variable {hA : A.IsSymmetricMonoidalNFoldSegalSpace} {hB : B.IsSymmetricMonoidalNFoldSegalSpace}

/-- The map of diagrams of homotopy categories induced by a map of symmetric monoidal Segal
spaces. -/
noncomputable def homotopyGammaMap (F : A ⟶ B) :
    (A.homotopyGammaCategory hA).diagram ⟶ (B.homotopyGammaCategory hB).diagram where
  app m := (SimplicialSpace.HomotopyCategory.map ((segalSpacesMap F).app m)).toCatHom
  naturality l m f := by
    refine Cat.ext ?_
    exact ((SimplicialSpace.HomotopyCategory.map_comp (hY := hA.isSegalSpace_segalSpaces m) _ _).symm.trans
      (congrArg _ ((segalSpacesMap F).naturality f))).trans
        (SimplicialSpace.HomotopyCategory.map_comp (hY := hB.isSegalSpace_segalSpaces l) _ _)

/-- The functor of homotopy categories induced by a map of symmetric monoidal Segal spaces, as a
functor between the underlying categories of the diagrams of homotopy categories. -/
noncomputable abbrev homotopyMap (F : A ⟶ B) :
    (A.homotopyGammaCategory hA).Underlying ⥤ (B.homotopyGammaCategory hB).Underlying :=
  GammaCategory.underlyingMap (homotopyGammaMap F)

/-- The symmetric monoidal functor of homotopy categories induced by a map of symmetric monoidal
Segal spaces: the map on the levels at `⟨1⟩`, with images of two objects tensored to the image of
their tensor product by the map on the level at `⟨2⟩`.


-/
noncomputable def homotopyFunctor (F : A ⟶ B) :
    LaxBraidedFunctor (A.HomotopyCategory hA) (B.HomotopyCategory hB) :=
  LaxBraidedFunctor.of (homotopyMap F)

end GammaSpace

end Canon
