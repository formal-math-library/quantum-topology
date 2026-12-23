/-
The transformations of diagrams that the morphisms of level diagrams with one colour give.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.OneColour
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Transformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelReading
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.LevelMoves

/-!
# Transformations between the diagrams of level diagrams with one colour

The diagrams of two level diagrams with one colour are written by their collages at this colour, and
the transformation of diagrams that a morphism of level diagrams gives is written by its morphism of
collages.  Hence the functor from the morphisms of level diagrams to the transformations of diagrams
is fully faithful.

## Main definitions and results

* `Supplements.levelTransIso`: the transformation of a morphism is written by its morphism of
  collages.
* `Supplements.full_levelTrans`, `Supplements.faithful_levelTrans`: the functor is fully
  faithful.
-/

universe w

noncomputable section

open CategoryTheory Simplicial SSet Canon
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Points.LevelPoint (pointAt atMove)

namespace Supplements

variable {k : Type w} [Field k] {a : ℕ}

section Moves

variable {r r' : ℕ} {L L' : LevelData k 1 (Fin (a + 1))} {f₀ : Fin (r + 1) →o Fin (a + 1)}
  {f₁ : Fin (r' + 1) →o Fin (a + 1)} {f t : Fin (r' + 1) →o Fin (r + 1)}
  {i : Fin (r + 1) →o Fin (r + 1)} {j : Fin (r' + 1) →o Fin (r' + 1)} {φ θ θ' : ColourMap 1 1}

/-- The point at the one colour of the image of a point is the image of the point there. -/
def atMoveHom (G : LevelHom L L') (hθ : θ.comp (ColourMap.id 1) = ColourMap.id 1)
    (h : f₀.comp i = f₀) (hi : i = OrderHom.id) :
    LevelPoint.move G hθ h ⋙ pointAt (L'.pullback (ColourMap.id 1) f₀) (fullColour 1) ≅
      pointAt (L.pullback (ColourMap.id 1) f₀) (fullColour 1) ⋙
        mapPoints ((G.hom (fullColour 1)).restrict f₀) := by
  subst hi
  obtain rfl : θ = ColourMap.id 1 := hθ
  exact Iso.refl _

/-- The comparisons with the images of points are natural in the morphism of level diagrams. -/
theorem atMoveHom_naturality {G G' : LevelHom L L'} (η : G ⟶ G')
    (hθ : θ.comp (ColourMap.id 1) = ColourMap.id 1) (h : f₀.comp i = f₀) (hi : i = OrderHom.id)
    (x : LevelPoint (L.pullback (ColourMap.id 1) f₀)) :
    (pointAt (L'.pullback (ColourMap.id 1) f₀) (fullColour 1)).map
        ((LevelPoint.moveMap η hθ h).app x) ≫ (atMoveHom G' hθ h hi).hom.app x =
      (atMoveHom G hθ h hi).hom.app x ≫ (mapPointsHom ((CollageHom.restrictFunctor f₀).map
        (η.app (fullColour 1)))).app (x.point (fullColour 1)) := by
  subst hi
  obtain rfl : θ = ColourMap.id 1 := hθ
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparisons with the images of points are compatible with restrictions. -/
theorem atMoveHom_square (G : LevelHom L L') (hφ : φ.comp (ColourMap.id 1) = ColourMap.id 1)
    (h : f₀.comp f = f₁) (ht : f = t) (h' : f₀.comp t = f₁)
    (hθ : θ.comp (ColourMap.id 1) = ColourMap.id 1) (h₀ : f₀.comp i = f₀) (hi : i = OrderHom.id)
    (hθ' : θ'.comp (ColourMap.id 1) = ColourMap.id 1) (h₁ : f₁.comp j = f₁) (hj : j = OrderHom.id)
    (e₁ : φ.comp θ = φ) (e₂ : i.comp f = f) (e₃ : θ'.comp φ = φ) (e₄ : f.comp j = f)
    (x : LevelPoint (L.pullback (ColourMap.id 1) f₀)) :
    (restrictTo (L'.collage (fullColour 1)) t h').map ((atMoveHom G hθ h₀ hi).hom.app x) ≫
        (((PointTrans.ofHom _ _).obj (G.hom (fullColour 1))).restrictToIso t h').hom.app
          (x.point (fullColour 1)) ≫
            (mapPoints ((G.hom (fullColour 1)).restrict f₁)).map
              ((atMove L hφ h ht h').hom.app x) =
      ((atMove L' hφ h ht h').hom.app ((LevelPoint.move G hθ h₀).obj x) ≫
        LevelPoint.Hom.app ((LevelPoint.moveComp (LevelHom.compIdIso G) hθ h₀ hφ h hφ h e₁
          e₂).hom.app x ≫ (LevelPoint.moveComp (LevelHom.idCompIso G) hφ h hθ' h₁ hφ h e₃
            e₄).inv.app x) (fullColour 1)) ≫
              (atMoveHom G hθ' h₁ hj).hom.app ((LevelPoint.move (LevelHom.id L) hφ h).obj x) := by
  subst ht h hi hj
  obtain rfl : φ = ColourMap.id 1 := hφ
  obtain rfl : θ = ColourMap.id 1 := hθ
  obtain rfl : θ' = ColourMap.id 1 := hθ'
  refine point_hom_ext fun i j h => ?_
  change 𝟙 _ ≫ 𝟙 _ ≫ ((G.hom (fullColour 1)).app _ _ _).map (𝟙 _) =
    (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
  simp only [Category.id_comp]
  exact CategoryTheory.Functor.map_id _ _

end Moves

section OnePoints

variable {L L' : LevelData k 1 (Fin (a + 1))}

/-- The points at the one colour of the images of points are the images of those. -/
def onePointsMove (G : LevelHom L L') (s : (chainShape.{w + 2} a) _⦋0⦌) :
    levelMoveApp (chainPlaces a) G s ⋙ (onePoints L').app s ≅
      (onePoints L).app s ⋙ (collageTrans.obj (G.hom (fullColour 1))).app s :=
  atMoveHom G (f₀ := chain s) (Place.Hom.comp_colourMap (𝟙 (placeAt (chainPlaces a) s)))
    (Place.Hom.comp_index (𝟙 (placeAt (chainPlaces a) s))) rfl

/-- The comparisons with the images of points are compatible with the restriction along an edge. -/
theorem onePointsMove_square (G : LevelHom L L') {s t : (chainShape.{w + 2} a) _⦋0⦌}
    (e : Edge s t) (x : (levelPoints (chainPlaces a) L).obj s) :
    ((pointDiagram (L'.collage (fullColour 1))).map e).map ((onePointsMove G s).hom.app x) ≫
        ((collageTrans.obj (G.hom (fullColour 1))).naturality e).hom.app
            (((onePoints L).app s).obj x) ≫
          ((collageTrans.obj (G.hom (fullColour 1))).app t).map
            (((onePoints L).naturality e).hom.app x) =
      (((onePoints L').naturality e).hom.app ((levelMoveApp (chainPlaces a) G s).obj x) ≫
        ((onePoints L').app t).map ((levelMoveSquare (chainPlaces a) G e).hom.app x)) ≫
          (onePointsMove G t).hom.app (((levelPoints (chainPlaces a) L).map e).obj x) := by
  have h := atMoveHom_square G (f₀ := chain s) (f₁ := chain t)
    (placeHom (chainPlaces a) e).comp_colourMap (placeHom (chainPlaces a) e).comp_index
    (index_chainPlaces e) (chain_comp e)
    (Place.Hom.comp_colourMap (𝟙 (placeAt (chainPlaces a) s)))
    (Place.Hom.comp_index (𝟙 (placeAt (chainPlaces a) s))) rfl
    (Place.Hom.comp_colourMap (𝟙 (placeAt (chainPlaces a) t)))
    (Place.Hom.comp_index (𝟙 (placeAt (chainPlaces a) t))) rfl
    (congrArg Place.Hom.colourMap (Category.id_comp (placeHom (chainPlaces a) e)))
    (congrArg Place.Hom.index (Category.id_comp (placeHom (chainPlaces a) e)))
    (congrArg Place.Hom.colourMap (Category.comp_id (placeHom (chainPlaces a) e)))
    (congrArg Place.Hom.index (Category.comp_id (placeHom (chainPlaces a) e))) x
  exact h

variable (L L')

/-- The points at the one colour of the images of points are the images of those, as transformations
of diagrams. -/
def onePointsMoveIso : levelMove (chainPlaces.{w + 2} a) L L' ⋙ CatTrans.postcomp (onePoints L') ≅
    atPoint L L' ⋙ collageTrans ⋙
      CatTrans.precomp (T := pointDiagram (L'.collage (fullColour 1))) (onePoints L) :=
  NatIso.ofComponents (fun G => compIsoMk (σ := (levelMove (chainPlaces a) L L').obj G)
    (τ' := collageTrans.obj (G.hom (fullColour 1))) (onePointsMove G) (onePointsMove_square G))
      fun {G G'} η => CatTrans.hom_ext fun s x => by
        have h := atMoveHom_naturality η (f₀ := chain s)
          (Place.Hom.comp_colourMap (𝟙 (placeAt (chainPlaces a) s)))
          (Place.Hom.comp_index (𝟙 (placeAt (chainPlaces a) s))) rfl x
        exact h

/-- The transformation that a morphism of level diagrams gives, on the points of the restrictions of
the level diagram. -/
def onePointsTransIso :
    (levelTrans (chainPlaces.{w + 2} a) L L' ⋙ readFunctor (levelReading L)) ⋙
        CatTrans.precomp (onePoints L) ≅
      (atPoint L L' ⋙ writeFunctor (levelReading L')) ⋙ CatTrans.precomp (onePoints L) :=
  Functor.isoWhiskerLeft (levelTrans (chainPlaces a) L L' ⋙ totalFunctor)
      (precompComp (onePoints L) (collageSpine L) ≪≫
        precompIso ((onePoints L).compDescendIso _ _ (onePointsIso L))) ≪≫
    levelMoveIso L L' (chainPlaces a) ≪≫
    Functor.isoWhiskerLeft (levelMove (chainPlaces a) L L')
      (postcompIso ((onePoints L').compDescendIso _ _ (onePointsIso L')).symm ≪≫
        (postcompComp (onePoints L') (collageSpine L')).symm) ≪≫
    Functor.isoWhiskerRight (onePointsMoveIso L L') (CatTrans.postcomp (collageSpine L')) ≪≫
    Functor.isoWhiskerLeft (atPoint L L' ⋙ collageTrans)
      (precompPostcomp (onePoints L) (collageSpine L'))

/-- The transformation of diagrams that a morphism of level diagrams gives is written by its
morphism of collages. -/
def levelTransIso : levelTrans (chainPlaces.{w + 2} a) L L' ⋙ readFunctor (levelReading L) ≅
    atPoint L L' ⋙ writeFunctor (levelReading L') :=
  have := CatTrans.full_precomp (T := totalDiagram (levelDiagram (chainPlaces a) L').as)
    (onePoints L) (isEquivalence_onePoints L)
  have := CatTrans.faithful_precomp (T := totalDiagram (levelDiagram (chainPlaces a) L').as)
    (onePoints L) (isEquivalence_onePoints L)
  ((Functor.FullyFaithful.ofFullyFaithful (CatTrans.precomp (onePoints L))).whiskeringRight
    _).preimageIso (onePointsTransIso L L')

end OnePoints

section Morita

variable {L L' : LevelData k 1 (Fin (a + 1))} (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits)
  (h' : L'.HasCanonicalUnits)

include hL h h'

/-- Every modification between the transformations of two morphisms of level diagrams is that of an
icon. -/
theorem full_levelTrans : (levelTrans (chainPlaces.{w + 2} a) L L').Full :=
  have := isEquivalence_atPoint hL h h'
  full_of_written (levelReading L) (levelReading L') (atPoint L L') _ (levelTransIso L L')

/-- The icons between morphisms of level diagrams are determined by the modifications that they
give. -/
theorem faithful_levelTrans : (levelTrans (chainPlaces.{w + 2} a) L L').Faithful :=
  have := isEquivalence_atPoint hL h h'
  faithful_of_written (levelReading L) (levelReading L') (atPoint L L') _ (levelTransIso L L')

end Morita

end Supplements
