import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedCrystals
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.TwistedSheaves

/-!
# Crystals at a point of the curve as sheaves

The exterior product of a half-twisted crystal with the skyscraper crystal at a point of the curve
is the tensor product of its inverse image with that of the skyscraper sheaf.  So these products
commute with inverse images along morphisms of prestacks that respect the lines up to squares.

## Main results

* `SatakeTheory.MainEquivalence.PointEmbedding.nonempty_sheaf_iso`: the products as sheaves.
* `SatakeTheory.MainEquivalence.PointEmbedding.nonempty_along_iso`: inverse images.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry LanglandsTheory
  LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor SSet
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open MainEquivalence.LeviTwist (halfTwistedAlong rootTwistAlong)
open SatakeTheory.Tori (bundlePart)

noncomputable section

namespace SatakeTheory.MainEquivalence.PointEmbedding

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B B' : ClassicalPrestack k} {L : StackLine B} {z z' : point k ⟶ tuplesDeRham X (Labels.{u} 0)}

/-- **Crystals at a point** are tensor products of sheaves. -/
theorem nonempty_sheaf_iso (E : PointEmbedding L z) :
    Nonempty (E.functor ⋙ halfTwistedProdSheaf L (pointsStack X (Labels.{u} 0)) ≅
      halfTwistedSheaf L ⋙ colourPullback (bundlePart X (squareRootGerbe L) (Labels.{u} 0)) ⋙
        tensorRight ((colourPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} 0))).obj
          ((toSheafColours _).obj (hoObj E.crystal)))) := by
  obtain ⟨i⟩ := nonempty_tensorCrystal_iso E.isTensorProduct E.product_comp
  have h : hoHalfTwistedFst L (pointsStack X (Labels.{u} 0)) ⋙ ofHalfTwistedProd L _ =
      ofHalfTwisted L ⋙ StableHomotopy.map _ _ (underlyingPullback (bundlePart X _ _)) :=
    (StableHomotopy.map_comp _ _).symm.trans ((congrArg (StableHomotopy.map _ _)
      (halfTwistedFst_ι L _)).trans (StableHomotopy.map_comp _ _))
  exact ⟨(Functor.isoWhiskerLeft (hoHalfTwistedFst L _) i :) ≪≫
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight (eqToIso h) (toSheafColours _) ≪≫
      (Functor.isoWhiskerLeft (ofHalfTwisted L) (toSheafColoursIso (bundlePart X _ _)) :))
        (tensorRight _) :)⟩

/-- The skyscraper sheaves at a point are isomorphic. -/
theorem nonempty_crystal_iso {L' : StackLine B'} (E : PointEmbedding L z)
    (E' : PointEmbedding L' z) : Nonempty ((toSheafColours _).obj (hoObj E.crystal) ≅
      (toSheafColours _).obj (hoObj E'.crystal)) :=
  nonempty_iso_of_universalArrows E.isUniversalArrowTo_unit E'.isUniversalArrowTo_unit

/-- **Crystals at a point** commute with inverse images. -/
theorem nonempty_along_iso {N R : StackLine B'} (J : B'.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J)) (hz : z = z')
    (E : PointEmbedding L z) (E' : PointEmbedding N z')
    {F : ((squareRootGerbe N).prod (pointsStack X (Labels.{u} 0))).deRham ⟶
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham}
    (hF : F ≫ bundlePart X (squareRootGerbe L) (Labels.{u} 0) =
      bundlePart X (squareRootGerbe N) (Labels.{u} 0) ≫ deRhamMap (rootTwistAlong J ε))
    (hF' : F ≫ Tori.tuplePart (squareRootGerbe L) (Labels.{u} 0) =
      Tori.tuplePart (squareRootGerbe N) (Labels.{u} 0)) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (halfTwistedAlong J ε) ⋙ E'.functor ⋙
          halfTwistedProdSheaf N (pointsStack X (Labels.{u} 0)) ≅
      E.functor ⋙ halfTwistedProdSheaf L (pointsStack X (Labels.{u} 0)) ⋙ colourPullback F) := by
  subst hz
  obtain ⟨i⟩ := E.nonempty_sheaf_iso
  obtain ⟨i'⟩ := E'.nonempty_sheaf_iso
  obtain ⟨c⟩ := E.nonempty_crystal_iso E'
  obtain ⟨j⟩ := MainEquivalence.LeviTwist.nonempty_halfTwistedAlong_comp_iso J ε
  let T := colourPullback (Tori.tuplePart (X := X) (squareRootGerbe L) (Labels.{u} 0))
  let T' := colourPullback (Tori.tuplePart (X := X) (squareRootGerbe N) (Labels.{u} 0))
  let b := colourPullback (bundlePart X (squareRootGerbe L) (Labels.{u} 0))
  let b' := colourPullback (bundlePart X (squareRootGerbe N) (Labels.{u} 0))
  let f := colourPullback F
  let K := T.obj ((toSheafColours _).obj (hoObj E.crystal))
  let e : T'.obj ((toSheafColours _).obj (hoObj E'.crystal)) ≅ f.obj K :=
    T'.mapIso c.symm ≪≫ (eqToIso (colourPullback_of_comp hF').symm).app _
  let w : colourPullback (deRhamMap (rootTwistAlong J ε)) ⋙ b' ≅ b ⋙ f :=
    eqToIso ((colourPullback_of_comp hF.symm).trans (colourPullback_of_comp rfl).symm)
  let M := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
    (halfTwistedAlong J ε)
  exact ⟨(Functor.isoWhiskerLeft M i' :) ≪≫ (Functor.isoWhiskerRight j (b' ⋙ tensorRight _) :) ≪≫
    (Functor.isoWhiskerLeft (halfTwistedSheaf L) (Functor.isoWhiskerRight w (tensorRight _) ≪≫
      (Functor.isoWhiskerLeft b (Functor.isoWhiskerLeft f ((tensoringRight _).mapIso e) ≪≫
        Functor.Monoidal.commTensorRight f K) :)) :) ≪≫ (Functor.isoWhiskerRight i f).symm⟩

end SatakeTheory.MainEquivalence.PointEmbedding

end
