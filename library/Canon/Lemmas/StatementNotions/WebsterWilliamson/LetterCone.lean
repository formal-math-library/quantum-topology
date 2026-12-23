import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PieceComplex

/-!
# The complex of a longer word as a cone

Let a proper map go from the space of a longer word to that of the word without its first letter.
If the closed sets of the common letters are preimages, and the hypercohomology upstairs is that of
the direct image, the functor of the longer word is the cone of the natural map of the first letter
over the functor of the shorter word.
-/

universe w

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson

attribute [local instance] HasDerivedCategory.standard

variable {X X' : TopCat.{0}} (H : DPlus ℂ X ⥤ ModuleCat.{w} ℂ) (H' : DPlus ℂ X' ⥤ ModuleCat.{w} ℂ)
  [H.Additive] [H'.Additive] [T2Space X'] {π : X' ⟶ X} (hπ : IsClosedMap π)
  (hc : ∀ x, IsCompact (π ⁻¹' {x})) (e : directImagePlus ℂ π ⋙ H ≅ H')

/-- The complex of a list of preimages, followed by hypercohomology, is that of the list after the
direct image. -/
def preimageIso (L : List (Closeds X × Bool)) :
    pieceComplex (L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) ⋙
        H'.mapHomologicalComplex _ ≅
      directImagePlus ℂ π ⋙ pieceComplex L ⋙ H.mapHomologicalComplex _ :=
  Functor.isoWhiskerLeft _ (NatIso.mapHomologicalComplex e.symm _) ≪≫
    Functor.isoWhiskerRight (pieceComplexImageIso (directImageAdjunction ℂ π)
      (respectsClosed_directImagePlus hπ hc) (respectsClosed_inverseImagePlus π) L)
        (H.mapHomologicalComplex _)

variable (Z : Closeds X') (L : List (Closeds X × Bool))

/-- The functor of a word with a positive first letter is a cone over that of the word without its
first letter. -/
def coneOfLetter :
    ConeOf (pieceComplex ((Z, true) :: L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) ⋙
      H'.mapHomologicalComplex _)
      (directImagePlus ℂ π ⋙ pieceComplex L ⋙ H.mapHomologicalComplex _) (supportPlusMap ℂ Z) :=
  ConeOf.ofIso (coneFunctorIsoOfToId (P := 𝟭 _) (preimageIso H H' hπ hc e L)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm) (supportPlusMap ℂ Z)
      (supportPlusMap ℂ Z) fun E => by simp).symm

/-- The functor of a word with a negative first letter is a shifted cone over that of the word
without its first letter. -/
def coconeOfLetter :
    CoconeOf (pieceComplex ((Z, false) ::
      L.map (Prod.map (Closeds.preimage · π.hom.continuous) id)) ⋙ H'.mapHomologicalComplex _)
      (directImagePlus ℂ π ⋙ pieceComplex L ⋙ H.mapHomologicalComplex _) (cutClosedPlusMap ℂ Z) :=
  CoconeOf.ofIso (Functor.isoWhiskerRight (coneFunctorIsoOfFromId (P := 𝟭 _)
    (preimageIso H H' hπ hc e L) (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)
      (cutClosedPlusMap ℂ Z) (cutClosedPlusMap ℂ Z) fun E => by simp).symm
        (shiftFunctor _ (-1 : ℤ)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((H'.mapHomologicalComplex _).commShiftIso (-1 : ℤ)).symm ≪≫
      (Functor.associator _ _ _).symm)

end StatementNotions.WebsterWilliamson
