import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedTransport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeTransport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Mathlib.Data.Complex.Basic

/-!
# The pieces of a list of closed subsets

A list of closed subsets with signs gives every complex of sheaves a complex of such complexes, by
the mapping cones of the maps of the recollement.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.pieceComplex`: the complex.
* `StatementNotions.WebsterWilliamson.pieceComplexImageIso`: the complex of a direct image.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{0}}

/-- The complex of a list of closed subsets with signs: for the sign `true` the mapping cone of the
map from the sections supported in the subset, for the sign `false` the shifted mapping cone of the
map to the restriction to the subset. -/
def pieceComplex (L : List (Closeds X × Bool)) : DPlus ℂ X ⥤ CochainComplex (DPlus ℂ X) ℤ :=
  L.foldr
    (fun
      | (Z, true), W => coneFunctor (Functor.whiskerRight (supportPlusMap ℂ Z) W)
      | (Z, false), W =>
        coneFunctor (Functor.whiskerRight (cutClosedPlusMap ℂ Z) W) ⋙ shiftFunctor _ (-1 : ℤ))
    (HomologicalComplex.single _ _ 0)

instance pieceComplex_additive : ∀ L : List (Closeds X × Bool), (pieceComplex L).Additive
  | [] => inferInstanceAs (HomologicalComplex.single _ _ 0).Additive
  | (Z, true) :: L =>
    have := pieceComplex_additive L
    inferInstanceAs (coneFunctor
      (Functor.whiskerRight (supportPlusMap ℂ Z) (pieceComplex L))).Additive
  | (Z, false) :: L =>
    have := pieceComplex_additive L
    inferInstanceAs (coneFunctor (Functor.whiskerRight (cutClosedPlusMap ℂ Z) (pieceComplex L)) ⋙
      shiftFunctor _ (-1 : ℤ)).Additive

/-- A functor with a left adjoint, both respecting the closed subsets of a list, commutes with the
complexes of the list. -/
def pieceComplexImageIso {X' : TopCat.{0}} {P : DPlus ℂ X' ⥤ DPlus ℂ X} [P.Additive]
    {G : DPlus ℂ X ⥤ DPlus ℂ X'} (adj : G ⊣ P) {f : Closeds X → Closeds X'}
    (hP : ∀ Z, RespectsClosed P (f Z) Z) (hG : ∀ Z, RespectsClosed G Z (f Z)) :
    ∀ L : List (Closeds X × Bool),
      pieceComplex (L.map (Prod.map f id)) ⋙ P.mapHomologicalComplex _ ≅ P ⋙ pieceComplex L
  | [] => HomologicalComplex.singleMapHomologicalComplex P _ 0
  | (Z, true) :: L =>
    coneFunctorIsoOfToId (pieceComplexImageIso adj hP hG L)
      (RespectsClosed.supportIso adj (hG Z)) _ _
        (RespectsClosed.supportIso_supportPlusMap adj (hG Z))
  | (Z, false) :: L =>
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((P.mapHomologicalComplex _).commShiftIso (-1 : ℤ)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (coneFunctorIsoOfFromId (pieceComplexImageIso adj hP hG L)
        (hP Z).cutIso.symm _ _ fun E => (Iso.comp_inv_eq ((hP Z).cutIso.app E)).2
          ((hP Z).cutClosedPlusMap_cutIso E).symm)
        (shiftFunctor _ (-1 : ℤ)) ≪≫ Functor.associator _ _ _

end StatementNotions.WebsterWilliamson
