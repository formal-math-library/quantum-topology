import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CellValues
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SegalFamilies
import Canon.Lemmas.Links2.Proofs.TangleGeneral.Targets
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.FibreAdjoints

/-!
# The 2-endomorphisms of a space of objects are rigid braided categories

The objects of an (∞,3)-category with duals have rigid braided categories of 2-endomorphisms, and
these form a functor on the simplices of a space of objects.

## Main definition

* `Supplements.endomorphismCategories`

## Main result

* `Supplements.hasAdjoints_twoEndomorphismFamilies`
-/

universe u

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Checks.FunctorSpace
open Bridge (AdmitsAdjointCells)

noncomputable section

namespace Supplements

section Adjoints

variable {E D : NUpleSimplicialSpace.{u} 3} (p : E ⟶ D)

section Lifts

variable {J : Type} [SmallCategory J] {S A B : J ⥤ NUpleSimplicialSpace.{u} 3} (i : S ⟶ A)
  (r : A ⟶ B) (Z : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ (transformationVertices E B).Elements)

/-- The 2-morphisms of spaces of lifts have adjoints when those of the transformations have. -/
theorem admitsAdjointCells_comp_lifts (kE : ∀ k, SSet.KanComplex (E.obj k))
    (kD : ∀ k, SSet.KanComplex (D.obj k))
    (hA : IsCompleteNFoldSegal (n := 3) ((Z ⋙ CategoryOfElements.π _) ⋙ A.op ⋙ transformations E))
    (hB : IsNUpleSegal (n := 3) ((Z ⋙ CategoryOfElements.π _) ⋙ liftsData p i))
    (hC : SatisfiesCSS (n := 3) ((Z ⋙ CategoryOfElements.π _) ⋙ liftsData p i) 2)
    (h : AdmitsAdjoints (N := 3) 2 ((Z ⋙ CategoryOfElements.π _) ⋙ A.op ⋙ transformations E)) :
    AdmitsAdjointCells (NUpleSimplicialSpace.cells (N := 3) 2 (Z ⋙ lifts p i r)) :=
  have k (x) : SSet.KanComplex ((Z ⋙ lifts p i r).obj x) := kanComplex_liftSpace p kE kD _
  (Bridge.admitsAdjointCells_cells_iff 2 (Functor.isoWhiskerLeft Z (liftsIso p i r)).hom k k
    fun _ => isWeakEquivalence_of_isIso _).1
      (FurtherProofs.RelativeLoops.hasAdjointCells_hoPullback hA hB
        (Functor.whiskerLeft (Z ⋙ CategoryOfElements.π _) (toLiftsData p i))
        (Functor.whiskerLeft Z (liftsPoint p i r)) (by decide) (by decide) hC h)

end Lifts

/-- The morphisms between 2-endomorphisms of an object have adjoints when 2-morphisms of the source
have. -/
theorem admitsAdjointCells_twoEndomorphismFamilies (hE : IsCompleteNFoldSegal E)
    (hD : IsCompleteNFoldSegal D) (hA : AdmitsAdjoints 2 E) (x : E.core.Elements) :
    AdmitsAdjointCells (((twoEndomorphismFamilies p).obj x).cells 2) :=
  have kE (k) : SSet.KanComplex (E.obj k) := hE.2.1 k.unop
  have hF := isCompleteNFoldSegal_cellFamilies x.1.unop hE
  admitsAdjointCells_comp_lifts p loopedFamilyShape.ι familyShape.param
    (Prod.sectR x _ ⋙ familyCells E) kE (fun k => hD.2.1 k.unop) hF
    (isNUpleSegal_familyData p x.1.unop hE.1.1 hD.1.1)
    (fun _ => isCompleteSegalSpace_slice_familyData p x.1.unop hE hD _)
    ((admitsAdjoints_iff_of_levelwise 2 (toCellFamilies x.1.unop E) kE
      (fun k => hF.2.1 k.unop) (isWeakEquivalence_toCellFamilies x.1.unop kE)).1 hA)

end Adjoints

variable {E D : NUpleSimplicialSpace.{0} 3} (hE : IsCompleteNFoldSegal E)
  (hD : IsCompleteNFoldSegal D) (hA : AdmitsAdjoints 2 E) (p : E ⟶ D)

include hE hD hA in
/-- **The 2-endomorphisms form a rigid category** when 2-morphisms of the source have adjoints. -/
theorem hasAdjoints_twoEndomorphismFamilies (x : E.core.Elements) :
    HasAdjoints ((twoEndomorphismFamilies p).obj x) := by
  intro j hj hj'
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · exact Published2.Links.TangleGeneral.admitsAdjoints_of_isKMonoidal
      (isKMonoidal_twoEndomorphismFamilies p hE hD x) (by decide) (by decide)
  · exact (admitsAdjointCells_twoEndomorphismFamilies p hE hD hA x).admitsAdjoints fun k =>
      kanComplex_liftSpace p (fun k => hE.2.1 k.unop) (fun k => hD.2.1 k.unop) _

/-- **The rigid braided categories of the 2-endomorphisms** of a space of objects over the
identities of their images, for its simplices. -/
def endomorphismCategories {X : SSet.{0}} (v : X ⟶ E.core) : X.Elements ⥤ RigidBraided :=
  EquivalenceCategory.lift (endomorphismFamilies v p)
    (fun _ => ⟨isKMonoidal_twoEndomorphismFamilies p hE hD _,
      hasAdjoints_twoEndomorphismFamilies hE hD hA p _⟩)
    fun _ => isWeakEquivalence_twoEndomorphismFamilies_map p (fun k => hE.2.1 k.unop)
      (fun k => hD.2.1 k.unop) _

end Supplements

end
