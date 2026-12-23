import Canon.Models.FurtherTheory.DerivedInfinityCategory.LocalizationShift

/-!
# Shifts in localisations of complexes

Let an abelian category be Grothendieck.  A functor from its derived category to the homotopy
category of a stable infinity-category that comes from a localisation of the complexes at
quasi-isomorphisms sends shifts to shifts.

## Main results

* `SatakeTheory.isShift_of_localisation`
-/

universe w w' u

open CategoryTheory SSet InfinityCat Simplicial
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Functors from derived categories that come from localisations keep shifts.** -/
theorem isShift_of_localisation {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [IsGrothendieckAbelian.{w'} A] [HasDerivedCategory.{w} A] {C : SSet.{u + 1}}
    (hC : IsStableCategory C) {c : nerve (CochainComplex A ℤ) ⟶ C}
    (hc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) c)
    {E : DerivedCategory A ⥤ SSet.hoFunctor.obj C}
    (e : DerivedCategory.Q ⋙ E ≅ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c))
    {K K' : DerivedCategory A} {n : ℤ} (i : K' ≅ K⟦n⟧) {x x' : C _⦋0⦌} (a : E.obj K ≅ hoObj x)
    (a' : E.obj K' ≅ hoObj x') : IsShift C n x x' := by
  let j (L : DerivedCategory A) : DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage L) ≅ L :=
    DerivedCategory.Q.objObjPreimageIso L
  exact (FurtherTheory.DerivedInfinityCategory.isShift_app_of_derived_iso.{w, w'} hC hc
    (j K' ≪≫ i ≪≫ (shiftFunctor _ n).mapIso (j K).symm)).of_iso hC
      ((e.app _).symm ≪≫ E.mapIso (j K) ≪≫ a) ((e.app _).symm ≪≫ E.mapIso (j K') ≪≫ a')

end SatakeTheory

end
