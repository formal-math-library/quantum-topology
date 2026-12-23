import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataExtensions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SmoothGenerators
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Connective sheaves in the monoidal homotopy category

The connective sheaves are closed under extensions, suspensions, inverse images and affine direct
images.

## Main definitions and results

* `SatakeTheory.connectiveColours`: connective sheaves.
* `SatakeTheory.connectiveColours_affinePushforward`: affine direct images.
* `SatakeTheory.connectiveColours_pullback`: inverse images.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

open CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z Y : Prestack k}

variable (hm Y) in
/-- Connective sheaves in the monoidal homotopy category. -/
def connectiveColours : ObjectProperty (ColoursQCoh hm Y) := fun N =>
  connectiveHo Y ((toColours hm Y).inv.obj N)

instance : (connectiveColours hm Y).IsClosedUnderIsomorphisms where
  of_iso e h := ObjectProperty.prop_of_iso (C := StableHomotopy (isStableCategory_qcoh Y))
    (connectiveHo Y) ((toColours hm Y).inv.mapIso e) h

/-- The connective sheaves are those of the homotopy category. -/
theorem connectiveColours_toColours_iff {M : StableHomotopy (isStableCategory_qcoh Y)} :
    connectiveColours hm Y ((toColours hm Y).obj M) ↔ connectiveHo Y M :=
  ObjectProperty.prop_iff_of_iso (C := StableHomotopy (isStableCategory_qcoh Y))
    (connectiveHo Y) ((toColours hm Y).asEquivalence.unitIso.app M).symm

/-- The comparison of the homotopy categories is exact in both directions. -/
theorem exists_isTriangulated_inv_toColours :
    ∃ _ : (toColours hm Y).inv.CommShift ℤ, (toColours hm Y).inv.IsTriangulated := by
  let E := toColours hm Y
  let : E.CommShift ℤ := (chosenColours hm Y).commShift
  have : E.IsTriangulated := (chosenColours hm Y).isTriangulated
  let a : E ⊣ E.inv := E.asEquivalence.toAdjunction
  let c := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  exact ⟨c, a.isTriangulated_rightAdjoint⟩

instance : (connectiveColours hm Y).IsTriangulatedClosed₂ := by
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours (hm := hm) (Y := Y)
  let F := (toColours hm Y).inv
  refine .mk' fun D hD h₁ h₃ => ?_
  have h₁' : connectiveHo Y (F.mapTriangle.obj D).obj₁ := h₁
  have h₃' : connectiveHo Y (F.mapTriangle.obj D).obj₃ := h₃
  exact ObjectProperty.ext_of_isTriangulatedClosed₂ (C := StableHomotopy (isStableCategory_qcoh Y))
    (connectiveHo Y) (F.mapTriangle.obj D) (F.map_distinguished D hD) h₁' h₃'

/-- Suspensions of connective sheaves. -/
theorem connectiveColours_shift {N : ColoursQCoh hm Y} (h : connectiveColours hm Y N) :
    connectiveColours hm Y (N⟦(1 : ℤ)⟧) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours (hm := hm) (Y := Y)
  exact ObjectProperty.prop_of_iso (C := StableHomotopy (isStableCategory_qcoh Y))
    (connectiveHo Y) (((toColours hm Y).inv.commShiftIso (1 : ℤ)).app N).symm (connectiveHo_shift h)

/-- Direct images of sheaves, compared with those in the monoidal homotopy categories. -/
def hoPullAdjunction {p : Z ⟶ Y} {P : ColoursQCoh hm Z ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm p ⊣ P) : hoPull p ⊣ toColours hm Z ⋙ P ⋙ (toColours hm Y).inv :=
  ((toColours hm Y).asEquivalence.toAdjunction.comp
    (adj.comp (toColours hm Z).asEquivalence.symm.toAdjunction)).ofNatIsoLeft
      (Functor.isoWhiskerRight (toColoursPull hm p).symm (toColours hm Z).inv ≪≫
        Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (toColours hm Z).asEquivalence.unitIso.symm ≪≫
            Functor.rightUnitor _)

/-- **Affine direct images** of connective sheaves are connective. -/
theorem connectiveColours_affinePushforward {p : Z ⟶ Y} (hp : leftFibrations (Hom.points p))
    (hpa : IsAffineMorphism (Hom.points p)) {P : ColoursQCoh hm Z ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm p ⊣ P) {N : ColoursQCoh hm Z} (hN : connectiveColours hm Z N) :
    connectiveColours hm Y (P.obj N) := by
  let M : StableHomotopy (isStableCategory_qcoh Z) := (toColours hm Z).inv.obj N
  let d := hoPullAdjunction adj
  have h : connectiveHo Y ((toColours hm Y).inv.obj (P.obj ((toColours hm Z).obj M))) :=
    Tori.connectiveHo_of_couniversal (leftFibrations_dgPointsMap p hp)
      (isAffineMorphism_dgPointsMap p hp (isEquivalence_toAnimated k) hpa) (a := d.counit.app M)
      (fun N => (congrArg Function.Bijective (funext fun f => d.homEquiv_counit N M f)).mp
        (d.homEquiv N M).symm.bijective) hN
  exact (connectiveColours hm Y).prop_of_iso
    (P.mapIso ((toColours hm Z).asEquivalence.counitIso.app N)) h

/-- Inverse images of connective sheaves are connective. -/
theorem connectiveColours_pullback (p : Z ⟶ Y) {N : ColoursQCoh hm Y}
    (hN : connectiveColours hm Y N) :
    connectiveColours hm Z ((pullbackColourMap hm p).obj N) := by
  let M : StableHomotopy (isStableCategory_qcoh Y) := (toColours hm Y).inv.obj N
  have h : connectiveHo Z ((hoPull p).obj M) := connectiveHo_pullback p hN
  exact (connectiveColours hm Z).prop_of_iso ((toColoursPull hm p).app M ≪≫
    (pullbackColourMap hm p).mapIso ((toColours hm Y).asEquivalence.counitIso.app N))
      (connectiveColours_toColours_iff.2 h)

end SatakeTheory

end
