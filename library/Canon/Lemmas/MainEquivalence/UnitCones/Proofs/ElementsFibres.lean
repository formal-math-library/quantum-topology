import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ElementsPush
import Canon.Lemmas.MainEquivalence.UnitCones.ShiftedCones
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor

/-!
# Universal arrows to values of pullback along prestacks of smooth elements

By the projection formula the direct image of a pullback of crystals along a prestack of smooth
elements is a tensor product with that of the unit.  So if the cone of the unit is a shift of the
unit, the values of pullback have universal arrows to those of fibres of endomorphisms.

## Main results

* `SatakeTheory.MainEquivalence.hasIteratedFibres_elementsProj`
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (dgPointsMap dgPoints.algebra pullbackColourMap)
open SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftLeftColours isTriangulatedLeftColours

/-- Pullback along a map with compact units has universal arrows to values of fibres of
endomorphisms if the cone of the unit is a shift of the unit. -/
theorem hasIteratedFibres_of_hasCompactUnits [Quasicategory (DGAlgebra k)] {U V : Prestack k}
    {φ : U ⟶ V} (hφ : leftFibrations (dgPointsMap φ))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V) (dgPointsMap φ))
    {a : ℤ} (hc : IsUnitCone (hoPull φ) (unitObject V) ((unitObject V)⟦a⟧)) :
    HasIteratedFibres (hoPull φ) [1 - a] := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, adj, hG⟩ := exists_projection_of_hasCompactUnits hφ h
  change pullbackColourMap hm φ ⊣ G at adj
  have : ∀ M, IsIso (adj.projectionMap M (𝟙_ _)) := fun M => by
    have := hG (𝟙_ _) M
    rwa [Adjunction.projectionMapRight_eq, isIso_comp_left_iff, isIso_comp_right_iff] at this
  let : (toColours hm V).CommShift ℤ := (chosenColours hm V).commShift
  have : (toColours hm V).IsTriangulated := (chosenColours hm V).isTriangulated
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hm V
  exact (IsUnitCone.hasIteratedFibres adj (((hc.map_equivalence (toColoursPull hm φ)).of_iso_left
    i).of_iso (((toColours hm V).commShiftIso a).app _ ≪≫ (shiftFunctor _ a).mapIso i))).of_square
      (toColoursPull hm φ)

/-- **Pullback of crystals to a prestack of smooth elements** has universal arrows to values of
fibres of endomorphisms if the cone of the unit is a shift of the unit. -/
theorem hasIteratedFibres_elementsProj {X : ClassicalPrestack k} {F : X.obj ⥤ Type u}
    (hF : HasSmoothElements F) {a : ℤ} (h : IsUnitCone (pullbackCrystals (elementsProj X F))
      (unitObject X.deRham) ((unitObject X.deRham)⟦a⟧)) :
    HasIteratedFibres (pullbackCrystals (elementsProj X F)) [1 - a] :=
  have := quasicategory_dgAlgebra k
  hasIteratedFibres_of_hasCompactUnits (Prestack.leftFibrations_dgPointsMap _
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)))
      (hasCompactUnits_elementsProj hF) h

end SatakeTheory.MainEquivalence
