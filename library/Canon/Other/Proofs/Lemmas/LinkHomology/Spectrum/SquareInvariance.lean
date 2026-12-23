import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.IsotopyInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.MooreWedgeObstruction
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.MoveOne
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.MoveThree
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.MoveTwo
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationWellPointed

/-!
# The second Steenrod square of Khovanov spectra is a link invariant

Khovanov spectra of planar diagrams of isotopic links are stably equivalent, and their spaces are
well-pointed, so their cohomology modulo two is isomorphic compatibly with the second Steenrod
square. Hence a non-zero square on one spectrum of a link gives one on all of them, and none of
them is a wedge of Moore spectra.
-/

noncomputable section

namespace Canon.LinkHomology

variable {D D' : LinkDiagram} {L L' : Link} {j : ℤ} {P P' : Bool}
  {F : BurnsideCubeFunctor D.numCrossings} {F' : BurnsideCubeFunctor D'.numCrossings} {k k' : ℕ}

/-- Khovanov spectra of isotopic links have isomorphic cohomology modulo two, compatibly with the
second Steenrod square. -/
theorem exists_equiv_steenrodSqTwo_of_isIsotopic (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hL : D.Represents L) (hL' : D'.Represents L') (hiso : L.IsIsotopic L')
    (hF : IsKhovanovFunctor D {j} F P) (hk : D.numCrossings < k) (r : SpatialRefinement F k)
    (hF' : IsKhovanovFunctor D' {j} F' P') (hk' : D'.numCrossings < k')
    (r' : SpatialRefinement F' k') :
    ∃ e : ∀ i : ℤ, (khovanovSpectrum hF r).cohomologyModTwo i ≃ₗ[ZMod 2]
        (khovanovSpectrum hF' r').cohomologyModTwo i,
      ∀ i x, e (i + 2) ((khovanovSpectrum hF r).steenrodSqTwo i x) =
        (khovanovSpectrum hF' r').steenrodSqTwo i (e i x) :=
  ModTwoCochain.exists_equiv_of_areStablyEquivalent (isWellPointed_khovanovSpectrum hF r)
    (isWellPointed_khovanovSpectrum hF' r')
    (khovanovSpectrum_areStablyEquivalent_of_isIsotopic keepsKhovanovSpectra_evenCurlRemoval
      keepsKhovanovSpectra_reidemeisterTwo
      (keepsKhovanovSpectra_reidemeisterThree keepsKhovanovSpectra_reidemeisterTwo) hD hD' hL hL'
      hiso hF hk r hF' hk' r')

/-- A non-zero square on one Khovanov spectrum of a link is non-zero on every other, and none of
these spectra is a wedge of Moore spectra. -/
theorem steenrodSqTwo_ne_zero_of_isIsotopic (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hL : D.Represents L) (hL' : D'.Represents L') (hiso : L.IsIsotopic L')
    (hF : IsKhovanovFunctor D {j} F P) (hk : D.numCrossings < k) (r : SpatialRefinement F k)
    (hF' : IsKhovanovFunctor D' {j} F' P') (hk' : D'.numCrossings < k')
    (r' : SpatialRefinement F' k') {i : ℤ}
    (hne : (khovanovSpectrum hF r).steenrodSqTwo i ≠ 0) :
    (khovanovSpectrum hF' r').steenrodSqTwo i ≠ 0 ∧
      ¬ IsWedgeOfMooreSpectra (khovanovSpectrum hF' r') := by
  obtain ⟨e, he⟩ :=
    exists_equiv_steenrodSqTwo_of_isIsotopic hD hD' hL hL' hiso hF hk r hF' hk' r'
  have hne' : (khovanovSpectrum hF' r').steenrodSqTwo i ≠ 0 := fun h0 =>
    hne (LinearMap.ext fun x => (e (i + 2)).injective (by rw [he, h0]; simp))
  exact ⟨hne', ModTwoCochain.not_isWedgeOfMooreSpectra
    (isWellPointed_khovanovSpectrum hF' r') hne'⟩

/-- A cocycle on the realisation whose square is no coboundary gives a non-zero square on the
Khovanov spectrum, in the degree shifted down by the dimension of the refinement and the number
of negative crossings. -/
theorem steenrodSqTwo_ne_zero_of_hasSquare (hF : IsKhovanovFunctor D {j} F P)
    (r : SpatialRefinement F k) {i : ℤ} {m : ℕ} (hm : (m : ℤ) = i + (k + D.numNegative))
    (h : ModTwoCochain.HasSquare
      ({{RealizationCohomology.base r}} : Set (Set r.Realization)) m) :
    (khovanovSpectrum hF r).steenrodSqTwo i ≠ 0 := by
  have key : ∀ (a b : ℤ) (hab : b = a + 2), a = (m : ℤ) →
      steenrodSqTwo r.Realization (RealizationCohomology.base r) hab ≠ 0 := by
    rintro a b hab rfl
    exact (ModTwoCochain.hasSquare_point_iff hab).1 h
  exact key _ _ _ hm.symm

/-- A link whose Khovanov spectrum in some planar diagram has a non-zero square has, in every
planar diagram, spectra with non-zero square that are no wedges of Moore spectra. -/
theorem steenrodSqTwo_ne_zero_of_exists (hL : D.Represents L) (hD : D.IsPlanar)
    (hF : IsKhovanovFunctor D {j} F P) (hk : D.numCrossings < k) (r : SpatialRefinement F k)
    {i : ℤ} (hne : (khovanovSpectrum hF r).steenrodSqTwo i ≠ 0) (hD' : D'.IsPlanar)
    (hL' : D'.Represents L) (hF' : IsKhovanovFunctor D' {j} F' P') (hk' : D'.numCrossings < k')
    (r' : SpatialRefinement F' k') :
    (khovanovSpectrum hF' r').steenrodSqTwo i ≠ 0 ∧
      ¬ IsWedgeOfMooreSpectra (khovanovSpectrum hF' r') :=
  steenrodSqTwo_ne_zero_of_isIsotopic hD hD' hL hL' L.isIsotopic_refl hF hk r hF' hk' r' hne

end Canon.LinkHomology

end
