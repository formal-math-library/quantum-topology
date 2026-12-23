import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.LeftPair
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementIndependence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementSuspension
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovSpectrum

/-!
# The Khovanov spectrum does not depend on the functor, the dimension or the refinement

In a fixed dimension two refinements are joined by a path, and refinements of isomorphic functors
correspond. Suspending a refinement suspends its realisation, so the dimension does not matter
either. The ladybug pair is the same throughout.
-/

noncomputable section

namespace Canon

namespace LinkHomology

variable {D : LinkDiagram} {J : Set ℤ} {F F' : BurnsideCubeFunctor D.numCrossings} {P : Bool}

/-- In a fixed dimension above the number of crossings the spectrum depends neither on the
functor nor on the refinement. -/
theorem khovanovSpectrum_areStablyEquivalent_of_eq_dimension (hD : D.IsPlanar)
    (hF : IsKhovanovFunctor D J F P) (hF' : IsKhovanovFunctor D J F' P) {k : ℕ}
    (hk : D.numCrossings < k) (r : SpatialRefinement F k) (r' : SpatialRefinement F' k) :
    AreStablyEquivalent (khovanovSpectrum hF r) (khovanovSpectrum hF' r') := by
  obtain ⟨e⟩ := nonempty_iso_of_isKhovanovFunctor_pair hD hF hF'
  obtain ⟨h, hh⟩ := SpatialRefinement.exists_realization_homeomorph e r
  refine ⟨k + D.numNegative, 0, 0, ?_, ?_, AreBasedHomotopyEquivalent.suspension 0 ?_⟩
  · show ((0 : ℕ) : ℤ) = k + D.numNegative - ((k : ℤ) + D.numNegative)
    simp
  · show ((0 : ℕ) : ℤ) = k + D.numNegative - ((k : ℤ) + D.numNegative)
    simp
  · exact (AreBasedHomotopyEquivalent.of_homeomorph h hh).trans
      (SpatialRefinement.areBasedHomotopyEquivalent_hocolim hk (r.transport e) r')

/-- Suspending the refinement does not change the spectrum. -/
theorem khovanovSpectrum_areStablyEquivalent_suspend (hF : IsKhovanovFunctor D J F P) {k : ℕ}
    (r : SpatialRefinement F k) :
    AreStablyEquivalent (khovanovSpectrum hF r) (khovanovSpectrum hF r.suspend) := by
  refine ⟨k + D.numNegative + 2, 2, 1, ?_, ?_,
    (AreBasedHomotopyEquivalent.of_homeomorph
      (IteratedSuspension.suspensionSuspension 1 1 (SpatialRefinement.Realization.basePoint r))
        rfl).symm.trans
      ((AreBasedHomotopyEquivalent.of_homeomorph r.suspensionRealization
        r.suspensionRealization_base).suspension 1)⟩
  · show ((2 : ℕ) : ℤ) = k + D.numNegative + 2 - ((k : ℤ) + D.numNegative)
    simp
  · show ((1 : ℕ) : ℤ) = k + D.numNegative + 2 - (((k + 1 : ℕ) : ℤ) + D.numNegative)
    push_cast
    ring

/-- For a planar diagram and either pair, any functors of that pair and any refinements in
dimensions above
the number of crossings give stably equivalent spectra. -/
theorem khovanovSpectrum_areStablyEquivalent (hD : D.IsPlanar)
    (hF : IsKhovanovFunctor D J F P) (hF' : IsKhovanovFunctor D J F' P) {k k' : ℕ}
    (hk : D.numCrossings < k) (hk' : D.numCrossings < k') (r : SpatialRefinement F k)
    (r' : SpatialRefinement F' k') :
    AreStablyEquivalent (khovanovSpectrum hF r) (khovanovSpectrum hF' r') := by
  wlog hle : k ≤ k' generalizing k k' F F'
  · exact (this hF' hF hk' hk r' r (Nat.le_of_not_le hle)).symm
  induction k', hle using Nat.le_induction with
  | base => exact khovanovSpectrum_areStablyEquivalent_of_eq_dimension hD hF hF' hk r r'
  | succ l hl ih =>
    have hl' : D.numCrossings < l := lt_of_lt_of_le hk hl
    obtain ⟨r₀⟩ := nonempty_spatialRefinement F' hl'.le
    exact (ih hl' r₀).trans ((khovanovSpectrum_areStablyEquivalent_suspend hF' r₀).trans
      (khovanovSpectrum_areStablyEquivalent_of_eq_dimension hD hF' hF' hk' r₀.suspend r'))

end LinkHomology

end Canon

end
