import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CellularHomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationWellPointed
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementIndependence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementSuspension
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableSquare

/-!
# Squares of the refinements of one functor in all dimensions

A refinement of any dimension, however small, suspends to refinements of all larger dimensions,
and these all agree above the dimension of the cube. So a non-zero square on one refinement gives
one, as many degrees higher, on every refinement of large dimension.
-/

noncomputable section

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {n k k' e : ℕ} {F : BurnsideCubeFunctor n}

/-- Suspending a refinement `e` times moves a non-zero square up by `e` degrees. -/
theorem exists_hasSquare_refinement_add {m : ℕ} (r : SpatialRefinement F k)
    (h : HasSquare ({{RealizationCohomology.base r}} : Set (Set r.Realization)) m) :
    ∀ e, ∃ r' : SpatialRefinement F (k + e),
      HasSquare ({{RealizationCohomology.base r'}} : Set (Set r'.Realization)) (m + e)
  | 0 => ⟨r, h⟩
  | e + 1 => by
    obtain ⟨r', h'⟩ := exists_hasSquare_refinement_add r h e
    refine ⟨r'.suspend, ?_⟩
    exact ((isShift_of_basedEquivalence (AreBasedHomotopyEquivalent.of_homeomorph
      r'.suspensionRealization r'.suspensionRealization_base)).hasSquare_iff (m + e + 1)).1
      (((suspension_shift r'.isWellPointed_realization 1).1.hasSquare_iff (m + e)).2 h')

/-- A non-zero square on one refinement is one on every refinement of a larger dimension above
that of the cube, as many degrees higher. -/
theorem hasSquare_refinement_of_hasSquare {m : ℕ} (r : SpatialRefinement F k)
    (h : HasSquare ({{RealizationCohomology.base r}} : Set (Set r.Realization)) m)
    (he : k' = k + e) (hk : n < k') (r' : SpatialRefinement F k') :
    HasSquare ({{RealizationCohomology.base r'}} : Set (Set r'.Realization)) (m + e) := by
  subst he
  obtain ⟨r'', h''⟩ := exists_hasSquare_refinement_add r h e
  exact ((isShift_of_basedEquivalence
    (r''.areBasedHomotopyEquivalent_hocolim hk r')).hasSquare_iff (m + e)).1 h''

end Canon.ModTwoCochain

end
