/-
Parts of the objects of paths in the theory of surfaces with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.ApartParts
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.ZeroParts
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SignedSurfaces
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.ApartStructures
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PairStructures

/-!
# Parts of paths with signs

In the theory of surfaces with signs the object of a path is the homology of a complex whose basis
is divided into classes.  So paths without common generators have only zero in common, and a path
that is made up of paths without homology has no homology.

## Main results

* `RefinedNotions.SignedNaturality.hasApartParts_signedSurfaces`: paths without common generators.
* `RefinedNotions.SignedNaturality.isDetectedByParts_signedSurfaces`: paths made up of zero objects.
-/

open Set FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality
open scoped ENNReal

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Paths without common generators** have only zero in common. -/
theorem hasApartParts_signedSurfaces : signedSurfaces.HasApartParts :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h₁ hκ hd _ _ _ =>
    eq_zero_of_comp_circleCarry_eq h h₁ hd (hW := hκ.classMap) (hW₁ := hκ.classMap)

/-- **Paths made up of zero objects** have the object zero. -/
theorem isDetectedByParts_signedSurfaces : signedSurfaces.IsDetectedByParts :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hκ => isZero_circleComplex hκ.classMap

end RefinedNotions.SignedNaturality
