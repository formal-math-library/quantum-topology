/-
The computable search for an almost normal sphere.
-/
import Canon.Lemmas.Links3.NormalSurface.SphereSearch
import Canon.Lemmas.Links3.Proofs.NormalSurface.FundamentalSolution
import Canon.Lemmas.Links3.Proofs.NormalSurface.SphereCandidate
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch

/-!
# The search for an almost normal sphere

The algorithm `NormalSurface.sphereSearch` works on the list of numbers of a gluing of tetrahedra.
It decides whether some fundamental solution of the matching equations is the coordinate vector of
an almost normal sphere.  Such a sphere is not the Haken sum of two surfaces.

## Main result

* `Published3.Links.SphereSearch.sphereSearch_iff`
-/

namespace Published3.Links.SphereSearch

open Published3.NormalSurface

/-- **The search** succeeds exactly when the official one does, in a gluing in which no edge is
glued to itself with its ends exchanged. -/
theorem sphereSearch_iff {n : ℕ} {g : TetrahedralGluing (Fin n)} (hrev : g.HasNoReversedEdge) :
    _root_.NormalSurface.sphereSearch g.numberList = true ↔ HasFundamentalSphere g := by
  rw [g.sphereSearch_iff, FundamentalSphere.hasFundamentalSphere_iff hrev]
  refine exists_congr fun x => ?_
  rw [FundamentalSolution.isIndecomposableSolution_iff]
  simp only [IsHilbertBasisElement, ← FundamentalSolution.solvesAll_iff,
    ← SphereCandidate.solvesAll_iff]
  refine and_congr_right fun hx => ?_
  rw [SphereCandidate.isOctagonal_iff, and_assoc, PieceCounts.hasEulerCharacteristic_iff hrev
    ((g.solvesAll_matchingEquations_iff x).1 hx.1)]
  norm_num [TetrahedralGluing.octagonCount]

end Published3.Links.SphereSearch
