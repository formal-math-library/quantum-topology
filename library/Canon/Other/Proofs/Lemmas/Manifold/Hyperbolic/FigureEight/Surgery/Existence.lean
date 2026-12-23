import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Lemmas.Knot.RationalSurgeryExists

/-!
# Surgeries on a figure-eight knot exist

A figure-eight link is a knot, so it has a surgery with every coefficient.

## Main results

* `Canon.Link.IsFigureEight.exists_isRationalSurgery`
-/

noncomputable section

namespace Canon

/-- A figure-eight link has one component. -/
theorem Link.IsFigureEight.isKnot {L : Link} (hL : L.IsFigureEight) : L.IsKnot :=
  hL.numComponents_eq.symm.trans (by decide +kernel)

/-- A figure-eight link has a Hausdorff surgery with every coefficient. -/
theorem Link.IsFigureEight.exists_isRationalSurgery {L : Link} (hL : L.IsFigureEight)
    (r : OnePoint ℚ) :
    ∃ (N : Type) (_ : TopologicalSpace N), T2Space N ∧ IsRationalSurgery L.sphereImage r N :=
  Knot.exists_isRationalSurgery ⟨L, hL.isKnot⟩ r

end Canon

end
