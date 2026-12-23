import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapSeparation
import Canon.Published3.Surface.ClosedSurfaceType

/-!
# The types of closed surfaces: two versions that agree

A proof in the library labels the closed connected surfaces by
`Canon.FrobeniusWord.CrosscapLabel`: its label `nonorientable j` stands for the nonorientable
surface with `j + 1` crosscaps.  In the official library `ClosedSurfaceType` has the number of
crosscaps itself, a positive integer, in this place.

## Main definition

* `Published3.Links.ClosedSurface.crosscapLabelEquiv`: the bijection between the two sets of labels.

## Main result

* `Published3.Links.ClosedSurface.eulerGenus_crosscapLabelEquiv`: the defect of a label of the
  proof is the Euler genus of the type of surfaces.
-/

namespace Published3.Links.ClosedSurface

open Canon.FrobeniusWord (CrosscapLabel)

/-- The labels of the proof are the types of closed connected surfaces of the official library. The
orientable surface of genus `g` corresponds to itself, and the label `nonorientable j` of the proof
to the nonorientable surface with `j + 1` crosscaps. -/
def crosscapLabelEquiv : CrosscapLabel ≃ ClosedSurfaceType where
  toFun
    | .orientable g => .orientable g
    | .nonorientable j => .nonorientable j.succPNat
  invFun
    | .orientable g => .orientable g
    | .nonorientable k => .nonorientable k.natPred
  left_inv t := by cases t <;> simp
  right_inv t := by cases t <;> simp

/-- The orientable surface of genus `g` corresponds to itself. -/
theorem crosscapLabelEquiv_orientable (g : ℕ) :
    crosscapLabelEquiv (.orientable g) = .orientable g :=
  rfl

/-- The label `nonorientable j` of the proof corresponds to the nonorientable surface with `j + 1`
crosscaps. -/
theorem crosscapLabelEquiv_nonorientable (j : ℕ) :
    crosscapLabelEquiv (.nonorientable j) = .nonorientable j.succPNat :=
  rfl

/-- The defect of a label of the proof is the Euler genus of the type of surfaces it stands for. -/
theorem eulerGenus_crosscapLabelEquiv (t : CrosscapLabel) :
    (crosscapLabelEquiv t).eulerGenus = t.defect := by
  cases t <;> rfl

end Published3.Links.ClosedSurface
