/-
The complexes of sets of classes near a hill.
-/
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum

/-!
# The complex of a set of classes near a hill

The signed counts of trajectories between the classes of a set on and beyond a hill are the matrix
entries of the complex of this set.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.differential`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Push.action`: the complex of a set.
-/

open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k)

/-- The differential of the complex of the classes in `A`. -/
def differential {n : ℕ} (d : (P.datum n).OrientationData) (A : Set (P.datum n).BlownUpClass) :
    Module.End ℤ (A →₀ ℤ) :=
  matrixEndomorphism fun x y => integralRigid d x y

/-- The action of the section on the complex of the classes in `A`. -/
def action {n : ℕ} (d : (P.datum n).OrientationData) (A : Set (P.datum n).BlownUpClass) :
    Module.End ℤ (A →₀ ℤ) :=
  matrixEndomorphism fun x y => integralCut d (P.cut n) x y

end FurtherProofs.MonopoleKnot.SliceDatum.Push
