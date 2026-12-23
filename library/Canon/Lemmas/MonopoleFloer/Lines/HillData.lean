/-
Regular data from closed sets of classes near a hill.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Nearby
import Canon.Lemmas.MonopoleFloer.Lines.Enlargement
import Canon.Lemmas.MonopoleFloer.Push.ClosedRanges
import Canon.Lemmas.MonopoleFloer.Push.ClosedSets

/-!
# Data with hills at the ends of lines

A closed set of classes of a perturbation with a hill is the set of generators of a regular datum.
As a change of the datum without the hill it can be put at the ends of a line.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.change`: the change of the datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsClosedRange.counted`: the regular datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsClosedRange.enlargement`: larger closed sets.
-/

open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k)
  {R L : ℝ} {n : ℕ}

/-- The perturbation with a hill, where the pairs in the classes in `A` are allowed. -/
def change (n : ℕ) (A : Set (P.datum n).BlownUpClass) : D.Change where
  perturbation := (P.datum n).perturbation
  isTame := (P.datum n).isTame
  allowed := ((P.datum n).restrict A).allowed
  gaugeField_mem := ((P.datum n).restrict A).gaugeField_mem

variable {P} {R' L' : ℝ} {A A' : Set (P.datum n).BlownUpClass}

/-- The regular datum of a closed set of classes. -/
def IsClosedRange.counted (h : P.IsClosedRange R L A) (d : (P.datum n).OrientationData) :
    CountedDatum :=
  IsRegular.counted (D := (P.change n A).datum) (isRegular_restrict
    (fun x hx => let ⟨c, hc, hr⟩ := (h.isRange x).2 hx
      ⟨c, hc, (half_pos (P.isPush.pos n)).trans_le hr⟩)
    (P.isAdmissiblePerturbation n) h.mem_of_isTrajectory) d

/-- The regular datum of a larger closed set. -/
def IsClosedRange.enlargement (h : P.IsClosedRange R L A) (h' : P.IsClosedRange R' L' A')
    (hA : A ⊆ A') (d : (P.datum n).OrientationData) : (h.counted d).Enlargement where
  allowed := ((P.datum n).restrict A').allowed
  gaugeField_mem := ((P.datum n).restrict A').gaugeField_mem
  subset _ hx := hx.imp fun _ h => ⟨hA h.1, h.2⟩
  isRegular := (h'.counted d).isRegular

end FurtherProofs.MonopoleKnot.SliceDatum.Push
