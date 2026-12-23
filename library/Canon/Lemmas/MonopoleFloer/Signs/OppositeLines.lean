/-
Signs of the linearised monopole equations on paths which are read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators

/-!
# Opposite signs on paths

The linearised monopole equations over a cylinder are operators on square integrable paths.  If the
paths are read backwards, then these are opposite operators, and they have coherent signs, too.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.oppositeSigns`: these signs.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.opposite`: they are coherent.
-/

open MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (σ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs))))

/-- The signs of operators on paths which are read backwards. -/
def oppositeSigns (s t : D.Limit) :
    BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs))) :=
  (σ s t).carried backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv

variable {σ}

/-- **Opposite signs** are coherent. -/
theorem IsPathLine.opposite (h : IsPathLine β ρ σ) :
    IsGreenLine (H := Completion (SmoothSection D.pairs)) (one_mul 1)
      (oppositeOperator (D.green β)) (fun s => β - s.term) (oppositeSigns σ) := by
  have h1 := h.isGreenLine.opposite (σ' := 1) (hσ' := one_mul 1) (by norm_num)
  simp only [neg_sub] at h1
  exact h1

end FurtherProofs.MonopoleKnot.SliceDatum
