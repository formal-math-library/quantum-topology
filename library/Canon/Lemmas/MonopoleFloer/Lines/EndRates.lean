/-
The functional and the rate on an end.
-/
import Canon.Lemmas.MonopoleFloer.Limits.PerturbedValue

/-!
# The functional and the rate on an end

The slices of a pair on an end of a four-manifold have a value of the functional and, where the
spinor is not zero, a rate.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.End.value`: the functional.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.HasRate`: a bound for the rate.
-/

open scoped Manifold ContDiff
open MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.End

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (e : S.End)
  (v : M → PairSpace)

/-- The functional at the time `t` on the end `e`. -/
def value (t : ℝ) : ℝ :=
  perturbedValue e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (e.slice v (e.sign * t))

/-- At the time `t` on the end `e` the spinor is not zero, and its rate without the perturbation is
at most `L`. -/
def HasRate (t L : ℝ) : Prop :=
  (e.slice v (e.sign * t)).2 ≠ 0 ∧
    rate e.datum.isLocalFrameOn e.datum.field 0 (blowUp e.datum.frame (e.slice v (e.sign * t))) ≤ L

end FurtherProofs.MonopoleKnot.SpincBundle.End
