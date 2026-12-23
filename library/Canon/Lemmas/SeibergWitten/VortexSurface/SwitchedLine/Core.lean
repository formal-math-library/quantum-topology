/-
The linearised monopole equations over a cylinder, made complex linear at some times.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts

/-!
# Variations given by quaternions

* `FurtherProofs.MonopoleKnot.SliceDatum.spinorTerm`: the projection to the spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.quaternionPath`: a variation given by quaternions, as a
  field over the cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.quaternionLp`: a square integrable variation given by
  quaternions, as a field over the cylinder.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace
open Manifold MeasureTheory UniformSpace WithLp

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot InstantonKnot.MetricBundle

variable {D : SliceDatum} {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
  WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}

variable (D) in
/-- The projection to the spinors. -/
def spinorTerm : D.ZeroTerm := prodTerm D.metric.sliceForms D.spinors (0, .id ℝ _)

variable (D)

/-- A variation given by quaternions, as a field over the cylinder. -/
def quaternionPath (V : ℝ → D.Slice → SpinorPair) : ℝ × D.Slice → PairSpace :=
  D.pathEquiv (fun t => (extendedSection.symm (V t)).1, fun t => (extendedSection.symm (V t)).2)

open Classical in
/-- A square integrable variation given by quaternions, as a field over the cylinder. -/
def quaternionLp (V : ℝ → D.Slice → SpinorPair) : Lp PairSpace 2 D.metric.cylinder.volume :=
  if h : MemLp (D.quaternionPath V) 2 D.metric.cylinder.volume then h.toLp else 0

end FurtherProofs.MonopoleKnot.SliceDatum
