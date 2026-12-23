/-
Interval bundles as fibre bundles.
-/
import Canon.Topology.FiberBundle.Classical
import Canon.Topology.IBundle

/-!
# Interval bundles

An interval bundle is a locally trivial fibre bundle whose fibre is the closed unit interval.

## Main results

* `SharedLemmasB.IntervalBundles.isIBundle_iff`: the two notions agree.
-/

namespace SharedLemmasB.IntervalBundles

/-- An interval bundle is a fibre bundle whose fibre is the unit interval. -/
theorem isIBundle_iff {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} :
    IsIBundle p ↔ Bundle.IsFiberBundle unitInterval p :=
  Iff.rfl

end SharedLemmasB.IntervalBundles
