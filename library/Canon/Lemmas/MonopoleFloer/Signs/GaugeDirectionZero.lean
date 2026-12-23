import Canon.Lemmas.MonopoleFloer.BlownUp.ScaledGaugeDirection

/-!
# The gauge direction of zero

* `MonopoleFloer.gaugeDirection_zero`: the gauge direction of zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The gauge direction of zero. -/
theorem gaugeDirection_zero (c : BlownUp Y) : gaugeDirection (e := e) he u c 0 = 0 := by
  have h := gaugeDirection_smul (he := he) (u := u) c 0 (f := 0) contMDiff_const
  rwa [zero_smul, zero_smul] at h

end Linear

end MonopoleFloer
