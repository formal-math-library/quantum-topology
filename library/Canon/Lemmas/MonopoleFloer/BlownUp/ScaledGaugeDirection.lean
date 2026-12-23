import Canon.Lemmas.MonopoleFloer.PathNorm

/-!
# Gauge directions are homogeneous

* `MonopoleFloer.gaugeDirection_smul`: gauge directions are homogeneous.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : BlownUp Y}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Gauge directions are homogeneous. -/
theorem gaugeDirection_smul (c : BlownUp Y) (r : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    gaugeDirection (e := e) he u c (r • f) = r • gaugeDirection (e := e) he u c f := by
  refine Prod.ext (funext fun y => funext fun k => ?_)
    (Prod.ext (mul_zero r).symm (funext fun y => mul_smul _ _ _))
  simp only [gaugeDirection, frameDeriv_const_smul k r (hf.mdifferentiableAt (by simp))]
  exact mul_left_comm _ _ _

end MonopoleFloer
