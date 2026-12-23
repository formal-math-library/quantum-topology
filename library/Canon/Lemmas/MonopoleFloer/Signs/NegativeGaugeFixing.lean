import Canon.MonopoleFloer.Orientation

/-!
# The gauge fixing of the opposite pair

* `MonopoleFloer.gaugeFixing_neg`: the gauge fixing of the opposite pair.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

section Fixing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [CompactSpace Y] [T2Space Y] in
/-- The gauge fixing of the opposite pair. -/
theorem gaugeFixing_neg (c : BlownUp Y) (x : Field Y) :
    gaugeFixing he u c (-x) = -gaugeFixing he u c x := by
  funext y
  have h1 (i : Fin 3) : frameDeriv e i (fun z => -x.1 z i) y =
      -frameDeriv e i (fun z => x.1 z i) y := by
    change frameDeriv e i (-fun z => x.1 z i) y = _
    rw [frameDeriv, mfderiv_neg]
    rfl
  simp only [gaugeFixing, h1, Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, inner_neg_right,
    integral_neg, mul_neg, ← neg_add, Finset.sum_neg_distrib]

end Fixing

end MonopoleFloer
