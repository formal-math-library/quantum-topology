import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# Continuous forms with square mean zero vanish

* `FarTopology.InstantonClosed.eq_zero_of_l2Inner_self_eq_zero`: a continuous form of square mean
  zero vanishes.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o}

omit [T2Space M] in
/-- A continuous form of square mean zero vanishes. -/
theorem eq_zero_of_l2Inner_self_eq_zero {b : Form M} (hb : ∀ a, Continuous (b a))
    (h : l2Inner e b b = 0) : b = 0 := by
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
    (integrable_inner_forms e hb hb)).1 h
  have hz' := (continuous_finsetSum _ fun a _ => (hb a).inner (hb a)).ae_eq_iff_eq
    (Manifold.frameVolume e.toFun) continuous_const |>.1 hz
  funext a x
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => real_inner_self_nonneg)).1 (congrFun hz' x) a (Finset.mem_univ a))

end FarTopology.InstantonClosed
