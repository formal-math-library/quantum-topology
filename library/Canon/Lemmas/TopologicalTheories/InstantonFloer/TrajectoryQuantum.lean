/-
A solution of the flow equation that never leaves a connection with a gap is constant.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay

/-!
# No small trajectories

If a solution of the flow equation stays for all times near a connection whose Hessian has a gap,
with small speed, the square mean of its velocity falls exponentially into every interval from
both ends and is bounded, so it vanishes: the solution is constant.  A trajectory that moves must
therefore leave a fixed neighbourhood of each such connection.

## Main results

* `FarTopology.InstantonClosed.exists_formVelocity_eq_zero_of_near`: the solution is constant.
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

variable {P : PerturbationFamily e} {π : P.Element}

/-- **A solution that stays near a connection with a gap, with small speed, is constant.** -/
theorem exists_formVelocity_eq_zero_of_near {γ : Form M} {C : ℝ} (hγ : IsConnection γ)
    (hC : 0 < C)
    (hgap : ∀ u, IsSmoothPair u → u.1 = 0 → ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤
      C * ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun) :
    ∃ R > 0, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      (∀ t, formVelocity A t = vectorField P π (A t)) →
        (∀ q i x, ‖A q i x - γ i x‖ ≤ R ∧ ‖formVelocity A q i x‖ ≤ R) →
          ∀ t, formVelocity A t = 0 := by
  obtain ⟨R, hR, r, hr, hdec⟩ := exists_decay_atTop_near hγ hC hgap
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  refine ⟨R, hR, fun A hA hA' hflow hnear t =>
    eq_zero_of_l2Inner_self_eq_zero (e := e)
      (fun a => (contMDiff_slice (isSmoothPath_formVelocity hA a) t).continuous)
      (le_antisymm ?_ (l2Inner_self_nonneg _))⟩
  set B := 3 * R * R * (Manifold.frameVolume e.toFun).real univ
  have hlim : Tendsto (fun a => B * Real.exp (-r * (t - a))) atBot (𝓝 0) := by
    simpa [neg_mul, mul_sub, sub_eq_add_neg, add_comm, mul_add] using
      (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atBot (-(r * t))
        (tendsto_id.const_mul_atBot hr))).const_mul B
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot t] with a ha
  exact (hdec A hA hA' a (fun q _ => hflow q) (fun q _ => hnear q) t ha).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_l2Inner_le hR.le
      (fun i x => (hnear a i x).2) fun i x => (hnear a i x).2)) (Real.exp_pos _).le)

end FarTopology.InstantonClosed
