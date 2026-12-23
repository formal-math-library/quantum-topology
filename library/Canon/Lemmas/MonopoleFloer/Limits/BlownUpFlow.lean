/-
Trajectories on the blow-up over parts of flow lines.
-/
import Canon.Lemmas.MonopoleFloer.Limits.LiftedFlow

/-!
# Trajectories on the blow-up over parts of flow lines

A flow line on an interval whose spinors do not vanish there lifts to the blow-up. Outside the
interval the time is changed, so that the spinors do not vanish at any time.

## Main result

* `FurtherProofs.MonopoleKnot.IsFlowOn.exists_isTrajectoryOn_blowUp`
-/

open scoped ContDiff Manifold Topology
open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten (direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- There are smooth functions that are the identity near an interval and stay near it. -/
private theorem exists_contDiff_eq_id {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    (h : Icc a b ⊆ U) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ U) ∧
      ∀ t ∈ Icc a b, f =ᶠ[𝓝 t] id := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU a (h (left_mem_Icc.2 hab))
  obtain ⟨δ', hδ', hδU'⟩ := Metric.isOpen_iff.1 hU b (h (right_mem_Icc.2 hab))
  obtain ⟨ε, hε, hεδ⟩ := exists_between (lt_min hδ hδ')
  have hεU (s : ℝ) (hs : |s - (a + b) / 2| ≤ (b - a) / 2 + ε) : s ∈ U := by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hεδ
    rcases lt_or_ge s a with h5 | h5
    · exact hδU (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    rcases lt_or_ge b s with h6 | h6
    · exact hδU' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact h ⟨h5, h6⟩
  let χ : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 + ε / 2, (b - a) / 2 + ε, by linarith, by linarith⟩
  refine ⟨fun t => χ t * (t - (a + b) / 2) + (a + b) / 2,
    (χ.contDiff.mul (contDiff_id.sub contDiff_const)).add contDiff_const, fun t => hεU _ ?_,
    fun t ht => ?_⟩
  · rw [add_sub_cancel_right, abs_mul, abs_of_nonneg χ.nonneg]
    rcases le_or_gt ((b - a) / 2 + ε) |t - (a + b) / 2| with h2 | h2
    · rw [χ.zero_of_le_dist (by rwa [Real.dist_eq]), zero_mul]
      linarith
    · exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans h2.le
  · filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := t) (by
      show t ∈ Metric.ball ((a + b) / 2) ((b - a) / 2 + ε / 2)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])] with s hs
    rw [hs, Pi.one_apply, one_mul, sub_add_cancel, id]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y} {a b : ℝ}

/-- **The path over a part of a flow line** moves against the gradient on the blow-up. -/
theorem IsFlowOn.exists_isTrajectoryOn_blowUp (hz : IsFlowOn he u p (Icc a b) z)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ∀ t, IsTame he u (p t))
    (hab : a ≤ b) (h0 : ∀ t ∈ Icc a b, (z t).2 ≠ 0) : ∃ γ, IsTrajectoryOn he u p (Icc a b) γ ∧
      ∀ t ∈ Icc a b, γ t = blowUp e (z t) := by
  have hU : IsOpen {t : ℝ | (z t).2 ≠ 0} := by
    have h1 : {t : ℝ | (z t).2 ≠ 0} = ⋃ y, {t | (z t).2 y ≠ 0} := by
      ext t
      simp [funext_iff]
    rw [h1]
    exact isOpen_iUnion fun y => isOpen_ne_fun (hz.1.2.continuous.comp (.prodMk_left y))
      continuous_const
  obtain ⟨f, hf, hfU, hf1⟩ := exists_contDiff_eq_id hU hab h0
  have hzf : IsSmoothFamily fun t => z (f t) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y =>
      (f p.1, p.2) := (hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨hz.1.1.comp h1, hz.1.2.comp h1⟩
  refine ⟨fun t => blowUp e (z (f t)), isTrajectoryOn_blowUp he hn hp hzf (fun t ht => ?_) hfU,
    fun t ht => congrArg (fun s => blowUp e (z s)) (hf1 t ht).self_of_nhds⟩
  have h2 : timeDeriv 1 (fun t => z (f t)) t = timeDeriv 1 z t := by
    rw [timeDeriv_one, timeDeriv_one]
    exact Prod.ext (funext fun y => ((hf1 t ht).fun_comp fun s => (z s).1 y).deriv_eq)
      (funext fun y => ((hf1 t ht).fun_comp fun s => (z s).2 y).deriv_eq)
  rw [h2, hz.2 t ht, show f t = t from (hf1 t ht).self_of_nhds]

end FurtherProofs.MonopoleKnot
