/-
Flows in cap coordinates at the scale of the cap.
-/
import Canon.Lemmas.RicciFlow.Continuation.ChartBound
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicBall
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.CapChart
import Canon.Lemmas.Riemannian.Surgery.Existence.LimitNonneg
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.PinchedLimit

/-!
# The flow in the coordinates of a cap

Multiplied by the scale of its cap and read in that cap's coordinates, a bubbling-off solution is a
flow from nearly the standard cap.  Pinching is invariant under parabolic rescaling, so this flow
consists of multiples by `Q (1 + s)` of metrics that are pinched at nonnegative times; hence late
caps need not be small in absolute terms.

* `Riemannian.HamiltonIvey.IsPinchedIn.const_smul`: pinching under rescaling.
* `Riemannian.Surgery.History.capFlow`: the rescaled flow.
* `Riemannian.Surgery.History.isPinchedScaled_capFlow`: its pinching along a sequence of caps.
* `Riemannian.Surgery.History.exists_isStandardSolution_of_capCharts`: its limits are standard
  solutions.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

namespace HamiltonIvey

open Coord in
/-- Pinching at the time `u` of a metric is pinching of its multiple by `c` at the time
`c (1 + u) - 1`. -/
theorem IsPinchedIn.const_smul {g : Space 3 → Form 3} {V : Set (Space 3)} {y : Space 3} {u c : ℝ}
    (hp : IsPinchedIn g y u) (hg : IsMetricOn g V) (hy : y ∈ V) (hc : 0 < c) (hu : 0 < 1 + u) :
    IsPinchedIn (fun z => c • g z) y (c * (1 + u) - 1) := by
  have hR : scal (fun z => c • g z) y = c⁻¹ * scal g y := hg.scal_const_smul hy hc
  have hd : ∀ w : Fin 3 → ℝ, defect (fun z => c • g z) y w = c⁻¹ * defect g y w := fun w => by
    simp only [defect, hR, form, gram_smul, ric, riem, hg.curvature_const_smul hy hc,
      mul_assoc, ← Finset.mul_sum]
    ring
  refine ⟨?_, fun w hw hX => ?_⟩
  · have := mul_le_mul_of_nonneg_left hp.1 (inv_pos.2 hc).le
    rw [hR, add_sub_cancel, mul_comm c, ← div_div, div_eq_inv_mul]
    exact this
  · rw [hd, add_sub_cancel, mul_inv, mul_le_mul_iff_right₀ (inv_pos.2 hc)] at hX
    have := mul_le_mul_of_nonneg_left (hp.2 w hw hX) (inv_pos.2 hc).le
    rw [hd, hR, add_sub_cancel]
    refine le_trans (le_of_eq ?_) this
    simp only [bound]
    rw [show c * (1 + u) * (c⁻¹ * defect g y w) = (1 + u) * defect g y w by field_simp]
    ring

end HamiltonIvey

namespace Surgery.History

universe u

variable {P : SurgeryParams} {S : Stage.{u}} {s δ Q r : ℝ}

/-- The flow seen through coordinates of a cap made at the time `s`, at its scale `Q`. -/
def capFlow (H : History S) (s Q : ℝ) (ι : Space 3 → S.space.carrier) (t : ℝ) (z : Space 3) :
    Form 3 :=
  Q • H.family ι (max s (Q⁻¹ * t + s)) z

/-- It starts at the rescaled metric of the cap. -/
theorem capFlow_zero (H : History S) (s Q : ℝ) (ι : Space 3 → S.space.carrier) :
    H.capFlow s Q ι 0 = fun z => Q • H.family ι s z :=
  funext fun z => by simp [capFlow]

/-- It ends at the rescaled metric of the present time. -/
theorem capFlow_last (H : History S) (hs : s ≤ S.finish) (hQ : Q ≠ 0)
    (ι : Space 3 → S.space.carrier) :
    H.capFlow s Q ι ((S.finish - s) * Q) =
      fun z => Q • pullback (S.metric S.finish) ι z := by
  have e : Q⁻¹ * ((S.finish - s) * Q) + s = S.finish := by field_simp; ring
  funext z
  rw [capFlow, e, max_eq_right hs, family_eq_of_start_le S.start_lt_finish.le]

/-- It is a flow, at every scale `W`. -/
theorem IsCapChart.isFlowOn_capFlow {H : History S} {ι : Space 3 → S.space.carrier}
    (hι : H.IsCapChart s δ Q r ι) (hH : H.IsBubblingOff P) {W : ℝ} (hW : 0 < W) :
    Coord.IsFlowOn (H.capFlow s W ι) (Icc 0 ((S.finish - s) * W)) (Metric.ball 0 r) := by
  have h := ((hH.isFlowOn_family Metric.isOpen_ball hι.contMDiffOn hι.injective_mfderiv
    hι.unscathed).comp_add (d := s) (J := Icc 0 (S.finish - s))
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).scale
    (c := W⁻¹) (J := Icc 0 ((S.finish - s) * W)) (inv_pos.2 hW) fun t ht =>
      ⟨mul_nonneg (inv_pos.2 hW).le ht.1, by
        rw [inv_mul_eq_div, div_le_iff₀ hW]
        exact ht.2⟩
  simp only [inv_inv] at h
  exact h

/-- The rescaled metrics are multiples by `W (1 + s)` of pinched ones. -/
theorem IsCapChart.exists_pinched_capFlow {H : History S} {ι : Space 3 → S.space.carrier}
    (hι : H.IsCapChart s δ Q r ι) (hH : H.IsBubblingOff P) {W : ℝ} (hW : 0 < W) (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∈ Icc 0 ((S.finish - s) * W)) {y : Space 3} (hy : y ∈ Metric.ball (0 : Space 3) r)
    {B : ℝ} (hb : Coord.scal (H.family ι (W⁻¹ * t + s)) y ≤ B * W) :
    ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (u : ℝ), IsMetricOn g V ∧ y ∈ V ∧ 0 ≤ u ∧
      HamiltonIvey.IsPinchedIn g y u ∧ Coord.scal g y ≤ B * (W * (1 + s)) ∧
      H.capFlow s W ι t = fun z => (W * (1 + s)) • g z := by
  have hu : W⁻¹ * t + s ∈ Icc s S.finish :=
    ⟨le_add_of_nonneg_left (mul_nonneg (inv_pos.2 hW).le ht.1), by
      rw [← le_sub_iff_add_le, inv_mul_eq_div, div_le_iff₀ hW]
      exact ht.2⟩
  have h1 : 0 < 1 + s := by linarith
  have hm : IsMetricOn (H.family ι (W⁻¹ * t + s)) (Metric.ball 0 r) := by
    simpa only [max_eq_right hu.1] using (hH.isFlowOn_family Metric.isOpen_ball
      hι.contMDiffOn hι.injective_mfderiv hι.unscathed).isMetricOn (W⁻¹ * t + s)
  refine ⟨_, Metric.ball 0 r, (1 + s)⁻¹ * (1 + (W⁻¹ * t + s)) - 1,
    hm.smul (inv_pos.2 h1), hy, ?_, (hH.isPinchedIn_family Metric.isOpen_ball
      hι.contMDiffOn hι.injective_mfderiv hι.unscathed hu hy).const_smul hm hy
      (inv_pos.2 h1) (by linarith [hu.1]), ?_, ?_⟩
  · rw [sub_nonneg, inv_mul_eq_div, one_le_div₀ h1]
    linarith [hu.1]
  · rw [hm.scal_const_smul hy (inv_pos.2 h1), inv_inv]
    exact (mul_le_mul_of_nonneg_left hb h1.le).trans_eq (by ring)
  · funext z
    rw [capFlow, max_eq_right hu.1, smul_smul, mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]

/-- **Pinching of the rescaled flows.** With `R ≤ B Q k` along caps the flows at their scales are
made of multiples by `Q k (1 + s k)` of pinched metrics. -/
theorem isPinchedScaled_capFlow {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
    {H : ∀ k, History (S k)} (hbo : ∀ k, (H k).IsBubblingOff (P k))
    {ι : ∀ k, Space 3 → (S k).space.carrier} {s δ Q R : ℕ → ℝ} {B : ℝ}
    (hR : Tendsto R atTop atTop) (hs0 : ∀ k, 0 ≤ s k) (hQ0 : ∀ k, 0 < Q k)
    (hι : ∀ k, (H k).IsCapChart (s k) (δ k) (Q k) (R k) (ι k))
    (hb : ∀ k, ∀ t ∈ Icc (s k) (S k).finish, ∀ y ∈ Metric.ball (0 : Space 3) (R k),
      Coord.scal ((H k).family (ι k) t) y ≤ B * Q k) :
    IsPinchedScaled (fun k => (H k).capFlow (s k) (Q k) (ι k)) (fun k => Q k * (1 + s k))
      (fun k => ((S k).finish - s k) * Q k) B := fun r => by
  filter_upwards [hR.eventually_ge_atTop r] with k hk t ht y hy
  have hy' := Metric.ball_subset_ball hk hy
  exact (hι k).exists_pinched_capFlow (hbo k) (hQ0 k) (hs0 k) ht hy'
    (hb k _ ⟨le_add_of_nonneg_left (mul_nonneg (inv_pos.2 (hQ0 k)).le ht.1), by
      rw [← le_sub_iff_add_le, inv_mul_eq_div, div_le_iff₀ (hQ0 k)]
      exact ht.2⟩ y hy')

/-- **Limits of caps.** Caps of vanishing quality with coordinates on larger and larger balls, with
`R ≤ B Q k` since their making and `Q k (1 + s k) → ∞`, have a subsequence of rescaled flows that
tends to a standard solution, up to a time that they all reach. -/
theorem exists_isStandardSolution_of_capCharts {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
    {H : ∀ k, History (S k)} (hbo : ∀ k, (H k).IsBubblingOff (P k))
    {ι : ∀ k, Space 3 → (S k).space.carrier} {s δ Q R : ℕ → ℝ} {T B : ℝ} (hT : 0 < T)
    (hs0 : ∀ k, 0 ≤ s k) (hQ0 : ∀ k, 0 < Q k)
    (hQ : Tendsto (fun k => Q k * (1 + s k)) atTop atTop) (hδ0 : ∀ k, 0 < δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) (hR : Tendsto R atTop atTop)
    (hι : ∀ k, (H k).IsCapChart (s k) (δ k) (Q k) (R k) (ι k))
    (hlife : ∀ τ ∈ Ioo 0 T, ∀ᶠ k in atTop, s k + τ / Q k ≤ (S k).finish)
    (hb : ∀ k, ∀ t ∈ Icc (s k) (S k).finish, ∀ y ∈ Metric.ball (0 : Space 3) (R k),
      Coord.scal ((H k).family (ι k) t) y ≤ B * Q k) :
    ∃ (φ : ℕ → ℕ) (G : ℝ → Space 3 → Form 3), StrictMono φ ∧ IsStandardSolution G T ∧
      ∀ τ ∈ Ioo 0 T, ∀ K, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l
          (fun z => Q (φ k) • (H (φ k)).family (ι (φ k)) (s (φ k) + p.1 / Q (φ k)) z) p.2)
          (fun p => iteratedFDeriv ℝ l (G p.1) p.2) atTop (Icc 0 τ ×ˢ K) := by
  set F := fun k => (H k).capFlow (s k) (Q k) (ι k) with hF
  have hage : ∀ τ ∈ Ioo 0 T, ∀ᶠ k in atTop, τ ≤ ((S k).finish - s k) * Q k := fun τ hτ =>
    (hlife τ hτ).mono fun k hk => by
      rw [← div_le_iff₀ (hQ0 k)]
      linarith
  have hflow : ∀ τ ∈ Ioo 0 T, ∀ r : ℝ, ∀ᶠ k in atTop,
      Coord.IsFlowOn (F k) (Icc 0 τ) (Metric.ball 0 r) := fun τ hτ r =>
    ((hR.eventually_ge_atTop r).and (hage τ hτ)).mono fun k hk =>
      (((hι k).mono hk.1).isFlowOn_capFlow (hbo k) (hQ0 k)).mono (Icc_subset_Icc_right hk.2)
  have hpinch := isPinchedScaled_capFlow hbo hR hs0 hQ0 hι hb
  obtain ⟨φ, G, hφ, hG, hlim⟩ := exists_isStandardSolution_of_pinched hT hflow
    (fun K hK l => tendstoUniformlyOn_of_close_capCoord hδ0 hδ hR
      (fun r => (hflow (T / 2) ⟨half_pos hT, half_lt_self hT⟩ r).mono fun k hk =>
        (hk.isMetricOn 0).contDiffOn)
      (fun k j hj x hx => by
        simp only [hF, capFlow_zero]
        exact (hι k).close j hj x hx) hK l)
    hQ (fun τ hτ => ⟨B, fun r => ((hpinch r).and (hage τ hτ)).mono fun k hk t ht y hy =>
      hk.1 t ⟨ht.1, ht.2.trans hk.2⟩ y hy⟩)
  refine ⟨φ, G, hφ, hG, fun τ hτ K hK l =>
    (hlim τ hτ K hK l).congr (Eventually.of_forall fun k p hp => ?_)⟩
  refine congrArg (fun f => iteratedFDeriv ℝ l f p.2) (funext fun z => ?_)
  simp only [hF, capFlow, inv_mul_eq_div, add_comm (p.1 / Q (φ k)),
    max_eq_right (le_add_of_nonneg_right (div_nonneg hp.1.1 (hQ0 _).le))]

end Surgery.History

end Riemannian

end
