/-
The junction of a chord off its window: the bridge run at the height of the junction is the arc
to first order, and the height takes every value.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionBridge

/-!
# The junction of a chord off its window

The last curve of the family of a junction is the bridge between the two legs, run at the height
`H`. Off the window of the junction this curve is the arc itself, and at the two ends of the
window the two curves agree to first order: the difference vanishes on one side of the end.

## Main results

* `RibbonGraphB.deriv_eq_zero_of_forall_le` and `RibbonGraphB.deriv_eq_zero_of_forall_ge`: a
  differentiable curve that vanishes on one side of a point has derivative zero at the point.
* `RibbonGraphB.ArcJunction.bridge_H_of_notMem`: off the window the bridge run at the height
  `H` is the arc, with its framing, to first order.
* `RibbonGraphB.ArcJunction.deriv_add_bridge_sub`: the same along a change of parameter.
* `RibbonGraphB.ArcJunction.exists_H_eq`: the height `H` takes every value strictly between
  `0` and `1` strictly inside the arc.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve that is differentiable at a point and vanishes before it has derivative zero
there. -/
theorem deriv_eq_zero_of_forall_le {c : ℝ → E} {s : ℝ} (hc : DifferentiableAt ℝ c s)
    (h : ∀ t ≤ s, c t = 0) : deriv c s = 0 := by
  have h1 : HasDerivWithinAt c (deriv c s) (Iic s) s := hc.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt c 0 (Iic s) s :=
    (hasDerivWithinAt_const s (Iic s) (0 : E)).congr (fun t ht => h t ht) (h s le_rfl)
  exact (uniqueDiffWithinAt_Iic s).eq_deriv _ h1 h2

/-- A curve that is differentiable at a point and vanishes after it has derivative zero
there. -/
theorem deriv_eq_zero_of_forall_ge {c : ℝ → E} {s : ℝ} (hc : DifferentiableAt ℝ c s)
    (h : ∀ t, s ≤ t → c t = 0) : deriv c s = 0 := by
  have h1 : HasDerivWithinAt c (deriv c s) (Ici s) s := hc.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt c 0 (Ici s) s :=
    (hasDerivWithinAt_const s (Ici s) (0 : E)).congr (fun t ht => h t ht) (h s le_rfl)
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h2

namespace ArcJunction

variable (J : ArcJunction)

/-- The difference of the bridge run at the height `H` and the arc is smooth. -/
theorem contDiff_bridge_H_sub {δ : ℝ} (hδ : 0 < δ) (h₀ : 2 * δ * J.botLen ≤ J.room)
    (h₁ : 2 * δ * J.topLen ≤ J.room) :
    ContDiff ℝ ∞ fun v => J.bridge δ (J.H v) - J.γ v := by
  have e : (fun v => J.bridge δ (J.H v) - J.γ v) = fun v => J.curve δ (1, v) - J.γ v := by
    funext v
    rw [J.curve_one_eq_bridge hδ h₀ h₁ v]
  rw [e]
  exact ((J.contDiff_curve δ).comp (contDiff_const.prodMk contDiff_id)).sub J.contDiff_γ

/-- **Off the window the bridge is the arc to first order.** At a parameter off the open
window of the junction, ends included, the bridge run at the height `H` is at the point of the
arc, with the framing of the arc, and the two curves have the same velocity. -/
theorem bridge_H_of_notMem {δ : ℝ} (hδ : 0 < δ) (h₀ : 2 * δ * J.botLen ≤ J.room)
    (h₁ : 2 * δ * J.topLen ≤ J.room) {v : ℝ}
    (hv : v ∉ Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen)) :
    J.bridge δ (J.H v) = J.γ v ∧ J.bridgeFrame δ (J.H v) = J.ν v ∧
      deriv (fun v => J.bridge δ (J.H v) - J.γ v) v = 0 := by
  have hzero : ∀ t, t ∉ Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen) →
      J.bridge δ (J.H t) - J.γ t = 0 := by
    intro t ht
    rw [← J.curve_one_eq_bridge hδ h₀ h₁ t, (J.curve_of_notMem hδ 1 ht).1, sub_self]
  have hdiff : DifferentiableAt ℝ (fun v => J.bridge δ (J.H v) - J.γ v) v :=
    ((J.contDiff_bridge_H_sub hδ h₀ h₁).differentiable (by simp)) v
  refine ⟨by rw [← J.curve_one_eq_bridge hδ h₀ h₁ v, (J.curve_of_notMem hδ 1 hv).1],
    by rw [← J.frame_one_eq_bridgeFrame hδ h₀ h₁ v, (J.curve_of_notMem hδ 1 hv).2], ?_⟩
  rcases le_or_gt v (J.lo + δ * J.botLen) with h | h
  · exact deriv_eq_zero_of_forall_le hdiff fun t ht =>
      hzero t fun ht' => absurd ht'.1 (not_lt.2 (ht.trans h))
  · have h' : J.hi - δ * J.topLen ≤ v := by
      by_contra hcon
      exact hv ⟨h, not_le.1 hcon⟩
    exact deriv_eq_zero_of_forall_ge hdiff fun t ht =>
      hzero t fun ht' => absurd ht'.2 (not_lt.2 (h'.trans ht))

/-- **Off the window the moved ribbon is the ribbon to first order.** Let `σ` be a curve and `w`
a change of parameter, both differentiable at `s`, with `w s` off the open window of the
junction. Then the curve `σ`, moved by the difference of the bridge run at the height `H` and
the arc in the parameter `w`, has at `s` the velocity of `σ`. -/
theorem deriv_add_bridge_sub {δ : ℝ} (hδ : 0 < δ) (h₀ : 2 * δ * J.botLen ≤ J.room)
    (h₁ : 2 * δ * J.topLen ≤ J.room) {σ : ℝ → ℝ × ℝ × ℝ} {w : ℝ → ℝ} {s : ℝ}
    (hσ : DifferentiableAt ℝ σ s) (hw : DifferentiableAt ℝ w s)
    (hv : w s ∉ Ioo (J.lo + δ * J.botLen) (J.hi - δ * J.topLen)) :
    deriv (fun s => σ s + (J.bridge δ (J.H (w s)) - J.γ (w s))) s = deriv σ s := by
  have hdiff : DifferentiableAt ℝ (fun v => J.bridge δ (J.H v) - J.γ v) (w s) :=
    ((J.contDiff_bridge_H_sub hδ h₀ h₁).differentiable (by simp)) (w s)
  have hc : HasDerivAt (fun s => J.bridge δ (J.H (w s)) - J.γ (w s))
      (deriv w s • deriv (fun v => J.bridge δ (J.H v) - J.γ v) (w s)) s :=
    hdiff.hasDerivAt.scomp s hw.hasDerivAt
  rw [(J.bridge_H_of_notMem hδ h₀ h₁ hv).2.2, smul_zero] at hc
  have h2 := hσ.hasDerivAt.add hc
  rw [add_zero] at h2
  exact h2.deriv

/-- The height `H` takes every value strictly between `0` and `1` at a parameter strictly inside
the arc. -/
theorem exists_H_eq {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) : ∃ v ∈ Ioo J.lo J.hi, J.H v = η := by
  have h := intermediate_value_Ioo J.lo_lt_hi.le J.contDiff_H.continuous.continuousOn
  rw [J.H_lo, J.H_hi] at h
  obtain ⟨v, hv, hvη⟩ := h hη
  exact ⟨v, hv, hvη⟩

end ArcJunction

end RibbonGraphB

end
