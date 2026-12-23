/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.JunctionFamily

/-!
# The last curve of the junction of an arc is the bridge

The family of curves of the junction of an arc that crosses the square of a chart along a chord
(`RibbonGraphB.ArcJunction.curve`) ends, at the time `1`, with the bridge between the two legs of
the arc (`RibbonGraphB.ArcJunction.bridge`), run at the height `H`
(`RibbonGraphB.ArcJunction.curve_one_eq_bridge`); its framings end with the framing of the
bridge (`RibbonGraphB.ArcJunction.frame_one_eq_bridgeFrame`).

Both follow from one identity of weights (`RibbonGraphB.ArcJunction.add_blend_smul_eq`): near
the bottom base the height `H` is the time of the leg below the square times its speed, near the
top base it is the time of the leg above, and for a small width the two splicing zones lie in
these two ends of the arc, where the standard path is vertical.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

namespace ArcJunction

variable (J : ArcJunction)

/-! ### (F1) the last curve is the bridge run at the height `H` -/

/-- **The glue of the junction.**  At the height `H v` the two splicing weights of the bridge
are the two factors of the weight of the junction at `v`, the legs of the bridge are at the
point of parameter `v` where their weights are not `1`, and one of the two weights is `1`.  So
for any curve `g` and any map `N` of the plane the combination of `g v` and of the value of `N`
on the path with the weight of the junction is the combination of the bridge. -/
theorem add_blend_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (g : ℝ → E)
    (N : ℝ × ℝ → E) {δ : ℝ} (hδ : 0 < δ) (h₀ : 2 * δ * J.botLen ≤ J.room)
    (h₁ : 2 * δ * J.topLen ≤ J.room) (v : ℝ) :
    g v + J.blend δ v • (N (chordCol J.x₀ J.x₁ (J.H v), J.H v) - g v) =
      N (chordCol J.x₀ J.x₁ (J.H v), J.H v) +
        (1 - smoothStep δ (2 * δ) (J.H v / J.botSpeed)) •
          (g (J.lo + J.H v / J.botSpeed * J.botLen) - N (J.x₀, J.H v)) +
        (1 - smoothStep δ (2 * δ) ((1 - J.H v) / J.topSpeed)) •
          (g (J.hi - (1 - J.H v) / J.topSpeed * J.topLen) - N (J.x₁, J.H v)) := by
  have hQ0 : 0 < deriv J.Q J.lo := J.deriv_Q_pos _ (left_mem_Icc.2 J.lo_lt_hi.le)
  have hQ1 : 0 < deriv J.Q J.hi := J.deriv_Q_pos _ (right_mem_Icc.2 J.lo_lt_hi.le)
  have hb := J.botLen_pos
  have ht := J.topLen_pos
  have hbs : 0 < J.botSpeed := mul_pos hb hQ0
  have hts : 0 < J.topSpeed := mul_pos ht hQ1
  have hδ2 : δ < 2 * δ := by linarith
  have hroom := J.room_le
  have hmono : StrictMono J.H := strictMono_of_deriv_pos J.deriv_H_pos
  have hHb : J.H (J.lo + J.room) = deriv J.Q J.lo * J.room := by
    rw [J.H_bot _ le_rfl, add_sub_cancel_left]
  have hHt : J.H (J.hi - J.room) = 1 - deriv J.Q J.hi * J.room := by
    rw [J.H_top _ le_rfl, sub_sub_cancel]
  have hb2 : 2 * δ * J.botSpeed ≤ deriv J.Q J.lo * J.room := by
    have := mul_le_mul_of_nonneg_left h₀ hQ0.le
    unfold botSpeed
    linarith
  have ht2 : 2 * δ * J.topSpeed ≤ deriv J.Q J.hi * J.room := by
    have := mul_le_mul_of_nonneg_left h₁ hQ1.le
    unfold topSpeed
    linarith
  have hbl := J.H_bot_le
  have htl := J.H_top_le
  rcases le_or_gt v (J.lo + J.room) with hv | hv
  · -- near the bottom base
    have hH : J.H v = deriv J.Q J.lo * (v - J.lo) := J.H_bot v hv
    have hH3 : J.H v ≤ 1 / 3 := by
      rw [hH]
      exact (mul_le_mul_of_nonneg_left (by linarith) hQ0.le).trans hbl
    have hdiv : J.H v / J.botSpeed = (v - J.lo) / J.botLen := by
      rw [div_eq_div_iff hbs.ne' hb.ne', hH, botSpeed]
      ring
    have hpt : J.lo + J.H v / J.botSpeed * J.botLen = v := by
      rw [hdiv, div_mul_cancel₀ _ hb.ne']
      ring
    have hσt : smoothStep δ (2 * δ) ((1 - J.H v) / J.topSpeed) = 1 :=
      smoothStep_of_ge hδ2 (by rw [le_div_iff₀ hts]; linarith)
    have hσt' : smoothStep δ (2 * δ) ((J.hi - v) / J.topLen) = 1 :=
      smoothStep_of_ge hδ2 (by rw [le_div_iff₀ ht]; linarith)
    rw [blend, hσt', hσt, hdiv, ← hdiv, hpt, chordCol_of_le hH3, mul_one, hdiv]
    module
  · rcases le_or_gt (J.hi - J.room) v with hv' | hv'
    · -- near the top base
      have hH : J.H v = 1 - deriv J.Q J.hi * (J.hi - v) := J.H_top v hv'
      have hH3 : 2 / 3 ≤ J.H v := by
        rw [hH]
        have := (mul_le_mul_of_nonneg_left (show J.hi - v ≤ J.room by linarith) hQ1.le).trans htl
        linarith
      have hdiv : (1 - J.H v) / J.topSpeed = (J.hi - v) / J.topLen := by
        rw [div_eq_div_iff hts.ne' ht.ne', hH, topSpeed]
        ring
      have hpt : J.hi - (1 - J.H v) / J.topSpeed * J.topLen = v := by
        rw [hdiv, div_mul_cancel₀ _ ht.ne']
        ring
      have hσb : smoothStep δ (2 * δ) (J.H v / J.botSpeed) = 1 :=
        smoothStep_of_ge hδ2 (by rw [le_div_iff₀ hbs]; linarith)
      have hσb' : smoothStep δ (2 * δ) ((v - J.lo) / J.botLen) = 1 :=
        smoothStep_of_ge hδ2 (by rw [le_div_iff₀ hb]; linarith)
      rw [blend, hσb', hσb, hdiv, ← hdiv, hpt, chordCol_of_ge hH3, one_mul, hdiv]
      module
    · -- in the middle
      have hH1 : deriv J.Q J.lo * J.room < J.H v := hHb ▸ hmono hv
      have hH2 : J.H v < 1 - deriv J.Q J.hi * J.room := hHt ▸ hmono hv'
      have hσb : smoothStep δ (2 * δ) (J.H v / J.botSpeed) = 1 :=
        smoothStep_of_ge hδ2 (by rw [le_div_iff₀ hbs]; linarith)
      have hσt : smoothStep δ (2 * δ) ((1 - J.H v) / J.topSpeed) = 1 :=
        smoothStep_of_ge hδ2 (by rw [le_div_iff₀ hts]; linarith)
      have hσb' : smoothStep δ (2 * δ) ((v - J.lo) / J.botLen) = 1 :=
        smoothStep_of_ge hδ2 (by rw [le_div_iff₀ hb]; linarith)
      have hσt' : smoothStep δ (2 * δ) ((J.hi - v) / J.topLen) = 1 :=
        smoothStep_of_ge hδ2 (by rw [le_div_iff₀ ht]; linarith)
      rw [blend, hσb', hσt', hσb, hσt]
      module

/-- The last path is the standard path run at the height `H`. -/
theorem path_smoothStep_one (v : ℝ) :
    J.path (smoothStep (1 / 2) 1 1) v = (chordCol J.x₀ J.x₁ (J.H v), J.H v) := by
  rw [smoothStep_of_ge (by norm_num) le_rfl, path, sub_self, zero_smul, zero_add, one_smul]

/-- **The last curve of the junction is the bridge**, run at the height `H`. -/
theorem curve_one_eq_bridge {δ : ℝ} (hδ : 0 < δ) (h₀ : 2 * δ * J.botLen ≤ J.room)
    (h₁ : 2 * δ * J.topLen ≤ J.room) (v : ℝ) :
    J.curve δ (1, v) = J.bridge δ (J.H v) := by
  rw [curve, J.path_smoothStep_one]
  exact J.add_blend_smul_eq J.γ J.K hδ h₀ h₁ v

/-- **The last framing of the junction is the framing of the bridge**, run at the height
`H`. -/
theorem frame_one_eq_bridgeFrame {δ : ℝ} (hδ : 0 < δ) (h₀ : 2 * δ * J.botLen ≤ J.room)
    (h₁ : 2 * δ * J.topLen ≤ J.room) (v : ℝ) :
    J.frame δ (1, v) = J.bridgeFrame δ (J.H v) := by
  rw [frame, J.path_smoothStep_one, smoothStep_of_ge (by norm_num) (by norm_num), one_mul]
  exact J.add_blend_smul_eq J.ν (chartNormal J.K) hδ h₀ h₁ v

end ArcJunction

end RibbonGraphB

end
