/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.TangencyIsolated
import Canon.Lemmas.Skein.Wall.TangencyWallPoints
import Canon.Lemmas.Skein.Wall.WallHeights

/-!
# The normal form of a tangency with the wall

At the time `u₀` the core of the component `k` of a family of germs of tangles has a
nondegenerate tangency with the wall at the parameter `s₀` (`Skein.KRel.IsWallTangency`).  Read
in the wall chart of the event, the coordinates `(X, Y, Z)` of the points of the core near the
point of tangency are smooth functions of the time and the parameter, with `X = ∂X/∂s = 0`,
`∂²X/∂s² ≠ 0`, `∂X/∂u ≠ 0`, `∂Y/∂s ≠ 0`, `∂Z/∂s ≠ 0` at `(u₀, s₀)`.  On a small strand
`|s - s₀| ≤ r` and for the times `|u - u₀| ≤ δ` the picture is the standard one: on one side of
the event the strand lies beside the wall, on the other side it crosses the wall at exactly two
simple zeros of `X (u, ·)`; `Y` and `Z` are monotone along the strand; a box of the chart around
the strand contains no other point of the cores, and no other wall point over the same component
of the wall has its height in the box.

## Main results

* `Skein.KRel.exists_two_zeros_of_deriv2_neg`: the two zeros of a function with negative second
  derivative.
* `Skein.KRel.exists_tangency_windows`: the normal form for smooth functions of the plane.
* `Skein.KRel.IsWallChart.exists_contDiff_fibreInv_core`: the coordinates of a strand in a wall
  chart are the restrictions of smooth functions of the plane.
* `Skein.KRel.IsTangleGermFamily.exists_nhds_forall_sameParam`: a neighbourhood of a point of a
  core which, at the nearby times, meets the cores only along a given strand through the point.
* `Skein.KRel.IsWallTangency.exists_pos_forall_wallHeight_notMem`: the gap of the heights of the
  wall points around the height of the tangency.
* `Skein.KRel.IsWallTangency.exists_normalForm`: the normal form of a tangency.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

/-! ### Smooth functions of two real variables -/

/-- The partial derivative in the second variable of a smooth function of two real variables is
a smooth function of both. -/
theorem contDiff_deriv_snd {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun t => G (p.1, t)) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (fun t => G (p.1, t)) p.2) = fun p => fderiv ℝ G p (0, 1) :=
    funext fun p => deriv_snd_eq_fderiv (hG.differentiable (by simp) p)
  rw [h]
  exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The partial derivative in the first variable of a smooth function of two real variables is
a smooth function of both. -/
theorem contDiff_deriv_fst {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun v => G (v, p.2)) p.1 := by
  have h : (fun p : ℝ × ℝ => deriv (fun v => G (v, p.2)) p.1) = fun p => fderiv ℝ G p (1, 0) :=
    funext fun p => deriv_fst_eq_fderiv (hG.differentiable (by simp) p)
  rw [h]
  exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A smooth function of two real variables is differentiable in the second variable. -/
theorem hasDerivAt_snd_of_contDiff {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (u s : ℝ) :
    HasDerivAt (fun t => G (u, t)) (deriv (fun t => G (u, t)) s) s :=
  ((hG.differentiable (by simp)).comp
    (differentiable_const u |>.prodMk differentiable_id)).differentiableAt.hasDerivAt

/-- A smooth function of two real variables is differentiable in the first variable. -/
theorem hasDerivAt_fst_of_contDiff {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (u s : ℝ) :
    HasDerivAt (fun v => G (v, s)) (deriv (fun v => G (v, s)) u) u :=
  ((hG.differentiable (by simp)).comp
    (differentiable_id.prodMk (differentiable_const s))).differentiableAt.hasDerivAt

/-- A property which holds near a point of the plane holds on a closed square about it. -/
theorem exists_pos_forall_abs_le_of_eventually {P : ℝ × ℝ → Prop} {u₀ s₀ : ℝ}
    (h : ∀ᶠ p in 𝓝 (u₀, s₀), P p) :
    ∃ η > 0, ∀ u s : ℝ, |u - u₀| ≤ η → |s - s₀| ≤ η → P (u, s) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, by positivity, fun u s hu hs => hball ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (by linarith) (by linarith)

/-- A nonzero real number has a sign. -/
theorem exists_sign_mul_pos {x : ℝ} (hx : x ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

/-! ### Functions of one variable with negative second derivative -/

/-- The mean value theorem for a function with a derivative everywhere. -/
theorem exists_sub_eq_mul_sub {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) {x y : ℝ}
    (hxy : x < y) : ∃ ξ ∈ Ioo x y, g y - g x = g' ξ * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope g g' hxy
    (fun s _ => (hg s).continuousAt.continuousWithinAt) fun s _ => hg s
  refine ⟨ξ, hξ, ?_⟩
  rw [h, div_mul_cancel₀ _ (sub_pos.2 hxy).ne']

/-- The derivative of a function whose second derivative is negative on an interval is strictly
decreasing on the interval. -/
theorem strictAntiOn_of_hasDerivAt_neg {g' g'' : ℝ → ℝ} (hg' : ∀ s, HasDerivAt g' (g'' s) s)
    {a b : ℝ} (hneg : ∀ s ∈ Icc a b, g'' s < 0) : StrictAntiOn g' (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun s _ => (hg' s).continuousAt.continuousWithinAt) fun s hs => by
      rw [(hg' s).deriv]
      exact hneg s (interior_subset hs)

/-- A function whose second derivative is negative on an interval and whose derivative vanishes
at a point of the interval has a strict maximum there. -/
theorem lt_of_deriv_eq_zero_of_deriv2_neg {g g' g'' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : ∀ s, HasDerivAt g' (g'' s) s) {a b c : ℝ} (hneg : ∀ s ∈ Icc a b, g'' s < 0)
    (hc : c ∈ Icc a b) (h0 : g' c = 0) {s : ℝ} (hs : s ∈ Icc a b) (hne : s ≠ c) :
    g s < g c := by
  have anti := strictAntiOn_of_hasDerivAt_neg hg' hneg
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ξ, hξ, hξe⟩ := exists_sub_eq_mul_sub hg h
    have h1 : 0 < g' ξ := by
      have := anti ⟨hs.1.trans hξ.1.le, hξ.2.le.trans hc.2⟩ hc hξ.2
      rwa [h0] at this
    nlinarith [mul_pos h1 (sub_pos.2 h)]
  · obtain ⟨ξ, hξ, hξe⟩ := exists_sub_eq_mul_sub hg h
    have h1 : g' ξ < 0 := by
      have := anti hc ⟨hc.1.trans hξ.1.le, hξ.2.le.trans hs.2⟩ hξ.1
      rwa [h0] at this
    nlinarith [mul_pos (neg_pos.2 h1) (sub_pos.2 h)]

/-- **The two zeros of a concave function.**  A function whose second derivative is negative on
the interval `[a, b]`, positive at a point `c` and negative at two points `a' < c < b'` of the
interval, has exactly two zeros in `[a, b]`; they are simple, lie between `a'` and `b'`, and the
function is positive exactly between them. -/
theorem exists_two_zeros_of_deriv2_neg {g g' g'' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : ∀ s, HasDerivAt g' (g'' s) s) {a b a' b' c : ℝ} (hneg : ∀ s ∈ Icc a b, g'' s < 0)
    (haa' : a ≤ a') (ha'c : a' < c) (hcb' : c < b') (hb'b : b' ≤ b)
    (hga : g a' < 0) (hgc : 0 < g c) (hgb : g b' < 0) :
    ∃ sm sp, a' < sm ∧ sm < sp ∧ sp < b' ∧ g sm = 0 ∧ g sp = 0 ∧ 0 < g' sm ∧ g' sp < 0 ∧
      ∀ s ∈ Icc a b, (0 < g s ↔ s ∈ Ioo sm sp) ∧ (g s = 0 → s = sm ∨ s = sp) := by
  have cont : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have anti := strictAntiOn_of_hasDerivAt_neg hg' hneg
  obtain ⟨sm, hsm, hsm0⟩ : ∃ sm ∈ Ioo a' c, g sm = 0 :=
    intermediate_value_Ioo ha'c.le cont.continuousOn ⟨hga, hgc⟩
  obtain ⟨sp, hsp, hsp0⟩ : ∃ sp ∈ Ioo c b', g sp = 0 :=
    intermediate_value_Ioo' hcb'.le cont.continuousOn ⟨hgb, hgc⟩
  have hsmI : sm ∈ Icc a b := ⟨haa'.trans hsm.1.le, (hsm.2.trans (hcb'.trans_le hb'b)).le⟩
  have hspI : sp ∈ Icc a b := ⟨(haa'.trans_lt (ha'c.trans hsp.1)).le, hsp.2.le.trans hb'b⟩
  have hm : 0 < g' sm := by
    obtain ⟨ξ, hξ, hξe⟩ := exists_sub_eq_mul_sub hg hsm.2
    have h1 : g' ξ < g' sm :=
      anti hsmI ⟨hsmI.1.trans hξ.1.le, (hξ.2.trans (hcb'.trans_le hb'b)).le⟩ hξ.1
    have h2 : 0 < g' ξ * (c - sm) := by rw [← hξe, hsm0]; linarith
    have h3 : 0 < g' ξ := (pos_iff_pos_of_mul_pos h2).2 (sub_pos.2 hsm.2)
    linarith
  have hp : g' sp < 0 := by
    obtain ⟨ξ, hξ, hξe⟩ := exists_sub_eq_mul_sub hg hsp.1
    have h1 : g' sp < g' ξ :=
      anti ⟨(haa'.trans_lt (ha'c.trans hξ.1)).le, hξ.2.le.trans hspI.2⟩ hspI hξ.2
    have h2 : g' ξ * (sp - c) < 0 := by rw [← hξe, hsp0]; linarith
    have h3 : g' ξ < 0 := by
      by_contra hcon
      exact absurd h2 (not_lt.2 (mul_nonneg (not_lt.1 hcon) (sub_pos.2 hsp.1).le))
    linarith
  have hleft : ∀ s ∈ Icc a b, s < sm → g s < 0 := by
    intro s hs hlt
    obtain ⟨ξ, hξ, hξe⟩ := exists_sub_eq_mul_sub hg hlt
    have h1 : g' sm < g' ξ := anti ⟨hs.1.trans hξ.1.le, hξ.2.le.trans hsmI.2⟩ hsmI hξ.2
    have h2 : 0 < g' ξ * (sm - s) := mul_pos (hm.trans h1) (sub_pos.2 hlt)
    rw [← hξe, hsm0] at h2
    linarith
  have hright : ∀ s ∈ Icc a b, sp < s → g s < 0 := by
    intro s hs hlt
    obtain ⟨ξ, hξ, hξe⟩ := exists_sub_eq_mul_sub hg hlt
    have h1 : g' ξ < g' sp := anti hspI ⟨hspI.1.trans hξ.1.le, hξ.2.le.trans hs.2⟩ hξ.1
    have h2 : g' ξ * (s - sp) < 0 := mul_neg_of_neg_of_pos (h1.trans hp) (sub_pos.2 hlt)
    rw [← hξe, hsp0] at h2
    linarith
  have hmid : ∀ s, sm < s → s < sp → 0 < g s := by
    intro s h1 h2
    by_contra hcon
    obtain ⟨ξ₁, hξ₁, he₁⟩ := exists_sub_eq_mul_sub hg h1
    obtain ⟨ξ₂, hξ₂, he₂⟩ := exists_sub_eq_mul_sub hg h2
    have hlt : g' ξ₂ < g' ξ₁ :=
      anti ⟨hsmI.1.trans hξ₁.1.le, (hξ₁.2.trans h2).le.trans hspI.2⟩
        ⟨hsmI.1.trans (h1.trans hξ₂.1).le, hξ₂.2.le.trans hspI.2⟩ (hξ₁.2.trans hξ₂.1)
    have h3 : g' ξ₁ ≤ 0 := by
      by_contra hc'
      have := mul_pos (not_le.1 hc') (sub_pos.2 h1)
      rw [← he₁, hsm0] at this
      exact hcon (by linarith)
    have h4 : 0 ≤ g' ξ₂ := by
      by_contra hc'
      have := mul_neg_of_neg_of_pos (not_le.1 hc') (sub_pos.2 h2)
      rw [← he₂, hsp0] at this
      exact hcon (by linarith)
    linarith
  refine ⟨sm, sp, hsm.1, hsm.2.trans hsp.1, hsp.2, hsm0, hsp0, hm, hp, fun s hs => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro hpos
    refine ⟨?_, ?_⟩
    · by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h | h
      · exact absurd hpos (not_lt.2 (hleft s hs h).le)
      · rw [h, hsm0] at hpos
        exact lt_irrefl _ hpos
    · by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h | h
      · exact absurd hpos (not_lt.2 (hright s hs h).le)
      · rw [← h, hsp0] at hpos
        exact lt_irrefl _ hpos
  · exact fun h => hmid s h.1 h.2
  · intro h0
    by_contra hcon
    rw [not_or] at hcon
    rcases lt_or_gt_of_ne hcon.1 with h | h
    · exact absurd h0 (hleft s hs h).ne
    · rcases lt_or_gt_of_ne hcon.2 with h' | h'
      · exact absurd h0 (hmid s h h').ne'
      · exact absurd h0 (hright s hs h').ne


/-! ### Windows for a coordinate which is monotone along the strand -/

/-- **Windows of a monotone coordinate.**  Let `Y` be a continuous function of the time `u` and
the parameter `s` which, for the times `|u - u₀| ≤ δ₀`, increases strictly in `s` on the window
`|s - s₀| ≤ r₀`.  For every `r < r₀` there are values `Y₁ < Y₁' < Y₂' < Y₂` and a window of times
such that, at these times, `Y` maps the middle half of the strand `|s - s₀| ≤ r` into
`(Y₁', Y₂')`, takes every value of `[Y₁, Y₂]` on the strand, and takes no value of `[Y₁, Y₂]` on
the rest of the window `|s - s₀| ≤ r₀`. -/
theorem exists_windows_of_strictMonoOn {Y : ℝ × ℝ → ℝ} (hY : Continuous Y)
    {u₀ s₀ r₀ δ₀ r : ℝ} (hδ₀ : 0 < δ₀)
    (hmono : ∀ u ∈ Icc (u₀ - δ₀) (u₀ + δ₀),
      StrictMonoOn (fun s => Y (u, s)) (Icc (s₀ - r₀) (s₀ + r₀)))
    (hr : 0 < r) (hrr₀ : r < r₀) :
    ∃ Y₁ Y₁' Y₂' Y₂ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ Y₁ < Y₁' ∧ Y₁' < Y₂' ∧ Y₂' < Y₂ ∧
      ∀ u ∈ Icc (u₀ - δ) (u₀ + δ),
        (∀ s, |s - s₀| ≤ r / 2 → Y (u, s) ∈ Ioo Y₁' Y₂') ∧
        (∀ y ∈ Icc Y₁ Y₂, ∃ s ∈ Icc (s₀ - r) (s₀ + r), Y (u, s) = y) ∧
        ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀), Y (u, s) ∈ Icc Y₁ Y₂ → s ∈ Icc (s₀ - r) (s₀ + r) := by
  have hu₀ : u₀ ∈ Icc (u₀ - δ₀) (u₀ + δ₀) := ⟨by linarith, by linarith⟩
  have hm₀ := hmono u₀ hu₀
  have hmem : ∀ t : ℝ, |t| ≤ r → s₀ + t ∈ Icc (s₀ - r₀) (s₀ + r₀) := fun t ht =>
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  have habs : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |x| ≤ y := fun hx hxy => by rwa [abs_of_nonneg hx]
  have habs' : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |-x| ≤ y := fun hx hxy => by
    rwa [abs_neg, abs_of_nonneg hx]
  -- the values at the time of the event
  have h12 : Y (u₀, s₀ + -r) < Y (u₀, s₀ + -(r / 2)) :=
    hm₀ (hmem _ (habs' hr.le le_rfl)) (hmem _ (habs' (by linarith) (by linarith))) (by linarith)
  have h23 : Y (u₀, s₀ + -(r / 2)) < Y (u₀, s₀ + r / 2) :=
    hm₀ (hmem _ (habs' (by linarith) (by linarith))) (hmem _ (habs (by linarith) (by linarith)))
      (by linarith)
  have h34 : Y (u₀, s₀ + r / 2) < Y (u₀, s₀ + r) :=
    hm₀ (hmem _ (habs (by linarith) (by linarith))) (hmem _ (habs hr.le le_rfl)) (by linarith)
  set a₁ := Y (u₀, s₀ + -r) with ha₁
  set a₂ := Y (u₀, s₀ + -(r / 2)) with ha₂
  set a₃ := Y (u₀, s₀ + r / 2) with ha₃
  set a₄ := Y (u₀, s₀ + r) with ha₄
  -- the four inequalities persist in time
  have hcont : ∀ t : ℝ, ContinuousAt (fun u : ℝ => Y (u, s₀ + t)) u₀ := fun t =>
    (hY.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hev : ∀ᶠ u in 𝓝 u₀, Y (u, s₀ + -r) < (2 * a₁ + a₂) / 3 ∧
      (a₁ + 2 * a₂) / 3 < Y (u, s₀ + -(r / 2)) ∧ Y (u, s₀ + r / 2) < (2 * a₃ + a₄) / 3 ∧
      (a₃ + 2 * a₄) / 3 < Y (u, s₀ + r) := by
    have e1 := (hcont (-r)).eventually (gt_mem_nhds (show a₁ < (2 * a₁ + a₂) / 3 by linarith))
    have e2 := (hcont (-(r / 2))).eventually
      (lt_mem_nhds (show (a₁ + 2 * a₂) / 3 < a₂ by linarith))
    have e3 := (hcont (r / 2)).eventually
      (gt_mem_nhds (show a₃ < (2 * a₃ + a₄) / 3 by linarith))
    have e4 := (hcont r).eventually (lt_mem_nhds (show (a₃ + 2 * a₄) / 3 < a₄ by linarith))
    filter_upwards [e1, e2, e3, e4] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨(2 * a₁ + a₂) / 3, (a₁ + 2 * a₂) / 3, (2 * a₃ + a₄) / 3, (a₃ + 2 * a₄) / 3,
    min (ε / 2) δ₀, lt_min (by positivity) hδ₀, min_le_right _ _, by linarith, by linarith,
    by linarith, fun u hu => ?_⟩
  have hu1 : |u - u₀| ≤ min (ε / 2) δ₀ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huδ : u ∈ Icc (u₀ - δ₀) (u₀ + δ₀) := by
    have := hu1.trans (min_le_right _ _)
    exact ⟨by linarith [(abs_le.1 this).1], by linarith [(abs_le.1 this).2]⟩
  obtain ⟨k1, k2, k3, k4⟩ := hball (show dist u u₀ < ε by
    rw [Real.dist_eq]
    exact (hu1.trans (min_le_left _ _)).trans_lt (by linarith))
  have hm := hmono u huδ
  refine ⟨fun s hs => ?_, fun y hy => ?_, fun s hs hys => ?_⟩
  · have hs' := abs_le.1 hs
    have hsI : s ∈ Icc (s₀ - r₀) (s₀ + r₀) := ⟨by linarith, by linarith⟩
    have hlo : Y (u, s₀ + -(r / 2)) ≤ Y (u, s) :=
      hm.monotoneOn (hmem _ (habs' (by linarith) (by linarith))) hsI (by linarith)
    have hhi : Y (u, s) ≤ Y (u, s₀ + r / 2) :=
      hm.monotoneOn hsI (hmem _ (habs (by linarith) (by linarith))) (by linarith)
    exact ⟨lt_of_lt_of_le k2 hlo, lt_of_le_of_lt hhi k3⟩
  · have hcs : ContinuousOn (fun s => Y (u, s)) (Icc (s₀ + -r) (s₀ + r)) :=
      (hY.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc (by linarith) hcs
      (show y ∈ Icc (Y (u, s₀ + -r)) (Y (u, s₀ + r)) from
        ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, hsy⟩
  · refine ⟨?_, ?_⟩
    · by_contra hcon
      have hlt : Y (u, s) < Y (u, s₀ + -r) :=
        hm hs (hmem _ (habs' hr.le le_rfl)) (by linarith [not_le.1 hcon])
      linarith [hys.1]
    · by_contra hcon
      have hlt : Y (u, s₀ + r) < Y (u, s) :=
        hm (hmem _ (habs hr.le le_rfl)) hs (by linarith [not_le.1 hcon])
      linarith [hys.2]

/-- **Windows of a coordinate with nonvanishing derivative along the strand**: the statement of
`Skein.KRel.exists_windows_of_strictMonoOn` for a coordinate which is strictly monotone, in
either direction, along the strand. -/
theorem exists_windows_of_strictMonoOn_or_strictAntiOn {Y : ℝ × ℝ → ℝ} (hY : Continuous Y)
    {u₀ s₀ r₀ δ₀ r : ℝ} (hδ₀ : 0 < δ₀)
    (hmono : (∀ u ∈ Icc (u₀ - δ₀) (u₀ + δ₀),
        StrictMonoOn (fun s => Y (u, s)) (Icc (s₀ - r₀) (s₀ + r₀))) ∨
      ∀ u ∈ Icc (u₀ - δ₀) (u₀ + δ₀),
        StrictAntiOn (fun s => Y (u, s)) (Icc (s₀ - r₀) (s₀ + r₀)))
    (hr : 0 < r) (hrr₀ : r < r₀) :
    ∃ Y₁ Y₁' Y₂' Y₂ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ Y₁ < Y₁' ∧ Y₁' < Y₂' ∧ Y₂' < Y₂ ∧
      ∀ u ∈ Icc (u₀ - δ) (u₀ + δ),
        (∀ s, |s - s₀| ≤ r / 2 → Y (u, s) ∈ Ioo Y₁' Y₂') ∧
        (∀ y ∈ Icc Y₁ Y₂, ∃ s ∈ Icc (s₀ - r) (s₀ + r), Y (u, s) = y) ∧
        ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀), Y (u, s) ∈ Icc Y₁ Y₂ → s ∈ Icc (s₀ - r) (s₀ + r) := by
  rcases hmono with hmono | hanti
  · exact exists_windows_of_strictMonoOn hY hδ₀ hmono hr hrr₀
  · obtain ⟨W₁, W₁', W₂', W₂, δ, hδ, hδle, h1, h2, h3, hw⟩ :=
      exists_windows_of_strictMonoOn (Y := fun p => -Y p) hY.neg hδ₀
        (fun u hu => (hanti u hu).neg) hr hrr₀
    refine ⟨-W₂, -W₂', -W₁', -W₁, δ, hδ, hδle, by linarith, by linarith, by linarith,
      fun u hu => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hw u hu
    refine ⟨fun s hs => ?_, fun y hy => ?_, fun s hs hys => ?_⟩
    · have := k1 s hs
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · obtain ⟨s, hs, hsy⟩ := k2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact ⟨s, hs, neg_injective hsy⟩
    · exact k3 s hs ⟨by linarith [hys.2], by linarith [hys.1]⟩


/-! ### The normal form of a nondegenerate tangency, for functions of the plane -/

/-- A smooth function of two real variables has a smooth partial derivative in the second
variable. -/
theorem exists_contDiff_hasDerivAt_snd {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∃ Gs : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Gs ∧ ∀ u s, HasDerivAt (fun t => G (u, t)) (Gs (u, s)) s :=
  ⟨_, contDiff_deriv_snd hG, hasDerivAt_snd_of_contDiff hG⟩

/-- A smooth function of two real variables has a smooth partial derivative in the first
variable. -/
theorem exists_contDiff_hasDerivAt_fst {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∃ Gu : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Gu ∧ ∀ u s, HasDerivAt (fun v => G (v, s)) (Gu (u, s)) u :=
  ⟨_, contDiff_deriv_fst hG, hasDerivAt_fst_of_contDiff hG⟩

/-- **The normal form of a nondegenerate tangency, for functions of the plane.**  Let `X`, `Y`,
`Z` be smooth functions of the time `u` and the parameter `s` such that, at `(u₀, s₀)`, `X` and
its derivative in `s` vanish, its second derivative in `s` and its derivative in `u` do not,
and the derivatives in `s` of `Y` and `Z` do not vanish.  Then there are signs `ς`, `τ` and a
window `|s - s₀| ≤ r₀`, as small as we please, such that for every `ρ > 0` there are a strand
`|s - s₀| ≤ r`, a window of times `|u - u₀| ≤ δ` and values `Y₁ < Y₁' < Y₂' < Y₂` within `ρ` of
`Y (u₀, s₀)` for which: on the strand, at these times, `|X| < ρ / 8`, `Y` and `Z` are strictly
monotone, `Z` is within `ρ / 2` of `Z (u₀, s₀)`, the middle half has `Y` in `(Y₁', Y₂')`, and
`ς X < 0` outside the middle half, and everywhere, except at `(u₀, s₀)`, when
`τ (u - u₀) ≤ 0`; every value of `[Y₁, Y₂]` is taken by `Y (u, ·)` on the strand, and by no
other parameter of the window `|s - s₀| ≤ r₀`; when `τ (u - u₀) > 0` the function `X (u, ·)` has
exactly two zeros on the strand, they are simple and lie in the middle half, and `ς X > 0`
exactly between them. -/
theorem exists_tangency_windows {Xf Yf Zf : ℝ × ℝ → ℝ} (hX : ContDiff ℝ ∞ Xf)
    (hY : ContDiff ℝ ∞ Yf) (hZ : ContDiff ℝ ∞ Zf) {u₀ s₀ : ℝ} (hX0 : Xf (u₀, s₀) = 0)
    (hXs : deriv (fun s => Xf (u₀, s)) s₀ = 0)
    (hXss : deriv (deriv fun s => Xf (u₀, s)) s₀ ≠ 0)
    (hXu : deriv (fun u => Xf (u, s₀)) u₀ ≠ 0)
    (hYs : deriv (fun s => Yf (u₀, s)) s₀ ≠ 0)
    (hZs : deriv (fun s => Zf (u₀, s)) s₀ ≠ 0) {b : ℝ} (hb : 0 < b) :
    ∃ ς τ r₀ : ℝ, (ς = 1 ∨ ς = -1) ∧ (τ = 1 ∨ τ = -1) ∧ 0 < r₀ ∧ r₀ < b ∧
      ∀ ρ > 0, ∃ r δ Y₁ Y₁' Y₂' Y₂ : ℝ, 0 < r ∧ r < r₀ ∧ 0 < δ ∧ δ < b ∧
        Y₁ < Y₁' ∧ Y₁' < Y₂' ∧ Y₂' < Y₂ ∧ Yf (u₀, s₀) - ρ ≤ Y₁ ∧ Y₂ ≤ Yf (u₀, s₀) + ρ ∧
        (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ s ∈ Icc (s₀ - r) (s₀ + r),
          |Xf (u, s)| < ρ / 8 ∧ deriv (fun t => Yf (u, t)) s ≠ 0 ∧
          deriv (fun t => Zf (u, t)) s ≠ 0 ∧
          Zf (u, s) ∈ Ioo (Zf (u₀, s₀) - ρ / 2) (Zf (u₀, s₀) + ρ / 2) ∧
          (|s - s₀| ≤ r / 2 → Yf (u, s) ∈ Ioo Y₁' Y₂') ∧
          (r / 2 ≤ |s - s₀| → ς * Xf (u, s) < 0) ∧
          (τ * (u - u₀) ≤ 0 → (u, s) ≠ (u₀, s₀) → ς * Xf (u, s) < 0)) ∧
        (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ y ∈ Icc Y₁ Y₂, ∃ s ∈ Icc (s₀ - r) (s₀ + r),
          Yf (u, s) = y) ∧
        (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), 0 < τ * (u - u₀) → ∃ sm sp : ℝ,
          s₀ - r / 2 < sm ∧ sm < sp ∧ sp < s₀ + r / 2 ∧ Xf (u, sm) = 0 ∧ Xf (u, sp) = 0 ∧
          0 < ς * deriv (fun t => Xf (u, t)) sm ∧ ς * deriv (fun t => Xf (u, t)) sp < 0 ∧
          ∀ s ∈ Icc (s₀ - r) (s₀ + r), (0 < ς * Xf (u, s) ↔ s ∈ Ioo sm sp) ∧
            (Xf (u, s) = 0 → s = sm ∨ s = sp)) ∧
        ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀),
          Yf (u, s) ∈ Icc Y₁ Y₂ → s ∈ Icc (s₀ - r) (s₀ + r) := by
  obtain ⟨Xs, hXsc, hXsd⟩ := exists_contDiff_hasDerivAt_snd hX
  obtain ⟨Xss, hXssc, hXssd⟩ := exists_contDiff_hasDerivAt_snd hXsc
  obtain ⟨Xu, hXuc, hXud⟩ := exists_contDiff_hasDerivAt_fst hX
  obtain ⟨Ys, hYsc, hYsd⟩ := exists_contDiff_hasDerivAt_snd hY
  obtain ⟨Zs, hZsc, hZsd⟩ := exists_contDiff_hasDerivAt_snd hZ
  -- the hypotheses, in terms of the partial derivatives
  have e1 : Xs (u₀, s₀) = 0 := by rw [← (hXsd u₀ s₀).deriv]; exact hXs
  have e2 : Xss (u₀, s₀) ≠ 0 := by
    have h : (deriv fun s => Xf (u₀, s)) = fun s => Xs (u₀, s) :=
      funext fun s => (hXsd u₀ s).deriv
    rwa [h, (hXssd u₀ s₀).deriv] at hXss
  have e3 : Xu (u₀, s₀) ≠ 0 := by rwa [(hXud u₀ s₀).deriv] at hXu
  have e4 : Ys (u₀, s₀) ≠ 0 := by rwa [(hYsd u₀ s₀).deriv] at hYs
  have e5 : Zs (u₀, s₀) ≠ 0 := by rwa [(hZsd u₀ s₀).deriv] at hZs
  -- the signs
  obtain ⟨ς, hς, hςneg⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ς * Xss (u₀, s₀) < 0 := by
    obtain ⟨ς, hς, h⟩ := exists_sign_mul_pos (neg_ne_zero.2 e2)
    exact ⟨ς, hς, by rw [mul_neg] at h; linarith⟩
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨τ, hτ, hτpos⟩ := exists_sign_mul_pos (mul_ne_zero hς0 e3)
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  obtain ⟨σ, hσ, hσpos⟩ := exists_sign_mul_pos e4
  -- the rectangle on which the signs persist
  have hev : ∀ᶠ p in 𝓝 (u₀, s₀),
      ς * Xss p < 0 ∧ 0 < τ * (ς * Xu p) ∧ 0 < σ * Ys p ∧ Zs p ≠ 0 := by
    have c1 : ContinuousAt (fun p => ς * Xss p) (u₀, s₀) :=
      (continuous_const.mul hXssc.continuous).continuousAt
    have c2 : ContinuousAt (fun p => τ * (ς * Xu p)) (u₀, s₀) :=
      (continuous_const.mul (continuous_const.mul hXuc.continuous)).continuousAt
    have c3 : ContinuousAt (fun p => σ * Ys p) (u₀, s₀) :=
      (continuous_const.mul hYsc.continuous).continuousAt
    filter_upwards [c1.eventually (gt_mem_nhds hςneg), c2.eventually (lt_mem_nhds hτpos),
      c3.eventually (lt_mem_nhds hσpos), hZsc.continuous.continuousAt.eventually_ne e5]
      with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨η, hη, hrect⟩ := exists_pos_forall_abs_le_of_eventually hev
  have hr₀ : 0 < min η (b / 2) := lt_min hη (by positivity)
  refine ⟨ς, τ, min η (b / 2), hς, hτ, hr₀, (min_le_right _ _).trans_lt (by linarith),
    fun ρ hρ => ?_⟩
  set r₀ := min η (b / 2) with hr₀_def
  have hr₀η : r₀ ≤ η := min_le_left _ _
  have habs : ∀ {x c w : ℝ}, x ∈ Icc (c - w) (c + w) → |x - c| ≤ w := fun hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hR : ∀ u ∈ Icc (u₀ - r₀) (u₀ + r₀), ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀),
      ς * Xss (u, s) < 0 ∧ 0 < τ * (ς * Xu (u, s)) ∧ 0 < σ * Ys (u, s) ∧ Zs (u, s) ≠ 0 :=
    fun u hu s hs => hrect u s ((habs hu).trans hr₀η) ((habs hs).trans hr₀η)
  have hu₀R : u₀ ∈ Icc (u₀ - r₀) (u₀ + r₀) := ⟨by linarith, by linarith⟩
  have hs₀R : s₀ ∈ Icc (s₀ - r₀) (s₀ + r₀) := ⟨by linarith, by linarith⟩
  -- the functions `ς X (u, ·)` have negative second derivative on the window
  have hg : ∀ u s, HasDerivAt (fun t => ς * Xf (u, t)) (ς * Xs (u, s)) s := fun u s =>
    (hXsd u s).const_mul ς
  have hg' : ∀ u s, HasDerivAt (fun t => ς * Xs (u, t)) (ς * Xss (u, s)) s := fun u s =>
    (hXssd u s).const_mul ς
  -- at the time of the event the strand is on the negative side, except at `s₀`
  have hF3 : ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀), s ≠ s₀ → ς * Xf (u₀, s) < 0 := by
    intro s hs hne
    have h := lt_of_deriv_eq_zero_of_deriv2_neg (g := fun t => ς * Xf (u₀, t))
      (g' := fun t => ς * Xs (u₀, t)) (g'' := fun t => ς * Xss (u₀, t)) (hg u₀) (hg' u₀)
      (fun t ht => (hR u₀ hu₀R t ht).1) hs₀R (by simp [e1]) hs hne
    simpa [hX0] using h
  -- `ς X` is monotone in the time, in the direction `τ`
  have hF2 : ∀ u ∈ Icc (u₀ - r₀) (u₀ + r₀), ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀), u ≠ u₀ →
      ∃ κ > 0, ς * Xf (u, s) - ς * Xf (u₀, s) = κ * (τ * (u - u₀)) := by
    intro u hu s hs hne
    have hd : ∀ v, HasDerivAt (fun v => ς * Xf (v, s)) (ς * Xu (v, s)) v := fun v =>
      (hXud v s).const_mul ς
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨ξ, hξ, he⟩ := exists_sub_eq_mul_sub hd h
      refine ⟨τ * (ς * Xu (ξ, s)),
        (hR ξ ⟨by linarith [hu.1, hξ.1], by linarith [hξ.2]⟩ s hs).2.1, ?_⟩
      linear_combination -he - (ς * Xu (ξ, s) * (u - u₀)) * hττ
    · obtain ⟨ξ, hξ, he⟩ := exists_sub_eq_mul_sub hd h
      refine ⟨τ * (ς * Xu (ξ, s)),
        (hR ξ ⟨by linarith [hξ.1], by linarith [hu.2, hξ.2]⟩ s hs).2.1, ?_⟩
      linear_combination he - (ς * Xu (ξ, s) * (u - u₀)) * hττ
  have hbefore : ∀ u ∈ Icc (u₀ - r₀) (u₀ + r₀), ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀),
      τ * (u - u₀) ≤ 0 → (u, s) ≠ (u₀, s₀) → ς * Xf (u, s) < 0 := by
    intro u hu s hs hle hne
    by_cases huu : u = u₀
    · subst huu
      exact hF3 s hs fun h => hne (by rw [h])
    · obtain ⟨κ, hκ, he⟩ := hF2 u hu s hs huu
      have hlt : τ * (u - u₀) < 0 := lt_of_le_of_ne hle fun h0 => huu (by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h hτ0
        · linarith)
      have h1 : ς * Xf (u₀, s) ≤ 0 := by
        by_cases hs0 : s = s₀
        · rw [hs0, hX0, mul_zero]
        · exact (hF3 s hs hs0).le
      have := mul_neg_of_pos_of_neg hκ hlt
      linarith
  -- smallness near the point
  have hev2 : ∀ᶠ p in 𝓝 (u₀, s₀),
      |Xf p| < ρ / 8 ∧ |Zf p - Zf (u₀, s₀)| < ρ / 2 ∧ |Yf p - Yf (u₀, s₀)| < ρ := by
    have c1 : ContinuousAt (fun p => |Xf p|) (u₀, s₀) := hX.continuous.abs.continuousAt
    have c2 : ContinuousAt (fun p => |Zf p - Zf (u₀, s₀)|) (u₀, s₀) :=
      (hZ.continuous.sub continuous_const).abs.continuousAt
    have c3 : ContinuousAt (fun p => |Yf p - Yf (u₀, s₀)|) (u₀, s₀) :=
      (hY.continuous.sub continuous_const).abs.continuousAt
    have k1 : |Xf (u₀, s₀)| < ρ / 8 := by rw [hX0, abs_zero]; positivity
    have k2 : |Zf (u₀, s₀) - Zf (u₀, s₀)| < ρ / 2 := by rw [sub_self, abs_zero]; positivity
    have k3 : |Yf (u₀, s₀) - Yf (u₀, s₀)| < ρ := by rw [sub_self, abs_zero]; exact hρ
    filter_upwards [c1.eventually (gt_mem_nhds k1), c2.eventually (gt_mem_nhds k2),
      c3.eventually (gt_mem_nhds k3)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨η₁, hη₁, hsmall⟩ := exists_pos_forall_abs_le_of_eventually hev2
  have hmin : 0 < min r₀ η₁ := lt_min hr₀ hη₁
  set r := min r₀ η₁ / 2 with hr_def
  have hr : 0 < r := half_pos hmin
  have hrr₀ : r < r₀ := by have := min_le_left r₀ η₁; linarith
  have hrη₁ : r ≤ η₁ := by have := min_le_right r₀ η₁; linarith
  -- `Y` is strictly monotone along the window
  have hYmono : (∀ u ∈ Icc (u₀ - r₀) (u₀ + r₀),
        StrictMonoOn (fun s => Yf (u, s)) (Icc (s₀ - r₀) (s₀ + r₀))) ∨
      ∀ u ∈ Icc (u₀ - r₀) (u₀ + r₀),
        StrictAntiOn (fun s => Yf (u, s)) (Icc (s₀ - r₀) (s₀ + r₀)) := by
    rcases hσ with rfl | rfl
    · refine Or.inl fun u hu => strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s _ => (hYsd u s).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [(hYsd u s).deriv]
      have := (hR u hu s (interior_subset hs)).2.2.1
      linarith
    · refine Or.inr fun u hu => strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun s _ => (hYsd u s).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [(hYsd u s).deriv]
      have := (hR u hu s (interior_subset hs)).2.2.1
      linarith
  obtain ⟨Y₁, Y₁', Y₂', Y₂, δY, hδY, hδYle, hY1, hY2, hY3, hYw⟩ :=
    exists_windows_of_strictMonoOn_or_strictAntiOn hY.continuous hr₀ hYmono hr hrr₀
  -- the quarter points of the strand stay on the negative side near the time of the event
  have hq1 : ς * Xf (u₀, s₀ - r / 2) < 0 :=
    hF3 _ ⟨by linarith, by linarith⟩ (by linarith)
  have hq2 : ς * Xf (u₀, s₀ + r / 2) < 0 :=
    hF3 _ ⟨by linarith, by linarith⟩ (by linarith)
  have hev3 : ∀ᶠ u in 𝓝 u₀, ς * Xf (u, s₀ - r / 2) < 0 ∧ ς * Xf (u, s₀ + r / 2) < 0 := by
    have c : ∀ t : ℝ, ContinuousAt (fun u : ℝ => ς * Xf (u, t)) u₀ := fun t =>
      (continuous_const.mul
        (hX.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt
    filter_upwards [(c _).eventually (gt_mem_nhds hq1), (c _).eventually (gt_mem_nhds hq2)]
      with u h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨εX, hεX, hballX⟩ := Metric.eventually_nhds_iff.1 hev3
  set δ := min (min δY (εX / 2)) (min η₁ (b / 2)) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min hδY (by positivity)) (lt_min hη₁ (by positivity))
  have hδ1 : δ ≤ δY := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ < εX := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hδ3 : δ ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ < b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hδr₀ : δ ≤ r₀ := hδ1.trans hδYle
  have huR : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ∈ Icc (u₀ - r₀) (u₀ + r₀) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huY : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ∈ Icc (u₀ - δY) (u₀ + δY) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsR : ∀ s ∈ Icc (s₀ - r) (s₀ + r), s ∈ Icc (s₀ - r₀) (s₀ + r₀) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the two zeros after the event
  have key : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), 0 < τ * (u - u₀) → ∃ sm sp : ℝ,
      s₀ - r / 2 < sm ∧ sm < sp ∧ sp < s₀ + r / 2 ∧ ς * Xf (u, sm) = 0 ∧
      ς * Xf (u, sp) = 0 ∧ 0 < ς * Xs (u, sm) ∧ ς * Xs (u, sp) < 0 ∧
      ∀ s ∈ Icc (s₀ - r₀) (s₀ + r₀), (0 < ς * Xf (u, s) ↔ s ∈ Ioo sm sp) ∧
        (ς * Xf (u, s) = 0 → s = sm ∨ s = sp) := by
    intro u hu hpos
    have hne : u ≠ u₀ := by
      rintro rfl
      simp at hpos
    obtain ⟨h1, h2⟩ := hballX (show dist u u₀ < εX by
      rw [Real.dist_eq]
      exact (habs hu).trans_lt hδ2)
    have h3 : 0 < ς * Xf (u, s₀) := by
      obtain ⟨κ, hκ, he⟩ := hF2 u (huR u hu) s₀ hs₀R hne
      have := mul_pos hκ hpos
      rw [hX0, mul_zero, sub_zero] at he
      linarith
    exact exists_two_zeros_of_deriv2_neg (g := fun t => ς * Xf (u, t))
      (g' := fun t => ς * Xs (u, t)) (g'' := fun t => ς * Xss (u, t)) (hg u) (hg' u)
      (fun t ht => (hR u (huR u hu) t ht).1) (by linarith) (by linarith) (by linarith)
      (by linarith) h1 h3 h2
  refine ⟨r, δ, Y₁, Y₁', Y₂', Y₂, hr, hrr₀, hδ, hδ4, hY1, hY2, hY3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, hsy⟩ := (hYw u₀ ⟨by linarith, by linarith⟩).2.1 Y₁ ⟨le_rfl, by linarith⟩
    have h := (hsmall u₀ s (by rw [sub_self, abs_zero]; exact hη₁.le)
      ((habs hs).trans hrη₁)).2.2
    rw [hsy] at h
    linarith [(abs_lt.1 h).1]
  · obtain ⟨s, hs, hsy⟩ := (hYw u₀ ⟨by linarith, by linarith⟩).2.1 Y₂ ⟨by linarith, le_rfl⟩
    have h := (hsmall u₀ s (by rw [sub_self, abs_zero]; exact hη₁.le)
      ((habs hs).trans hrη₁)).2.2
    rw [hsy] at h
    linarith [(abs_lt.1 h).2]
  · intro u hu s hs
    obtain ⟨hx, hz, -⟩ := hsmall u s ((habs hu).trans hδ3) ((habs hs).trans hrη₁)
    obtain ⟨-, -, hys, hzs⟩ := hR u (huR u hu) s (hsR s hs)
    refine ⟨hx, ?_, ?_, ⟨by linarith [(abs_lt.1 hz).1], by linarith [(abs_lt.1 hz).2]⟩,
      fun hmid => (hYw u (huY u hu)).1 s hmid, fun hfar => ?_,
      hbefore u (huR u hu) s (hsR s hs)⟩
    · rw [(hYsd u s).deriv]
      intro h0
      rw [h0, mul_zero] at hys
      exact lt_irrefl _ hys
    · rw [(hZsd u s).deriv]
      exact hzs
    · rcases le_or_gt (τ * (u - u₀)) 0 with hle | hgt
      · refine hbefore u (huR u hu) s (hsR s hs) hle fun h => ?_
        rw [(Prod.mk.inj h).2, sub_self, abs_zero] at hfar
        linarith
      · obtain ⟨sm, sp, h1, h2, h3, -, -, -, -, hall⟩ := key u hu hgt
        obtain ⟨hiff, hzero⟩ := hall s (hsR s hs)
        have hout : ¬(sm ≤ s ∧ s ≤ sp) := by
          rintro ⟨k1, k2⟩
          rcases le_abs.1 hfar with h | h <;> linarith
        by_contra hcon
        rcases (not_lt.1 hcon).eq_or_lt with h0 | hpos
        · rcases hzero h0.symm with rfl | rfl
          · exact hout ⟨le_rfl, h2.le⟩
          · exact hout ⟨h2.le, le_rfl⟩
        · exact hout ⟨(hiff.1 hpos).1.le, (hiff.1 hpos).2.le⟩
  · exact fun u hu => (hYw u (huY u hu)).2.1
  · intro u hu hpos
    obtain ⟨sm, sp, h1, h2, h3, h4, h5, h6, h7, hall⟩ := key u hu hpos
    refine ⟨sm, sp, h1, h2, h3, (mul_eq_zero.1 h4).resolve_left hς0,
      (mul_eq_zero.1 h5).resolve_left hς0, ?_, ?_, fun s hs => ?_⟩
    · rwa [(hXsd u sm).deriv]
    · rwa [(hXsd u sp).deriv]
    · obtain ⟨hiff, hzero⟩ := hall s (hsR s hs)
      exact ⟨hiff, fun h0 => hzero (by rw [h0, mul_zero])⟩
  · exact fun u hu => (hYw u (huY u hu)).2.2

/-! ### Smooth extension from a square -/

/-- A map into a normed space which is smooth on an open square of the plane coincides, on the
square of half the size, with a map which is smooth on the whole plane. -/
theorem exists_contDiff_eq_of_abs_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ × ℝ → V} {u₀ s₀ η : ℝ} (hη : 0 < η)
    (hF : ∀ u s : ℝ, |u - u₀| < η → |s - s₀| < η → ContDiffAt ℝ ∞ F (u, s)) :
    ∃ G : ℝ × ℝ → V, ContDiff ℝ ∞ G ∧
      ∀ u s : ℝ, |u - u₀| < η / 2 → |s - s₀| < η / 2 → G (u, s) = F (u, s) := by
  let f : ContDiffBump ((u₀, s₀) : ℝ × ℝ) := ⟨η / 2, 3 * η / 4, by positivity, by linarith⟩
  refine ⟨fun p => f p • F p, contDiff_iff_contDiffAt.2 fun p => ?_, fun u s hu hs => ?_⟩
  · by_cases hp : dist p (u₀, s₀) < η
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
      exact f.contDiff.contDiffAt.smul (hF p.1 p.2 hp.1 hp.2)
    · have hp' : p ∉ tsupport f := by
        rw [f.tsupport_eq, Metric.mem_closedBall]
        show ¬dist p (u₀, s₀) ≤ 3 * η / 4
        linarith [not_lt.1 hp]
      have h0 : (fun p => f p • F p) =ᶠ[𝓝 p] fun _ => (0 : V) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hp'] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · have h1 : f (u, s) = 1 := f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le hu.le hs.le)
    show f (u, s) • F (u, s) = F (u, s)
    rw [h1, one_smul]

/-- A neighbourhood of a point of `ℝ³` contains a cube about the point. -/
theorem exists_pos_forall_abs_le_mem_of_mem_nhds {N : Set (EuclideanSpace ℝ (Fin 3))}
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hN : N ∈ 𝓝 q₀) :
    ∃ ρ > 0, ∀ q : EuclideanSpace ℝ (Fin 3),
      |q 0 - q₀ 0| ≤ ρ → |q 1 - q₀ 1| ≤ ρ → |q 2 - q₀ 2| ≤ ρ → q ∈ N := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε / 2, by positivity, fun q h0 h1 h2 => hball ?_⟩
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_lt' hε]
  have k : ∀ i : Fin 3, |q i - q₀ i| ≤ ε / 2 → dist (q i) (q₀ i) ^ 2 ≤ (ε / 2) ^ 2 :=
    fun i hi => by
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  nlinarith [k 0 h0, k 1 h1, k 2 h2]

/-! ### Compactness along the cores -/

section Cores

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The parameters in `[0, 1]` of the component `k'` which are not the same point of the tangle
as a parameter of the open interval `(a, b)` of the component `k` form a compact set. -/
theorem isCompact_setOf_not_sameParam (k' k : Fin n ⊕ Fin m) (a b : ℝ) :
    IsCompact {s' : ℝ | s' ∈ Icc (0 : ℝ) 1 ∧ ¬∃ s ∈ Ioo a b, SameParam k' k s' s} := by
  have hopen : IsOpen {s' : ℝ | ∃ s ∈ Ioo a b, SameParam k' k s' s} := by
    refine isOpen_iff_mem_nhds.2 fun s' ⟨s, hs, hsame⟩ => ?_
    have hshift : ∀ s'' : ℝ, SameParam k' k s'' (s'' + (s - s')) := by
      intro s''
      obtain ⟨hk, h | ⟨hl, z, hz⟩⟩ := hsame
      · exact ⟨hk, Or.inl (by rw [h, sub_self, add_zero])⟩
      · exact ⟨hk, Or.inr ⟨hl, z, by rw [hz]; ring⟩⟩
    have hmem : {s'' : ℝ | s'' + (s - s') ∈ Ioo a b} ∈ 𝓝 s' :=
      (isOpen_Ioo.preimage (continuous_add_const (s - s'))).mem_nhds (by
        show s' + (s - s') ∈ Ioo a b
        rwa [add_sub_cancel])
    exact Filter.mem_of_superset hmem fun s'' hs'' => ⟨_, hs'', hshift s''⟩
  exact isCompact_Icc.inter_right hopen.isClosed_compl

/-- **Compactness along a core.**  If a set of the thickened surface is a neighbourhood of the
points, at the time `u₀`, of a compact set of parameters of a core of a family of germs of
tangles, then at the nearby times it contains the points of these parameters. -/
theorem IsTangleGermFamily.eventually_forall_core_mem (hG : IsTangleGermFamily I X C A)
    (k : Fin n ⊕ Fin m) {K : Set ℝ} (hK : IsCompact K)
    (hKD : K ⊆ coreDom (n := n) (m := m) k) {u₀ : ℝ} {U : Set (S × ℝ)}
    (h : ∀ s ∈ K, U ∈ 𝓝 (core (C u₀) (A u₀) k s)) :
    ∀ᶠ u in 𝓝 u₀, ∀ s ∈ K, core (C u) (A u) k s ∈ U := by
  have key := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun u s => s ∈ coreDom (n := n) (m := m) k → core (C u) (A u) k s ∈ U)
    fun s hs => by
      have hc := hG.continuousOn_core k (u₀, s) ⟨mem_univ _, hKD hs⟩
      have hpre := hc.preimage_mem_nhdsWithin (h s hs)
      rw [mem_nhdsWithin_iff_eventually] at hpre
      filter_upwards [hpre] with z hz hzD using hz ⟨mem_univ _, hzD⟩
  filter_upwards [key] with u hu s hs using hu s hs (hKD hs)

/-- **A strand is isolated.**  Let `s₀` be a parameter of the component `k` of a family of germs
of tangles, in the open interval `(a, b)`, and `u₀` a time strictly between `0` and `1`.  The
point of the core of parameter `s₀` at the time `u₀` has a neighbourhood which, at the times
near `u₀`, contains only points of the cores whose parameters are the same points of the tangle
as parameters of `(a, b)` of the component `k`. -/
theorem IsTangleGermFamily.exists_nhds_forall_sameParam [T2Space S]
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    {k : Fin n ⊕ Fin m} {s₀ a b : ℝ} (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k)
    (hab : s₀ ∈ Ioo a b) :
    ∃ N ∈ 𝓝 (core (C u₀) (A u₀) k s₀), ∀ᶠ u in 𝓝 u₀, ∀ k',
      ∀ s' ∈ coreDom (n := n) (m := m) k', core (C u) (A u) k' s' ∈ N →
        ∃ s ∈ Ioo a b, SameParam k' k s' s := by
  have hg₀ := hG.isTangleGerm (Ioo_subset_Icc_self hu₀)
  have hk' : ∀ k' : Fin n ⊕ Fin m, ∃ N ∈ 𝓝 (core (C u₀) (A u₀) k s₀), ∀ᶠ u in 𝓝 u₀,
      ∀ s' ∈ {s' : ℝ | s' ∈ Icc (0 : ℝ) 1 ∧ ¬∃ s ∈ Ioo a b, SameParam k' k s' s},
        core (C u) (A u) k' s' ∉ N := by
    intro k'
    have hK := isCompact_setOf_not_sameParam k' k a b
    have hKD : {s' : ℝ | s' ∈ Icc (0 : ℝ) 1 ∧ ¬∃ s ∈ Ioo a b, SameParam k' k s' s} ⊆
        coreDom (n := n) (m := m) k' := fun s hs => Icc_subset_coreDom k' hs.1
    have himg := hK.image_of_continuousOn ((hg₀.continuousOn_core k').mono hKD)
    have hnot : core (C u₀) (A u₀) k s₀ ∉ core (C u₀) (A u₀) k' ''
        {s' : ℝ | s' ∈ Icc (0 : ℝ) 1 ∧ ¬∃ s ∈ Ioo a b, SameParam k' k s' s} := by
      rintro ⟨s', hs', heq⟩
      exact hs'.2 ⟨s₀, hab, hg₀.sameParam_of_core_eq (hKD hs') hs₀ heq⟩
    obtain ⟨U, V, hU, hV, hPU, hKV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      isCompact_singleton himg (disjoint_singleton_left.2 hnot)
    refine ⟨U, hU.mem_nhds (hPU rfl), ?_⟩
    filter_upwards [hG.eventually_forall_core_mem k' hK hKD (U := V)
      fun s hs => hV.mem_nhds (hKV ⟨s, hs, rfl⟩)] with u hu s' hs' hN
    exact disjoint_left.1 hUV hN (hu s' hs')
  choose N hN hNev using hk'
  refine ⟨⋂ k', N k', Filter.iInter_mem.2 hN, ?_⟩
  filter_upwards [Filter.eventually_all.2 hNev, Ioo_mem_nhds hu₀.1 hu₀.2]
    with u hu hu01 k' s' hs' hmem
  have hg := hG.isTangleGerm (Ioo_subset_Icc_self hu01)
  obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k' hs'
  by_contra hcon
  refine hu k' s₁ ⟨hs₁, fun ⟨s, hs, h⟩ => hcon ⟨s, hs, hsame.trans h⟩⟩ ?_
  rw [← hsame.core_eq hg]
  exact mem_iInter.1 hmem k'

end Cores

/-! ### The normal form of a tangency -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {n m : ℕ}

/-- **The coordinates of a strand in a wall chart.**  Around a time `u₀` strictly between `0`
and `1` and an interior parameter `s₀` of the component `k` whose point lies over a wall chart,
the coordinates in the chart of the points of the core are the restrictions, to a square about
`(u₀, s₀)`, of smooth functions of the plane. -/
theorem IsWallChart.exists_contDiff_fibreInv_core (hψ : IsWallChart o W e ψ) {X : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    {k : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C u₀) (A u₀) k s₀).1 ∈ e.source) :
    ∃ (Xf Yf Zf : ℝ × ℝ → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ ∞ Xf ∧ ContDiff ℝ ∞ Yf ∧
      ContDiff ℝ ∞ Zf ∧ Ioo (s₀ - b) (s₀ + b) ⊆ interior (coreDom (n := n) (m := m) k) ∧
      Ioo (u₀ - b) (u₀ + b) ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Ioo (u₀ - b) (u₀ + b), ∀ s ∈ Ioo (s₀ - b) (s₀ + b),
        (core (C u) (A u) k s).1 ∈ e.source ∧
        Fibred.fibreInv ψ (core (C u) (A u) k s) = !₂[Xf (u, s), Yf (u, s), Zf (u, s)] := by
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, s₀), p.1 ∈ Ioo (0 : ℝ) 1 ∧
      p.2 ∈ interior (coreDom (n := n) (m := m) k) ∧
      (core (C p.1) (A p.1) k p.2).1 ∈ e.source := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, s₀), p.1 ∈ Ioo (0 : ℝ) 1 :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds hu₀.1 hu₀.2)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, s₀), p.2 ∈ interior (coreDom (n := n) (m := m) k) :=
      continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hs₀)
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, s₀), (core (C p.1) (A p.1) k p.2).1 ∈ e.source :=
      (continuous_fst.continuousAt.comp
        (hG.contMDiffAt_core k hs₀ (u := u₀)).continuousAt).eventually
        (e.open_source.mem_nhds hsrc)
    filter_upwards [h1, h2, h3] with p k1 k2 k3 using ⟨k1, k2, k3⟩
  obtain ⟨η, hη, hsq⟩ := exists_pos_forall_abs_le_of_eventually hnear
  obtain ⟨G, hGc, hGeq⟩ := exists_contDiff_eq_of_abs_lt
    (F := fun p : ℝ × ℝ => Fibred.fibreInv ψ (core (C p.1) (A p.1) k p.2)) hη
    fun u s hu hs => hψ.contDiffAt_fibreInv_core hG (hsq u s hu.le hs.le).2.1
      (hsq u s hu.le hs.le).2.2
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hGc
  have habs : ∀ {x c : ℝ}, x ∈ Ioo (c - η / 2) (c + η / 2) → |x - c| < η / 2 := fun hx =>
    abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : ∀ c : ℝ, |c - c| ≤ η := fun c => by rw [sub_self, abs_zero]; exact hη.le
  refine ⟨fun p => G p 0, fun p => G p 1, fun p => G p 2, η / 2, half_pos hη, hproj 0, hproj 1,
    hproj 2, fun s hs => ?_, fun u hu => ?_, fun u hu s hs => ?_⟩
  · exact (hsq u₀ s (h0 u₀) ((habs hs).le.trans (by linarith))).2.1
  · exact (hsq u s₀ ((habs hu).le.trans (by linarith)) (h0 s₀)).1
  · refine ⟨(hsq u s ((habs hu).le.trans (by linarith))
      ((habs hs).le.trans (by linarith))).2.2, ?_⟩
    have hG' : G (u, s) = Fibred.fibreInv ψ (core (C u) (A u) k s) :=
      hGeq u s (habs hu) (habs hs)
    rw [← hG']
    ext i
    fin_cases i <;> rfl

/-- **The gap of the heights at a tangency.**  At the time of a tangency of a family of germs of
tangles with the wall there is `ε > 0` such that, for every strand `|s - s₀| ≤ r` around the
point of tangency and at the times near the event, no wall point off the strand, over the
component of the wall through the chart, has its height within `ε` of the height of the point
of tangency. -/
theorem IsWallTangency.exists_pos_forall_wallHeight_notMem (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ) {X : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (hev : IsWallTangency o W e C A u₀ k s₀) :
    ∃ ε > 0, ∀ r > 0, ∀ᶠ u in 𝓝 u₀, ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core (C u) (A u) k' s').1 ∈ W →
      (¬∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s) →
      connectedComponentIn W (core (C u) (A u) k' s').1 = connectedComponentIn W (e.symm 0) →
      (core (C u) (A u) k' s').2 ∉
        Icc ((core (C u₀) (A u₀) k s₀).2 - ε) ((core (C u₀) (A u₀) k s₀).2 + ε) := by
  have hu₀ := hev.mem
  have hg₀ := hG.isTangleGerm (Ioo_subset_Icc_self hu₀)
  have hs₀D : s₀ ∈ coreDom (n := n) (m := m) k := interior_subset hev.mem_dom
  have hP₀W : (core (C u₀) (A u₀) k s₀).1 ∈ W := (hψ.mem_wall_iff _ hev.mem_source).2 hev.wall
  -- the point of tangency lies over the component of the wall through the chart
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := by
    rw [hψ.isFibreChart.target_eq]
    exact mem_univ _
  have h0src : e.symm 0 ∈ e.source := e.map_target h0t
  have h0W : e.symm 0 ∈ W := (hψ.mem_wall_iff _ h0src).2 (by rw [e.right_inv h0t]; rfl)
  have hcomp₀ : connectedComponentIn W (core (C u₀) (A u₀) k s₀).1 =
      connectedComponentIn W (e.symm 0) :=
    (connectedComponentIn_eq (inter_source_subset_connectedComponentIn
      hψ.isFibreChart.target_eq hψ.mem_wall_iff h0W h0src ⟨hP₀W, hev.mem_source⟩)).symm
  -- the heights of the other wall points over this component, at the time of the event
  have hfin := hev.isWallTangencyPoint.finite_wallParams hE hW hψ hG
  set T : Set ((Fin n ⊕ Fin m) × ℝ) := {x | x ∈ wallParams W (C u₀) (A u₀) ∧
    connectedComponentIn W (core (C u₀) (A u₀) x.1 x.2).1 = connectedComponentIn W (e.symm 0) ∧
    ¬SameParam x.1 k x.2 s₀} with hT
  have hHfin : ((fun x : (Fin n ⊕ Fin m) × ℝ => (core (C u₀) (A u₀) x.1 x.2).2) '' T).Finite :=
    (hfin.subset fun x hx => hx.1).image _
  have hz₀ : (core (C u₀) (A u₀) k s₀).2 ∉
      (fun x : (Fin n ⊕ Fin m) × ℝ => (core (C u₀) (A u₀) x.1 x.2).2) '' T := by
    rintro ⟨x, ⟨hxw, hxc, hxne⟩, hxz⟩
    exact hxne (hev.heights x.1 k x.2 (mem_coreDom_of_mem_wallParams hxw) s₀ hs₀D hxw.2.2 hP₀W
      (hxc.trans hcomp₀.symm) hxz)
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 (hHfin.isClosed.isOpen_compl.mem_nhds hz₀)
  have ha : ∀ (k' : Fin n ⊕ Fin m) (s' : ℝ), s' ∈ Icc (0 : ℝ) 1 →
      (core (C u₀) (A u₀) k' s').1 ∈ W →
      connectedComponentIn W (core (C u₀) (A u₀) k' s').1 = connectedComponentIn W (e.symm 0) →
      ¬SameParam k' k s' s₀ →
      (core (C u₀) (A u₀) k' s').2 ∉ Icc ((core (C u₀) (A u₀) k s₀).2 - ε' / 2)
        ((core (C u₀) (A u₀) k s₀).2 + ε' / 2) := by
    intro k' s' hs' hQW hQc hne hmem
    obtain ⟨s'', hs'', hlt, hsame⟩ : ∃ s'' ∈ Icc (0 : ℝ) 1, (k'.isLeft → s'' < 1) ∧
        SameParam k' k' s' s'' := by
      by_cases h1 : k'.isLeft ∧ s' = 1
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => zero_lt_one, rfl,
          Or.inr ⟨h1.1, -1, by rw [h1.2]; norm_num⟩⟩
      · exact ⟨s', hs', fun hl => lt_of_le_of_ne hs'.2 fun h => h1 ⟨hl, h⟩, SameParam.rfl⟩
    have hcore : core (C u₀) (A u₀) k' s' = core (C u₀) (A u₀) k' s'' := hsame.core_eq hg₀
    have hxT : ((k', s'') : (Fin n ⊕ Fin m) × ℝ) ∈ T :=
      ⟨⟨hs'', hlt, by rw [← hcore]; exact hQW⟩, by rw [← hcore]; exact hQc,
        fun h => hne (hsame.trans h)⟩
    have hin : (core (C u₀) (A u₀) k' s').2 ∈ Metric.ball (core (C u₀) (A u₀) k s₀).2 ε' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    exact hball hin ⟨(k', s''), hxT, by rw [hcore]⟩
  refine ⟨ε' / 2, by positivity, fun r hr => ?_⟩
  have hk' : ∀ k' : Fin n ⊕ Fin m, ∀ᶠ u in 𝓝 u₀,
      ∀ s' ∈ {s' : ℝ | s' ∈ Icc (0 : ℝ) 1 ∧ ¬∃ s ∈ Ioo (s₀ - r) (s₀ + r), SameParam k' k s' s},
        core (C u) (A u) k' s' ∈ {x : S × ℝ | x.1 ∈ W →
          connectedComponentIn W x.1 = connectedComponentIn W (e.symm 0) →
          x.2 ∉ Icc ((core (C u₀) (A u₀) k s₀).2 - ε' / 2)
            ((core (C u₀) (A u₀) k s₀).2 + ε' / 2)} := by
    intro k'
    refine hG.eventually_forall_core_mem k' (isCompact_setOf_not_sameParam k' k _ _)
      (fun s hs => Icc_subset_coreDom k' hs.1) fun s' hs' => ?_
    by_cases hQW : (core (C u₀) (A u₀) k' s').1 ∈ W
    · by_cases hQc : connectedComponentIn W (core (C u₀) (A u₀) k' s').1 =
          connectedComponentIn W (e.symm 0)
      · have hz := ha k' s' hs'.1 hQW hQc fun h =>
          hs'.2 ⟨s₀, ⟨by linarith, by linarith⟩, h⟩
        have hopen : {x : S × ℝ | x.2 ∉ Icc ((core (C u₀) (A u₀) k s₀).2 - ε' / 2)
            ((core (C u₀) (A u₀) k s₀).2 + ε' / 2)} ∈ 𝓝 (core (C u₀) (A u₀) k' s') :=
          (isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hz
        exact Filter.mem_of_superset hopen fun x hx _ _ => hx
      · have h1 : ∀ᶠ x : S × ℝ in 𝓝 (core (C u₀) (A u₀) k' s'), x.1 ∈ W →
            connectedComponentIn W x.1 =
              connectedComponentIn W (core (C u₀) (A u₀) k' s').1 :=
          continuous_fst.continuousAt.eventually (hW.eventually_connectedComponentIn_eq hE hQW)
        filter_upwards [h1] with x hx hxW hxc
        exact absurd ((hx hxW).symm.trans hxc) hQc
    · have h1 : ∀ᶠ x : S × ℝ in 𝓝 (core (C u₀) (A u₀) k' s'), x.1 ∉ W :=
        continuous_fst.continuousAt.eventually (hW.isClosed.isOpen_compl.mem_nhds hQW)
      filter_upwards [h1] with x hx hxW
      exact absurd hxW hx
  filter_upwards [Filter.eventually_all.2 hk', Ioo_mem_nhds hu₀.1 hu₀.2]
    with u hu hu01 k' s' hs' hW' hnot hc
  have hg := hG.isTangleGerm (Ioo_subset_Icc_self hu01)
  obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k' hs'
  have hcore := hsame.core_eq hg
  have key := hu k' s₁
    ⟨hs₁, fun ⟨s, hs, h⟩ => hnot ⟨s, Ioo_subset_Icc_self hs, hsame.trans h⟩⟩
  rw [← hcore] at key
  exact key hW' hc

/-- **The normal form of a tangency with the wall, in its wall chart.**  Write
`(X, Y, Z) (u, s)` for the coordinates, in the wall chart, of the point of parameter `s` of the
component `k` at the time `u`.  There are smooth functions `X`, `Y`, `Z` of the plane, signs
`ς`, `τ`, a window `|s - s₀| ≤ r` of parameters, the *strand*, a window `|u - u₀| ≤ δ` of times,
a size `d` and intervals `Y₁ < Y₁' < Y₂' < Y₂`, `Z₁ < Z₁' < Z₂' < Z₂` such that, for the times
and the parameters of the two windows:

* `(X, Y, Z) (u, s)` are the coordinates of the point of the strand (on slightly larger open
  windows), `|X| < d`, `Y` and `Z` are strictly monotone along the strand; the middle half of
  the strand has `Y` in `(Y₁', Y₂')`, every `y` in `[Y₁, Y₂]` is taken by `Y (u, ·)` on the
  strand, and `Z` is in `(Z₁', Z₂')`;
* on the side `τ (u - u₀) < 0` of the event, and at the time `u₀` except at `s₀`, the strand is
  on the side `ς X < 0` of the wall; outside its middle half the strand is on this side at all
  times;
* on the side `τ (u - u₀) > 0` the strand crosses the wall exactly twice, at two simple zeros
  `s₋ < s₊` of `X (u, ·)` in the middle half, and `ς X > 0` exactly between them;
* the box `|x| ≤ 8 d`, `y ∈ [Y₁, Y₂]`, `z ∈ [Z₁, Z₂]` of the chart contains no other point of
  the cores; no wall point off the strand, over the component of the wall through the chart,
  has its height in `[Z₁, Z₂]`. -/
theorem IsWallTangency.exists_normalForm [T2Space S] (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ) {X : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A) {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ}
    (hev : IsWallTangency o W e C A u₀ k s₀) :
    ∃ (Xf Yf Zf : ℝ × ℝ → ℝ) (ς τ r r' δ δ' d Y₁ Y₁' Y₂' Y₂ Z₁ Z₁' Z₂' Z₂ : ℝ),
      ContDiff ℝ ∞ Xf ∧ ContDiff ℝ ∞ Yf ∧ ContDiff ℝ ∞ Zf ∧
      (ς = 1 ∨ ς = -1) ∧ (τ = 1 ∨ τ = -1) ∧ 0 < r ∧ r < r' ∧ 0 < δ ∧ δ < δ' ∧ 0 < d ∧
      Y₁ < Y₁' ∧ Y₁' < Y₂' ∧ Y₂' < Y₂ ∧ Z₁ < Z₁' ∧ Z₁' < Z₂' ∧ Z₂' < Z₂ ∧
      Ioo (s₀ - r') (s₀ + r') ⊆ interior (coreDom (n := n) (m := m) k) ∧
      Ioo (u₀ - δ') (u₀ + δ') ⊆ Ioo (0 : ℝ) 1 ∧
      -- the coordinates of the strand
      (∀ u ∈ Ioo (u₀ - δ') (u₀ + δ'), ∀ s ∈ Ioo (s₀ - r') (s₀ + r'),
        (core (C u) (A u) k s).1 ∈ e.source ∧
        Fibred.fibreInv ψ (core (C u) (A u) k s) = !₂[Xf (u, s), Yf (u, s), Zf (u, s)]) ∧
      (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ s ∈ Icc (s₀ - r) (s₀ + r),
        |Xf (u, s)| < d ∧ deriv (fun t => Yf (u, t)) s ≠ 0 ∧ deriv (fun t => Zf (u, t)) s ≠ 0 ∧
        Zf (u, s) ∈ Ioo Z₁' Z₂' ∧ (|s - s₀| ≤ r / 2 → Yf (u, s) ∈ Ioo Y₁' Y₂') ∧
        (r / 2 ≤ |s - s₀| → ς * Xf (u, s) < 0) ∧
        (τ * (u - u₀) ≤ 0 → (u, s) ≠ (u₀, s₀) → ς * Xf (u, s) < 0)) ∧
      (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ y ∈ Icc Y₁ Y₂, ∃ s ∈ Icc (s₀ - r) (s₀ + r),
        Yf (u, s) = y) ∧
      -- the two wall points after the event
      (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), 0 < τ * (u - u₀) → ∃ sm sp : ℝ,
        s₀ - r / 2 < sm ∧ sm < sp ∧ sp < s₀ + r / 2 ∧ Xf (u, sm) = 0 ∧ Xf (u, sp) = 0 ∧
        0 < ς * deriv (fun t => Xf (u, t)) sm ∧ ς * deriv (fun t => Xf (u, t)) sp < 0 ∧
        ∀ s ∈ Icc (s₀ - r) (s₀ + r), (0 < ς * Xf (u, s) ↔ s ∈ Ioo sm sp) ∧
          (Xf (u, s) = 0 → s = sm ∨ s = sp)) ∧
      -- isolation and the gap of the heights
      (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
        core (C u) (A u) k' s' ∈
          ψ '' {q | |q 0| ≤ 8 * d ∧ q 1 ∈ Icc Y₁ Y₂ ∧ q 2 ∈ Icc Z₁ Z₂} →
        ∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s) ∧
      ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
        (core (C u) (A u) k' s').1 ∈ W →
        (¬∃ s ∈ Icc (s₀ - r) (s₀ + r), SameParam k' k s' s) →
        connectedComponentIn W (core (C u) (A u) k' s').1 = connectedComponentIn W (e.symm 0) →
        (core (C u) (A u) k' s').2 ∉ Icc Z₁ Z₂ := by
  have hs₀D : s₀ ∈ coreDom (n := n) (m := m) k := interior_subset hev.mem_dom
  -- the coordinates of the strand, as smooth functions of the plane
  obtain ⟨Xf, Yf, Zf, b, hb, hXc, hYc, hZc, hbD, hb01, hcoord⟩ :=
    hψ.exists_contDiff_fibreInv_core hG hev.mem hev.mem_dom hev.mem_source
  have hu₀b : u₀ ∈ Ioo (u₀ - b) (u₀ + b) := ⟨by linarith, by linarith⟩
  have hs₀b : s₀ ∈ Ioo (s₀ - b) (s₀ + b) := ⟨by linarith, by linarith⟩
  have hXe : ∀ u ∈ Ioo (u₀ - b) (u₀ + b), ∀ s ∈ Ioo (s₀ - b) (s₀ + b),
      Xf (u, s) = e (core (C u) (A u) k s).1 0 := fun u hu s hs => by
    obtain ⟨k3, k4⟩ := hcoord u hu s hs
    rw [← hψ.fibreInv_apply_zero k3, k4]
    rfl
  have hYe : ∀ u ∈ Ioo (u₀ - b) (u₀ + b), ∀ s ∈ Ioo (s₀ - b) (s₀ + b),
      Yf (u, s) = e (core (C u) (A u) k s).1 1 := fun u hu s hs => by
    obtain ⟨k3, k4⟩ := hcoord u hu s hs
    rw [← hψ.fibreInv_apply_one k3, k4]
    rfl
  have hZe : ∀ u ∈ Ioo (u₀ - b) (u₀ + b), ∀ s ∈ Ioo (s₀ - b) (s₀ + b),
      Zf (u, s) = (core (C u) (A u) k s).2 := fun u hu s hs => by
    obtain ⟨k3, k4⟩ := hcoord u hu s hs
    rw [← hψ.fibreInv_apply_two k3, k4]
    rfl
  have evs : ∀ᶠ s in 𝓝 s₀, s ∈ Ioo (s₀ - b) (s₀ + b) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have evu : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo (u₀ - b) (u₀ + b) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have eX : (fun s => Xf (u₀, s)) =ᶠ[𝓝 s₀] fun s => e (core (C u₀) (A u₀) k s).1 0 := by
    filter_upwards [evs] with s hs using hXe u₀ hu₀b s hs
  have eXu : (fun u => Xf (u, s₀)) =ᶠ[𝓝 u₀] fun u => e (core (C u) (A u) k s₀).1 0 := by
    filter_upwards [evu] with u hu using hXe u hu s₀ hs₀b
  have eY : (fun s => Yf (u₀, s)) =ᶠ[𝓝 s₀] fun s => e (core (C u₀) (A u₀) k s).1 1 := by
    filter_upwards [evs] with s hs using hYe u₀ hu₀b s hs
  have eZ : (fun s => Zf (u₀, s)) =ᶠ[𝓝 s₀] fun s => (core (C u₀) (A u₀) k s).2 := by
    filter_upwards [evs] with s hs using hZe u₀ hu₀b s hs
  have hX0 : Xf (u₀, s₀) = 0 := by rw [hXe u₀ hu₀b s₀ hs₀b]; exact hev.wall
  have hXs : deriv (fun s => Xf (u₀, s)) s₀ = 0 := by rw [eX.deriv_eq]; exact hev.tangent
  have hXss : deriv (deriv fun s => Xf (u₀, s)) s₀ ≠ 0 := by
    rw [eX.deriv.deriv_eq]
    exact hev.deriv2
  have hXu : deriv (fun u => Xf (u, s₀)) u₀ ≠ 0 := by rw [eXu.deriv_eq]; exact hev.speed
  have hYs : deriv (fun s => Yf (u₀, s)) s₀ ≠ 0 := by rw [eY.deriv_eq]; exact hev.shadow
  have hZs : deriv (fun s => Zf (u₀, s)) s₀ ≠ 0 := by rw [eZ.deriv_eq]; exact hev.slope
  -- the analysis of the coordinates
  obtain ⟨ς, τ, r₀, hς, hτ, hr₀, hr₀b, hA⟩ :=
    exists_tangency_windows hXc hYc hZc hX0 hXs hXss hXu hYs hZs hb
  -- a neighbourhood of the point of tangency which meets the cores along the strand only
  obtain ⟨N, hN, hNev⟩ := hG.exists_nhds_forall_sameParam hev.mem hs₀D
    (a := s₀ - r₀) (b := s₀ + r₀) ⟨by linarith, by linarith⟩
  have hq₀ : Fibred.fibreInv ψ (core (C u₀) (A u₀) k s₀) =
      !₂[Xf (u₀, s₀), Yf (u₀, s₀), Zf (u₀, s₀)] := (hcoord u₀ hu₀b s₀ hs₀b).2
  have hψq₀ : ψ !₂[Xf (u₀, s₀), Yf (u₀, s₀), Zf (u₀, s₀)] = core (C u₀) (A u₀) k s₀ := by
    rw [← hq₀]
    exact hψ.isFibreChart.apply_fibreInv (hψ.mem_range_iff.2 hev.mem_source)
  have hpre : ψ ⁻¹' N ∈
      𝓝 (!₂[Xf (u₀, s₀), Yf (u₀, s₀), Zf (u₀, s₀)] : EuclideanSpace ℝ (Fin 3)) :=
    hψ.isFibreChart.contMDiff.continuous.continuousAt.preimage_mem_nhds (by rwa [hψq₀])
  obtain ⟨ρ₁, hρ₁, hbox⟩ := exists_pos_forall_abs_le_mem_of_mem_nhds hpre
  -- the gap of the heights
  obtain ⟨ε, hε, hgap⟩ := hev.exists_pos_forall_wallHeight_notMem hE hW hψ hG
  have hz₀ : (core (C u₀) (A u₀) k s₀).2 = Zf (u₀, s₀) := (hZe u₀ hu₀b s₀ hs₀b).symm
  have hρ : 0 < min ρ₁ ε := lt_min hρ₁ hε
  obtain ⟨r, δA, Y₁, Y₁', Y₂', Y₂, hr, hrr₀, hδA, hδAb, hY1, hY2, hY3, hYlo, hYhi, hstrand,
    hsurj, hzeros, hout⟩ := hA (min ρ₁ ε) hρ
  set ρ := min ρ₁ ε with hρ_def
  have hρ₁' : ρ ≤ ρ₁ := min_le_left _ _
  have hρε : ρ ≤ ε := min_le_right _ _
  -- the window of times
  obtain ⟨δE, hδE, hballE⟩ := Metric.eventually_nhds_iff.1 (hNev.and (hgap r hr))
  have hδ : 0 < min δA (δE / 2) := lt_min hδA (by positivity)
  have hδ1 : min δA (δE / 2) ≤ δA := min_le_left _ _
  have hδ2 : min δA (δE / 2) < δE := (min_le_right _ _).trans_lt (by linarith)
  have huA : ∀ u ∈ Icc (u₀ - min δA (δE / 2)) (u₀ + min δA (δE / 2)),
      u ∈ Icc (u₀ - δA) (u₀ + δA) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hub : ∀ u ∈ Icc (u₀ - min δA (δE / 2)) (u₀ + min δA (δE / 2)),
      u ∈ Ioo (u₀ - b) (u₀ + b) := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have huE : ∀ u ∈ Icc (u₀ - min δA (δE / 2)) (u₀ + min δA (δE / 2)), dist u u₀ < δE :=
    fun u hu => by
      rw [Real.dist_eq]
      exact (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans_lt hδ2
  refine ⟨Xf, Yf, Zf, ς, τ, r, b, min δA (δE / 2), b, ρ / 8, Y₁, Y₁', Y₂', Y₂,
    Zf (u₀, s₀) - ρ, Zf (u₀, s₀) - ρ / 2, Zf (u₀, s₀) + ρ / 2, Zf (u₀, s₀) + ρ, hXc, hYc, hZc,
    hς, hτ, hr, hrr₀.trans hr₀b, hδ, hδ1.trans_lt hδAb, by positivity, hY1, hY2, hY3,
    by linarith, by linarith, by linarith, hbD, hb01, hcoord,
    fun u hu => hstrand u (huA u hu), fun u hu => hsurj u (huA u hu),
    fun u hu => hzeros u (huA u hu), ?_, ?_⟩
  · rintro u hu k' s' hs' ⟨q, ⟨hq0, hq1, hq2⟩, hqe⟩
    have hqN : ψ q ∈ N := by
      refine hbox q ?_ ?_ ?_
      · show |q 0 - Xf (u₀, s₀)| ≤ ρ₁
        rw [hX0, sub_zero]
        linarith
      · show |q 1 - Yf (u₀, s₀)| ≤ ρ₁
        exact abs_le.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
      · show |q 2 - Zf (u₀, s₀)| ≤ ρ₁
        exact abs_le.2 ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
    obtain ⟨s, hs, hsame⟩ := (hballE (huE u hu)).1 k' s' hs' (hqe ▸ hqN)
    have hg := hG.isTangleGerm (Ioo_subset_Icc_self (hb01 (hub u hu)))
    have hsb : s ∈ Ioo (s₀ - b) (s₀ + b) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hfib : Fibred.fibreInv ψ (core (C u) (A u) k s) = q := by
      rw [← hsame.core_eq hg, ← hqe, hψ.isFibreChart.fibreInv_apply]
    have hYq : Yf (u, s) = q 1 := by
      have h := (hcoord u (hub u hu) s hsb).2
      rw [hfib] at h
      rw [h]
      rfl
    exact ⟨s, hout u (huA u hu) s ⟨hs.1.le, hs.2.le⟩ (by rw [hYq]; exact hq1), hsame⟩
  · intro u hu k' s' hs' hW' hnot hc hmem
    refine (hballE (huE u hu)).2 k' s' hs' hW' hnot hc ⟨?_, ?_⟩
    · rw [hz₀]
      linarith [hmem.1]
    · rw [hz₀]
      linarith [hmem.2]

end Skein.KRel
