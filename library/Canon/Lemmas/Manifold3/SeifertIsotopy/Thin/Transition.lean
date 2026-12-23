/-
The transition of returning arcs across one critical orbit of a band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Separatrix

/-!
# The transition across one critical orbit

In a band of heights with one critical orbit a low arc at the bottom and a high arc at the top
have one of three fates: the low arc rises to the top, the high arc descends to the bottom, or
their segments are neighbours on one edge and a curve along the separatrices of the saddle
bypasses both, monotone in the height.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSimpleBand.exists_transition`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ p d ε a b a' b' α β α' β' c : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- A raised arc moved along the strip by an integer. -/
theorem IsRaisedArc.add_int {G : ℝ × ℝ → ℝ} {v : ℝ} (h : IsRaisedArc g G v p c a b α β)
    (hg : ∀ z, g (z + (0, 1)) = g z) (hG : ∀ z, G (z + (0, 1)) = G z) (m : ℤ) :
    IsRaisedArc g G v p c (a + m) (b + m) (α + m) (β + m) := by
  have hf : ∀ θ, g (c, θ - m) = g (c, θ) := fun θ => by
    have : Periodic g ((0, 1) : ℝ × ℝ) := hg
    simpa [sub_eq_add_neg] using this.zsmul (-m) (c, θ)
  have hd : ∀ θ, deriv (fun r => g (c, r)) (θ + m) = deriv (fun r => g (c, r)) θ := fun θ => by
    conv_lhs => rw [show (fun r => g (c, r)) = fun r => g (c, r - m) from
      funext fun r => (hf r).symm]
    rw [deriv_comp_sub_const (f := fun r => g (c, r)), add_sub_cancel_right]
  have hshift : ∀ x y : ℝ, ∀ θ ∈ Icc (x + m) (y + m), θ - m ∈ Icc x y := fun x y θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨by linarith [h.left_lt], by linarith [h.lt_right], fun x hx y hy hxy => ?_,
    fun x hx y hy hxy => ?_, by rw [← hf, add_sub_cancel_right, h.left],
    by rw [← hf, add_sub_cancel_right, h.right], fun θ hθ => ?_, by linarith [h.short],
    by rw [hd]; exact h.deriv_left, by rw [hd]; exact h.deriv_right, ?_⟩
  · show g (c, y) < g (c, x)
    rw [← hf x, ← hf y]
    exact h.anti (hshift α a x hx) (hshift α a y hy) (by linarith)
  · show g (c, x) < g (c, y)
    rw [← hf x, ← hf y]
    exact h.mono (hshift b β x hx) (hshift b β y hy) (by linarith)
  · rw [← hf]
    exact h.below _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · obtain ⟨w, hw, hwa, hwb⟩ := h.arc
    exact ⟨_, hw.add_int hG m, by simp [hwa], by simp [hwb]⟩

/-- A push repeats along the strip. -/
theorem boxPush_add_one (hg : ∀ z, g (z + (0, 1)) = g z) (η v : ℝ) (z : ℝ × ℝ) :
    boxPush g z₀ e d η v (z + (0, 1)) = boxPush g z₀ e d η v z := by
  have h := boxBump_add_int z₀ e d z 1
  simp only [Int.cast_one] at h
  simp only [boxPush, hg, h]

/-- An arc raised to the critical value which avoids the box rises on to the top. -/
theorem IsSimpleBand.exists_side_top_of_not_touches (h : IsSimpleBand g t₀ t₁ p z₀) {σ τ : ℝ}
    (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel
      (boxPush (fun z => -g z) z₀ (boxSwap e) d (s * ε) (-t₁ + s * (-g z₀ - -t₁))) 0)
    (hr : IsRaisedArc g (boxPush g z₀ e d ε (g z₀)) (g z₀) p c a b α β) (hab : a < b)
    {w : ℝ → ℝ × ℝ} (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w) (hwa : w (-1) = (c, α))
    (hwb : w 1 = (c, β)) (hnt : ¬Touches z₀ e d w) :
    ∃ A B u, IsSideArc g t₁ c A B u ∧ B < A + p ∧ A < a ∧ b < B := by
  have hv := hB.band z₀ hB.center_mem
  have hc : |c| = 1 := by simpa [hwa] using hw.start
  set F : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    boxPush g z₀ e d (-((1 - q.1) * ε)) (g z₀ + q.1 * (t₁ - g z₀)) q.2
  have hFeq : ∀ s, (fun z => F (s, z)) = fun z => -boxPush (fun z => -g z) z₀ (boxSwap e) d
      ((1 - s) * ε) (-t₁ + (1 - s) * (-g z₀ - -t₁)) z := fun s => funext fun z => by
    simp only [F, boxPush, boxBump_boxSwap]
    ring
  obtain ⟨α₁, β₁, hr₁⟩ := h.exists_rise hv.1.le (v := t₁) ⟨hv.2, le_rfl⟩ hc hr.below hr.deriv_left
    hr.deriv_right (F := F)
    (((h.low.smooth.comp contDiff_snd).add (((contDiff_const.sub contDiff_fst).mul
      contDiff_const).neg.mul (hB.contDiff_boxBump.comp contDiff_snd))).sub
      (contDiff_const.add (contDiff_fst.mul contDiff_const)))
    (fun s hs => by
      rw [hFeq]
      simpa using (hreg (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg)
    (fun s z => boxPush_add_one h.low.period _ _ z)
    (fun s z hz => by simp [F, boxPush, hB.boxBump_edge hz]) (w := w)
    ((hB.isBandArc_of_not_touches hw hnt (-ε)).congr fun y hy => by
      simpa [F] using (hB.isBandArc_of_not_touches hw hnt (-ε)).level y hy) hwa hwb
  obtain ⟨u, hu, hua, hub⟩ := hr₁.arc
  obtain ⟨hside, hshort⟩ := hr₁.isSideArc (hr.left_lt.trans (hab.trans hr.lt_right))
    (hu.congr (g' := g) (t' := t₁) fun y hy => by
      have := hu.level y hy
      simp only [F, boxPush, sub_self, zero_mul, neg_zero, add_zero, one_mul, add_sub_cancel,
        sub_eq_zero] at this
      exact this) hua hub
  exact ⟨α₁, β₁, u, hside, hshort, hr₁.left_lt.trans hr.left_lt, hr.lt_right.trans hr₁.lt_right⟩

/-- Raised low and high arcs through a saddle box which share the end between their segments are
bypassed. -/
theorem IsPushedSaddle.isBypassed (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε)
    (h : IsSimpleBand g t₀ t₁ p z₀)
    (hL : IsRaisedArc g (boxPush g z₀ e d ε (g z₀)) (g z₀) p c a b α β)
    (hH : IsRaisedArc (fun z => -g z) (boxPush (fun z => -g z) z₀ (boxSwap e) d ε (-g z₀))
      (-g z₀) p c a' b' α' β') (hab : a < b) (hab' : a' < b')
    {w u : ℝ → ℝ × ℝ} (hw : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w)
    (hwa : w (-1) = (c, α)) (hwb : w 1 = (c, β))
    (hu : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 u) (hua : u (-1) = (c, α'))
    (hub : u 1 = (c, β')) (htw : Touches z₀ e d w) (htu : Touches z₀ e d u) (heq : β = α') :
    IsBypassed g p c a b a' b' := by
  subst heq
  set f := fun θ => g (c, θ)
  have hc : |c| = 1 := by simpa [hwa] using hw.start
  have h1 : α < a := hL.left_lt
  have h2 : b < β := hL.lt_right
  have h3 : β < a' := hH.left_lt
  have h4 : b' < β' := hH.lt_right
  have hp := h.period_le
  have hH' : StrictMonoOn f (Icc β a') := fun x hx y hy hxy =>
    neg_lt_neg_iff.1 (hH.anti hx hy hxy)
  have hanti : StrictAntiOn f (Icc b' β') := fun x hx y hy hxy =>
    neg_lt_neg_iff.1 (hH.mono hx hy hxy)
  have hfβ' : f β' = g z₀ := neg_inj.1 hH.right
  have hdβ' : deriv f β' < 0 := by
    have := hH.deriv_right
    rw [deriv.fun_neg] at this
    exact neg_pos.1 this
  have hspan : β' ≤ α + p := by
    by_contra hlt
    rw [not_le] at hlt
    have hper : g (c, α + p) = g z₀ := (h.edge_period c α hc).trans hL.left
    exact absurd hper (neg_lt_neg_iff.1 (hH.below (α + p) ⟨hL.short, hlt⟩)).ne'
  have hne : ∀ x y : ℝ, x < y → y < x + 1 → ∀ n : ℤ, y ≠ x + n ∧ x ≠ y + n := by
    intro x y hxy hyx n
    constructor <;> intro he
    · have h0 : (0 : ℝ) < n := by linarith
      have h1 : (n : ℝ) < 1 := by linarith
      norm_cast at h0 h1
      omega
    · have h0 : (-1 : ℝ) < n := by linarith
      have h1 : (n : ℝ) < 0 := by linarith
      norm_cast at h0 h1
      omega
  have hαβ : α < β := h1.trans (hab.trans h2)
  have hβ : β < β' := h3.trans (hab'.trans h4)
  obtain ⟨s, r, i, j, k, hx₁, hx₂⟩ := hS.exists_opposite hw hu htw htu (hwb.trans hua.symm)
    (fun n => by
      rw [hua, hub, hwa]
      exact ⟨fun he => (hne α β hαβ (by linarith [hL.short]) n).1 (by simpa using he),
        fun he => (hne α β' (hαβ.trans hβ) (by linarith) n).1 (by simpa using he)⟩)
    (fun n => by
      rw [hwa, hwb, hub]
      exact ⟨fun he => (hne α β' (hαβ.trans hβ) (by linarith) n).2 (by simpa using he),
        fun he => (hne β β' hβ (by linarith) n).2 (by simpa using he)⟩)
  refine ⟨h2.trans h3, ?_, α, β', h1, h4, hspan, hL.anti, hanti,
    hL.left.trans hfβ'.symm, ?_, fun ρ hρ => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h2.le h3.le]
    exact hL.mono.union hH' (isGreatest_Icc h2.le) (isLeast_Icc h3.le)
  · obtain ⟨Λ, hΛ, hΛa, hΛb⟩ := hS.exists_separatrix hw hu.reverse hx₁ hx₂ fun m => by
      simp only [neg_neg, hwa, hwb, hub]
      exact ⟨fun he => (hne α β' (hαβ.trans hβ) (by linarith) (-m)).1
          (by linarith [show β' + (m : ℝ) = α from by simpa using he, Int.cast_neg (R := ℝ) m]),
        fun he => (hne β β' hβ (by linarith) (-m)).1
          (by linarith [show β' + (m : ℝ) = β from by simpa using he, Int.cast_neg (R := ℝ) m])⟩
    rw [show g (c, α) = g z₀ from hL.left]
    exact ⟨Λ, hΛ, hΛa.trans hwa, hΛb.trans (by simpa using hub)⟩
  set ρ' := min (min ρ (a - α)) (min (β' - b') (1 / 4))
  have hρ' : 0 < ρ' := lt_min (lt_min hρ (by linarith)) (lt_min (by linarith) (by norm_num))
  obtain ⟨γ, u₁, u₂, η, hu₁, hu₂, -, hη, hγ, hout, hin, hd', hinj, hval, hneg⟩ :=
    hS.exists_bypassCurve h.low.smooth hw hu.reverse hx₁ hx₂ hwa (by simp [hub])
      (hαβ.trans hβ) hL.deriv_left hdβ' hρ'
  have e1 : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ρ' ≤ a - α := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ρ' ≤ β' - b' := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ρ' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ, u₁, u₂, η, hu₁.trans_le e1, hu₂.trans_le e1, ?_, ?_, ?_, hη, hγ, hout, hin, hd',
    hinj, fun x hx => ?_, hneg⟩
  · linarith [(abs_lt.1 hu₁).2]
  · linarith [(abs_lt.1 hu₂).1]
  · linarith [(abs_lt.1 hu₁).1, (abs_lt.1 hu₂).2]
  · rw [show g (c, α) = g z₀ from hL.left]
    exact (hval x hx).trans_le e1

/-- The family which pushes the levels from the bottom to the critical value is smooth. -/
theorem IsMorseBox.contDiff_push {σ τ : ℝ} (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d)
    (hg : ContDiff ℝ ∞ g) (ε t v : ℝ) : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) =>
      boxPush g z₀ e d (q.1 * ε) (t + q.1 * (v - t)) q.2 :=
  ((hg.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).mul
    (hB.contDiff_boxBump.comp contDiff_snd))).sub
      (contDiff_const.add (contDiff_fst.mul contDiff_const))

/-- A low arc rises to the push of the critical value. -/
theorem IsSimpleBand.exists_pushed (h : IsSimpleBand g t₀ t₁ p z₀) {σ τ : ℝ}
    (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d) {w : ℝ → ℝ × ℝ} (hL : IsSideArc g t₀ c a b w)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1,
      IsRegularLevel (boxPush g z₀ e d (s * ε) (t₀ + s * (g z₀ - t₀))) 0) :
    ∃ α β, IsRaisedArc g (boxPush g z₀ e d ε (g z₀)) (g z₀) p c a b α β := by
  have hv := hB.band z₀ hB.center_mem
  obtain ⟨α, β, hr⟩ := h.exists_raised hL ⟨hv.1, hv.2.le⟩
    (hB.contDiff_push h.low.smooth ε t₀ (g z₀)) hreg
    (fun s z => boxPush_add_one h.low.period _ _ z) (fun z _ => by simp [boxPush])
    (fun s z hz => by simp [boxPush, hB.boxBump_edge hz])
  simp only [one_mul, add_sub_cancel] at hr
  exact ⟨α, β, hr⟩

/-- **The transition across one critical orbit.** A low arc at the bottom of the band rises to the
top, or a high arc at the top descends to the bottom, or their segments are neighbours on one edge
and are bypassed by curves monotone in the height. -/
theorem IsSimpleBand.exists_transition (h : IsSimpleBand g t₀ t₁ p z₀) {e' : ℝ}
    {w u : ℝ → ℝ × ℝ} (hL : IsSideArc g t₀ c a b w)
    (hH : IsSideArc (fun z => -g z) (-t₁) e' a' b' u) :
    (∃ A B v, IsSideArc g t₁ c A B v ∧ B < A + p ∧ A < a ∧ b < B) ∨
      (∃ A B v, IsSideArc (fun z => -g z) (-t₀) e' A B v ∧ B < A + p ∧ A < a' ∧ b' < B) ∨
      (c = e' ∧ ∃ k : ℤ, IsBypassed g p c a b (a' + k) (b' + k) ∨
        IsBypassed (fun z => -g z) p c (a' + k) (b' + k) a b) := by
  by_cases hfree : ∀ z : ℝ × ℝ, |z.1| < 1 → g z ∈ Icc t₀ t₁ → fderiv ℝ g z ≠ 0
  · exact Or.inl (h.exists_side_top hL hfree)
  simp only [not_forall, not_not] at hfree
  obtain ⟨z, hz, hgz, hdz⟩ := hfree
  obtain ⟨k, rfl⟩ := h.critical z hz hgz hdz
  have hper : ∀ z, g (z + (0, (k : ℝ))) = g z := fun z => by
    have : Periodic g ((0, 1) : ℝ × ℝ) := h.low.period
    simpa using this.zsmul k z
  simp only [Prod.fst_add, add_zero] at hz
  rw [hper] at hgz
  rw [← fderiv_comp_add_right (f := g) ((0 : ℝ), (k : ℝ)), funext hper] at hdz
  have hgz' : g z₀ ∈ Ioo t₀ t₁ :=
    ⟨hgz.1.lt_of_ne fun he => h.low.regular z₀ hz.le he.symm hdz,
      hgz.2.lt_of_ne fun he => h.high.regular z₀ hz.le he hdz⟩
  obtain ⟨e, σ, τ, d, hB, hστ⟩ := exists_isMorseBox h hz hgz' hdz
  obtain ⟨ε₁, hε₁, hε₁d, hsmall, hreg₁⟩ := hB.exists_push h
  obtain ⟨ε₂, hε₂, -, -, hreg₂⟩ := hB.neg.exists_push h.neg
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hregL : ∀ s ∈ Icc (0 : ℝ) 1,
      IsRegularLevel (boxPush g z₀ e d (s * ε) (t₀ + s * (g z₀ - t₀))) 0 := fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := push_segment_mem hgz'.1 ⟨hε, min_le_left _ _⟩ hs
    exact hreg₁ _ h₁ _ h₂ h₃
  have hregH : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel (boxPush (fun z => -g z) z₀ (boxSwap e) d
      (s * ε) (-t₁ + s * (-g z₀ - -t₁))) 0 := fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := push_segment_mem (neg_lt_neg hgz'.2) ⟨hε, min_le_right _ _⟩ hs
    exact hreg₂ _ h₁ _ h₂ h₃
  obtain ⟨α, β, hrL⟩ := h.exists_pushed hB hL hregL
  obtain ⟨α', β', hrH⟩ := h.neg.exists_pushed hB.neg hH hregH
  obtain ⟨wL, hwL, hwLa, hwLb⟩ := hrL.arc
  obtain ⟨wH, hwH, hwHa, hwHb⟩ := hrH.arc
  by_cases htL : Touches z₀ e d wL
  swap
  · exact Or.inl (h.exists_side_top_of_not_touches hB hregH hrL hL.lt hwL hwLa hwLb htL)
  have hregL' : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel (boxPush (fun z => - -g z) z₀
      (boxSwap (boxSwap e)) d (s * ε) (- -t₀ + s * (- -g z₀ - - -t₀))) 0 := fun s hs => by
    have he : boxPush (fun z => - -g z) z₀ (boxSwap (boxSwap e)) d (s * ε)
        (- -t₀ + s * (- -g z₀ - - -t₀)) = boxPush g z₀ e d (s * ε) (t₀ + s * (g z₀ - t₀)) := by
      ext z
      simp [boxPush, boxBump_boxSwap]
    rw [he]
    exact hregL s hs
  have hdisc : ∀ w, Touches z₀ (boxSwap e) d w ↔ Touches z₀ e d w := fun w => by
    simp [Touches, boxDisc_boxSwap]
  by_cases htH : Touches z₀ e d wH
  swap
  · exact Or.inr (Or.inl (h.neg.exists_side_top_of_not_touches hB.neg hregL' hrH hH.lt hwH hwHa
      hwHb (mt (hdisc wH).1 htH)))
  rcases hστ with heq | ⟨rfl, rfl⟩
  · exact absurd htL (hB.not_touches h.low.period heq hwL)
  have hregP := hregL 1 (by simp)
  have hregN := hregH 1 (by simp)
  simp only [one_mul, add_sub_cancel] at hregP hregN
  have hS : IsPushedSaddle g t₀ t₁ z₀ e d ε :=
    ⟨hB, h.low.period, hε, (min_le_left _ _).trans hε₁d, fun r hr =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans_lt (hsmall r hr),
      hregP, by
        rw [boxPush_boxSwap] at hregN
        simpa using hregN.neg⟩
  have hwH' : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 wH := hwH.congr fun y hy => by
    simpa [boxPush_boxSwap] using hwH.level y hy
  obtain ⟨P, Q, m, hP, hQ, hPQ⟩ := hS.exists_common_end hwL hwH' htL htH
  have hedge : c = e' := by
    have h' := congrArg Prod.fst hPQ
    rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
      simpa [hwLa, hwLb, hwHa, hwHb] using h'
  subst hedge
  refine Or.inr (Or.inr ⟨rfl, m, ?_⟩)
  have hnper : ∀ z, -g (z + (0, 1)) = -g z := fun z => by rw [h.low.period]
  have hrH' := hrH.add_int hnper (boxPush_add_one hnper ε (-g z₀)) m
  set wM := fun y => wH y + (0, (m : ℝ))
  have hwM : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 wM :=
    hwH'.add_int (boxPush_add_one h.low.period (-ε) (g z₀)) m
  have htM : Touches z₀ e d wM := by
    obtain ⟨y, hy, hyD⟩ := htH
    exact ⟨y, hy, by simpa [wM, boxDisc, nearest_add_int] using hyD⟩
  have hwMa : wM (-1) = (c, α' + m) := by simp [wM, hwHa]
  have hwMb : wM 1 = (c, β' + m) := by simp [wM, hwHb]
  have hab' : a' + m < b' + m := by linarith [hH.lt]
  have hsign : ∀ x y, deriv (fun θ => g (c, θ)) x < 0 →
      deriv (fun θ => -g (c, θ)) y < 0 → x = y → False := fun x y h1 h2 he => by
    rw [deriv.fun_neg, ← he] at h2
    linarith
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
  · exfalso
    rw [hwLa, hwHa] at hPQ
    exact hsign _ _ hrL.deriv_left hrH'.deriv_left (by simpa using hPQ)
  · -- the high segment comes first: the same for the opposite height
    right
    rw [hwLa, hwHb] at hPQ
    have hn := hS.neg.isBypassed h.neg hrH' (a' := a) (b' := b) (α' := α) (β' := β)
      (by
        rw [show boxPush (fun z => - -g z) z₀ (boxSwap (boxSwap e)) d ε (- -g z₀) =
          boxPush g z₀ e d ε (g z₀) by ext z; simp [boxPush, boxBump_boxSwap]]
        simpa using hrL) hab' hL.lt
      (hwM.congr fun y hy => by simp [boxPush_boxSwap, hwM.level y hy]) hwMa hwMb
      (hwL.congr fun y hy => by
        simpa [boxPush_boxSwap] using hwL.level y hy) hwLa hwLb
      ((hdisc wM).2 htM) ((hdisc wL).2 htL) (by simpa [eq_comm] using hPQ)
    exact hn
  · left
    rw [hwLb, hwHa] at hPQ
    exact hS.isBypassed h hrL hrH' hL.lt hab' hwL hwLa hwLb hwM hwMa hwMb htL htM
      (by simpa using hPQ)
  · exfalso
    rw [hwLb, hwHb] at hPQ
    have h1 := hrH'.deriv_right
    rw [deriv.fun_neg, ← show β = β' + m by simpa using hPQ] at h1
    linarith [hrL.deriv_right]

end Manifold3.SeifertIsotopy.Thin
