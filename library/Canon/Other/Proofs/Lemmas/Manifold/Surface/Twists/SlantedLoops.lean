import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TwistLoop

/-!
# Corner loops and a slanted path

A path in the strip falls steeply across the origin from the right. Shifted by the step it is met
by the corner path of the twist and by a standard corner path of small corners, and by all paths
between them, only in the middle.

## Main results

* `Canon.slantedPath_mem_Ioo`
* `Canon.exists_cornerSize`
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Canon

variable {η r : ℝ} {L : ℝ → ℝ × ℝ}

/-- Along a slanted path the first coordinate falls and the height rises, faster. -/
theorem slantedPath_strictMonoOn
    (hL : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L t ∧ (deriv L t).1 < 0 ∧
      0 < (deriv L t).1 + (deriv L t).2) :
    StrictAntiOn (fun t => (L t).1) (Icc (-η) η) ∧ StrictMonoOn (fun t => (L t).2) (Icc (-η) η) ∧
      StrictMonoOn (fun t => (L t).1 + (L t).2) (Icc (-η) η) := by
  have h₁ : ∀ t ∈ Icc (-η) η, HasDerivAt (fun t => (L t).1) (deriv L t).1 t := fun t ht =>
    (hL t ht).1.hasDerivAt.fst
  have h₂ : ∀ t ∈ Icc (-η) η, HasDerivAt (fun t => (L t).2) (deriv L t).2 t := fun t ht =>
    (hL t ht).1.hasDerivAt.snd
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt) fun t ht => ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (h₂ t ht).continuousAt.continuousWithinAt) fun t ht => ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => ((h₁ t ht).add (h₂ t ht)).continuousAt.continuousWithinAt) fun t ht => ?_⟩
  · rw [(h₁ t (interior_subset ht)).deriv]
    exact (hL t (interior_subset ht)).2.1
  · rw [(h₂ t (interior_subset ht)).deriv]
    linarith [(hL t (interior_subset ht)).2.1, (hL t (interior_subset ht)).2.2]
  · rw [HasDerivAt.deriv (f := fun t => (L t).1 + (L t).2)
      ((h₁ t (interior_subset ht)).add (h₂ t (interior_subset ht)))]
    exact (hL t (interior_subset ht)).2.2

/-- The shifted first coordinate of a slanted path stays strictly between zero and one. -/
theorem slantedPath_mem_Ioo (hr : 0 < r) (hL0 : L 0 = (0, 0))
    (hL : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L t ∧ (deriv L t).1 < 0 ∧
      0 < (deriv L t).1 + (deriv L t).2)
    {t : ℝ} (ht : t ∈ Icc (-η) η) (hsmall : |(L t).1| < 1 / 4) :
    (L t).1 + squeezedStep r (L t).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hanti, hmono, -⟩ := slantedPath_strictMonoOn hL
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  obtain ⟨p₀, p₁⟩ := squeezedStep_mem_Icc r (L t).2
  obtain ⟨s₁, s₂⟩ := abs_lt.1 hsmall
  rcases lt_trichotomy t 0 with h | h | h
  · have a := hanti ht h0 h
    have b := monotone_squeezedStep hr (hmono ht h0 h).le
    simp only [hL0, squeezedStep_zero hr] at a b
    constructor <;> linarith
  · subst h
    simp [hL0, squeezedStep_zero hr]
    norm_num
  · have a := hanti h0 ht h
    have b := monotone_squeezedStep hr (hmono h0 ht h).le
    simp only [hL0, squeezedStep_zero hr] at a b
    constructor <;> linarith

/-- For small corners the paths between the corner path of the twist and the standard one meet the
shifted slanted path only in the middle. -/
theorem exists_cornerSize (hη : 0 < η) (hr : 0 < r) (hL0 : L 0 = (0, 0))
    (hL : ∀ t ∈ Icc (-η) η, DifferentiableAt ℝ L t ∧ (deriv L t).1 < 0 ∧
      0 < (deriv L t).1 + (deriv L t).2) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ Φ : ℝ → ℝ, (∀ u, squeezedStep r (u - Φ u) = Φ u) →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-η) η, ∀ u,
        u = (L t).2 + ((L t).1 + squeezedStep r (L t).2) →
        (1 - θ) * Φ u + θ * cornerPath ε u = (L t).1 + squeezedStep r (L t).2 → t = 0 := by
  obtain ⟨hanti, hmono, hsum⟩ := slantedPath_strictMonoOn hL
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  set G : ℝ → ℝ := fun t => (L t).2 + ((L t).1 + squeezedStep r (L t).2) with hG
  have hGmono : ∀ s ∈ Icc (-η) η, ∀ t ∈ Icc (-η) η, s ≤ t → G s ≤ G t := fun s hs t ht hst => by
    have a := (hsum.le_iff_le hs ht).2 hst
    have b := monotone_squeezedStep hr ((hmono.le_iff_le hs ht).2 hst)
    simp only [hG] at *
    linarith
  have hG0 : G 0 = 1 / 2 := by simp [hG, hL0, squeezedStep_zero hr]
  have hGev : ∀ᶠ t in 𝓝 (0 : ℝ), G t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    have hc : ContinuousAt G 0 := (hL 0 h0).1.continuousAt.snd.add
      ((hL 0 h0).1.continuousAt.fst.add
        ((contDiff_squeezedStep hr).continuous.continuousAt.comp (hL 0 h0).1.continuousAt.snd))
    exact hc.eventually (isOpen_Ioo.mem_nhds (by rw [hG0]; constructor <;> norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hGev
  obtain ⟨c, hc, hcη, hcδ⟩ : ∃ c, 0 < c ∧ c ≤ η ∧ c < δ :=
    ⟨min η (δ / 2), lt_min hη (by positivity), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hcI : -c ∈ Icc (-η) η ∧ c ∈ Icc (-η) η :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hcη⟩⟩
  have a₁ := hanti hcI.1 h0 (by linarith)
  have a₂ := hanti h0 hcI.2 hc
  have b₁ := hmono hcI.1 h0 (by linarith)
  have b₂ := hmono h0 hcI.2 hc
  simp only [hL0] at a₁ a₂ b₁ b₂
  set ε₀ := min (min (L (-c)).1 (-(L (-c)).2)) (min (min (-(L c).1) (L c).2) (1 / 4)) with hε₀
  refine ⟨ε₀, by simp only [hε₀, lt_min_iff]; refine ⟨⟨a₁, ?_⟩, ⟨?_, b₂⟩, ?_⟩ <;> linarith,
    fun ε hε hεlt Φ hΦ θ hθ t ht u hu hmix => ?_⟩
  simp only [hε₀, lt_min_iff] at hεlt
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, e₅⟩ := hεlt
  have hK : (L t).1 + squeezedStep r (L t).2 = u - (L t).2 := by linarith
  -- the height of the twist path
  have hR : ∀ x y : ℝ, x + squeezedStep r x < y + squeezedStep r y → x < y := fun x y h => by
    by_contra! hle
    linarith [monotone_squeezedStep hr hle]
  have hΦsum : u - Φ u + squeezedStep r (u - Φ u) = u := by rw [hΦ]; ring
  rcases lt_trichotomy t 0 with hneg | heq | hpos
  · have hL1 := hanti ht h0 hneg
    have hL2 := hmono ht h0 hneg
    simp only [hL0] at hL1 hL2
    have h₁ : Φ u < u - (L t).2 := by
      have := hR (L t).2 (u - Φ u) (by linarith)
      linarith
    have h₂ : cornerPath ε u < u - (L t).2 := by
      rcases lt_or_ge u ε with hue | hue
      · have htc : t ≤ -c := by
          by_contra! hlt
          have := hGmono (-c) hcI.1 t ht hlt.le
          have := (hball (show dist (-c) 0 < δ by
            rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hc]; exact hcδ)).1
          simp only [hG] at *
          linarith
        have c₁ := hanti.antitoneOn ht hcI.1 htc
        have c₂ := (hmono.le_iff_le ht hcI.1).2 htc
        have p₀ := (squeezedStep_mem_Icc r (L t).2).1
        rw [cornerPath_of_le hε (by linarith)]
        refine (cornerRise_bounds hε u).2.trans_lt ?_
        rcases max_cases u 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
      · rw [cornerPath_of_ge hε hue]
        linarith [(cornerRise_bounds hε (u - 1)).1, le_max_right (u - 1) 0]
    rw [hK] at hmix
    rcases hθ.2.lt_or_eq with hθ1 | rfl
    · nlinarith [hθ.1]
    · linarith
  · exact heq
  · have hL1 := hanti h0 ht hpos
    have hL2 := hmono h0 ht hpos
    simp only [hL0] at hL1 hL2
    have h₁ : u - (L t).2 < Φ u := by
      have := hR (u - Φ u) (L t).2 (by linarith)
      linarith
    have h₂ : u - (L t).2 < cornerPath ε u := by
      rcases lt_or_ge (1 - ε) u with hue | hue
      · have htc : c ≤ t := by
          by_contra! hlt
          have := hGmono t ht c hcI.2 hlt.le
          have := (hball (show dist c 0 < δ by
            rw [Real.dist_eq, sub_zero, abs_of_pos hc]; exact hcδ)).2
          simp only [hG] at *
          linarith
        have c₁ := hanti.antitoneOn hcI.2 ht htc
        have c₂ := (hmono.le_iff_le hcI.2 ht).2 htc
        have p₁ := (squeezedStep_mem_Icc r (L t).2).2
        rw [cornerPath_of_ge hε (by linarith)]
        have := (cornerRise_bounds hε (u - 1)).2
        rcases max_cases (u - 1) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at this <;> linarith
      · rw [cornerPath_of_le hε hue]
        linarith [(cornerRise_bounds hε u).1, le_max_left u 0]
    rw [hK] at hmix
    rcases hθ.2.lt_or_eq with hθ1 | rfl
    · nlinarith [hθ.1]
    · linarith

end Canon
