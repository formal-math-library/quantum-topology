/-
Straightening the tail of an arc at a point of a line.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Jordan.ArcChain

/-!
# Straightening a tail

An arc of the plane that starts at a point `p` of a line and runs, near `p`, on one side of the
line can be made straight near `p` without moving the other side: the first piece of the arc,
up to its first exit from a small half-disc about `p`, is a crosscut of the half-disc, and a
crosscut of a convex cell may be moved onto any other one with the same end points, here a
broken line that starts along a given direction.

* `MarkedSurface.exists_first_eq_of_continuousOn`: the first parameter at which a continuous
  function on the unit interval reaches a level.
* `MarkedSurface.convexOn_halfDisc`: the convex function whose sublevel set is a half-disc.
* `MarkedSurface.exists_homeomorph_tail`: the straightening homeomorphism.
-/

open Set Topology Metric

namespace MarkedSurface

/-- **First passage.**  A function continuous on the unit interval that starts below the level
`c` and ends on or above it takes the value `c` at a first parameter, before which it stays
below `c`. -/
theorem exists_first_eq_of_continuousOn {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : f 0 < c) (h1 : c ≤ f 1) :
    ∃ s₁ ∈ Ioc (0 : ℝ) 1, f s₁ = c ∧ ∀ s ∈ Ico 0 s₁, f s < c := by
  set S : Set ℝ := Icc 0 1 ∩ f ⁻¹' Ici c with hS
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hmem : sInf S ∈ S := hSc.csInf_mem hSne hSb
  have hpos : 0 < sInf S := by
    rcases hmem.1.1.eq_or_lt with h | h
    · exact absurd hmem.2 (by rw [← h]; exact not_le.2 h0)
    · exact h
  have hlt : ∀ s ∈ Ico 0 (sInf S), f s < c := by
    intro s hs
    by_contra hcon
    exact notMem_of_lt_csInf hs.2 hSb ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.1 hcon⟩
  refine ⟨sInf S, ⟨hpos, hmem.1.2⟩, ?_, hlt⟩
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc hpos.le
    (hf.mono (Icc_subset_Icc_right hmem.1.2)) ⟨h0.le, hmem.2⟩
  rcases hs.2.eq_or_lt with h | h
  · rw [← h]; exact hsc
  · exact absurd hsc (hlt s ⟨hs.1, h⟩).ne

/-- The function whose sublevel set at `0` is the half-disc `dist z p ≤ ρ`, `ℓ p ≤ ℓ z` is
convex. -/
theorem convexOn_halfDisc (ℓ : ℂ →L[ℝ] ℝ) (p : ℂ) (ρ : ℝ) :
    ConvexOn ℝ univ fun z : ℂ => max (dist z p - ρ) (ℓ p - ℓ z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := (convexOn_dist p (convex_univ (𝕜 := ℝ))).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have h2 : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
    simp only [map_add, map_smul, smul_eq_mul]
  have hx1 := mul_le_mul_of_nonneg_left (le_max_left (dist x p - ρ) (ℓ p - ℓ x)) ha
  have hx2 := mul_le_mul_of_nonneg_left (le_max_right (dist x p - ρ) (ℓ p - ℓ x)) ha
  have hy1 := mul_le_mul_of_nonneg_left (le_max_left (dist y p - ρ) (ℓ p - ℓ y)) hb
  have hy2 := mul_le_mul_of_nonneg_left (le_max_right (dist y p - ρ) (ℓ p - ℓ y)) hb
  have hρ : ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
  have hℓ : ℓ p = a * ℓ p + b * ℓ p := by rw [← add_mul, hab, one_mul]
  refine max_le ?_ ?_
  · linarith
  · rw [h2]; linarith

/-- **Straightening a tail.**  Let the arc `t` start at the point `p` of the line `ℓ = ℓ p` and
run, near `p`, on the side `ℓ p < ℓ`.  Then a homeomorphism of the plane that moves only points
of the open half-disc `ℓ p < ℓ`, `dist z p < r`, makes `t` near `p` the ray from `p` in a given
direction `d` pointing into that side. -/
theorem exists_homeomorph_tail {t : Set ℂ} {p q d : ℂ} {r : ℝ} (ℓ : ℂ →L[ℝ] ℝ) (hr : 0 < r)
    (ht : Jordan.IsArc t p q) (hside : ∀ z ∈ t, z ≠ p → dist z p < r → ℓ p < ℓ z)
    (hd : 0 < ℓ d) :
    ∃ (Φ : ℂ ≃ₜ ℂ) (ε : ℝ), 0 < ε ∧ (∀ z, ℓ z ≤ ℓ p ∨ r ≤ dist z p → Φ z = z) ∧
      ∀ z ∈ ball p ε, z ∈ Φ '' t ↔ ∃ s : ℝ, 0 ≤ s ∧ z = p + s • d := by
  have hqp : 0 < dist q p := dist_pos.2 ht.ne.symm
  obtain ⟨γ, hγc, hγi, hγt, hγ0, hγ1⟩ := ht
  -- the radius of the half-disc
  obtain ⟨ρ, hρ, hρr, hρq⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ρ < dist q p :=
    ⟨min r (dist q p) / 2, half_pos (lt_min hr hqp),
      (half_lt_self (lt_min hr hqp)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hr hqp)).trans_le (min_le_right _ _)⟩
  -- the first point `x₁` of the arc on the circle of radius `ρ` about `p`
  obtain ⟨s₁, hs₁, hs₁ρ, hs₁lt⟩ := exists_first_eq_of_continuousOn
    (f := fun s => dist (γ s) p) (c := ρ)
    ((continuous_id.dist continuous_const).comp_continuousOn hγc)
    (by simpa [hγ0] using hρ) (by simpa [hγ1] using hρq.le)
  have hsub₁ : Icc 0 s₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs₁.2
  have hsub₂ : Icc s₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs₁.1.le
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ t := fun s hs => hγt ▸ mem_image_of_mem γ hs
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ 0 → γ s ≠ p := fun s hs hs0 h =>
    hs0 (hγi hs (left_mem_Icc.2 zero_le_one) (h.trans hγ0.symm))
  have hs₁mem : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1.le, hs₁.2⟩
  have hx₁ρ : dist (γ s₁) p = ρ := hs₁ρ
  have hx₁p : γ s₁ ≠ p := hne s₁ hs₁mem hs₁.1.ne'
  have hℓx₁ : ℓ p < ℓ (γ s₁) := hside _ (hmem s₁ hs₁mem) hx₁p (hx₁ρ.trans_lt hρr)
  -- the half-disc `A` of radius `ρ`, as a sublevel set of the convex function `g`
  set g : ℂ → ℝ := fun z => max (dist z p - ρ) (ℓ p - ℓ z) with hg
  have hgconv : ConvexOn ℝ univ g := convexOn_halfDisc ℓ p ρ
  have hgcont : Continuous g :=
    ((continuous_id.dist continuous_const).sub continuous_const).max
      (continuous_const.sub ℓ.continuous)
  -- the corner `c` of the broken line
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 fun h => by simp [h] at hd
  obtain ⟨ε₀, hε₀, hε₀ρ, hε₀ℓ⟩ :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ * ‖d‖ < ρ ∧ ε₀ * ℓ d < ℓ (γ s₁) - ℓ p := by
    refine ⟨min (ρ / (2 * ‖d‖)) ((ℓ (γ s₁) - ℓ p) / (2 * ℓ d)),
      lt_min (by positivity) (div_pos (sub_pos.2 hℓx₁) (by positivity)), ?_, ?_⟩
    · calc _ ≤ ρ / (2 * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hd0.le
        _ = ρ / 2 := by field_simp
        _ < ρ := half_lt_self hρ
    · calc _ ≤ (ℓ (γ s₁) - ℓ p) / (2 * ℓ d) * ℓ d :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = (ℓ (γ s₁) - ℓ p) / 2 := by field_simp
        _ < ℓ (γ s₁) - ℓ p := half_lt_self (sub_pos.2 hℓx₁)
  set c : ℂ := p + ε₀ • d with hc
  have hℓc : ℓ c = ℓ p + ε₀ * ℓ d := by simp only [hc, map_add, map_smul, smul_eq_mul]
  have hε₀d : 0 < ε₀ * ℓ d := mul_pos hε₀ hd
  have hgc : g c < 0 := by
    refine max_lt ?_ (by linarith)
    have : dist c p = ε₀ * ‖d‖ := by
      simp [hc, dist_eq_norm, abs_of_pos hε₀]
    linarith
  set A : Set ℂ := {z | g z ≤ 0} with hA
  have hint : interior A = {z | g z < 0} :=
    Jordan.interior_sublevel_of_convexOn hgconv hgcont hgc
  have hfr : frontier A = {z | g z = 0} :=
    Jordan.frontier_sublevel_of_convexOn hgconv hgcont hgc
  have hAconv : Convex ℝ A := by simpa using hgconv.convex_le 0
  have hAcomp : IsCompact A := by
    refine (isCompact_closedBall p ρ).of_isClosed_subset (isClosed_le hgcont continuous_const)
      fun z hz => ?_
    have : dist z p - ρ ≤ 0 := (le_max_left _ (ℓ p - ℓ z)).trans hz
    exact mem_closedBall.2 (by linarith)
  have hgp : g p = 0 := by simp [hg, hρ.le]
  have hgx₁ : g (γ s₁) = 0 := by simp [hg, hx₁ρ, hℓx₁.le]
  -- the first piece of the arc is a crosscut of the half-disc
  have ht₁ : Jordan.IsArc (γ '' Icc 0 s₁) p (γ s₁) := by
    have := Jordan.IsArc.of_Icc hs₁.1 (hγc.mono hsub₁) (hγi.mono hsub₁)
    rwa [hγ0] at this
  have ht₁A : γ '' Icc 0 s₁ ⊆ interior A ∪ {p, γ s₁} := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · exact Or.inr (Or.inl (by rw [← h0, hγ0]))
    rcases hs.2.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inr (by rw [h1]; rfl))
    left
    rw [hint]
    have hsρ := hs₁lt s ⟨hs.1, h1⟩
    have := hside (γ s) (hmem s (hsub₁ hs)) (hne s (hsub₁ hs) h0.ne') (hsρ.trans hρr)
    change max (dist (γ s) p - ρ) (ℓ p - ℓ (γ s)) < 0
    exact max_lt (by linarith) (by linarith)
  -- the broken line from `p` over `c` to `x₁`
  have hpc : p ≠ c := fun h => by rw [← h] at hℓc; linarith
  have hcx₁ : c ≠ γ s₁ := fun h => by rw [h] at hℓc; linarith
  have hL₁ := Jordan.isArc_segment hpc
  have hL₂ := Jordan.isArc_segment hcx₁
  have hseg₁ : ∀ a b : ℝ, a + b = 1 → a • p + b • c = p + (b * ε₀) • d := fun a b hab => by
    rw [hc, smul_add, ← add_assoc, ← add_smul, hab, one_smul, mul_smul]
  have hℓseg₂ : ∀ a b : ℝ, a + b = 1 →
      ℓ (a • c + b • γ s₁) = ℓ c + b * (ℓ (γ s₁) - ℓ c) := fun a b hab => by
    simp only [map_add, map_smul, smul_eq_mul]
    rw [← eq_sub_iff_add_eq] at hab
    rw [hab]; ring
  have hL₁₂ : segment ℝ p c ∩ segment ℝ c (γ s₁) = {c} := by
    apply Subset.antisymm
    · rintro z ⟨⟨a, b, ha, hb, hab, hz⟩, ⟨a', b', ha', hb', hab', rfl⟩⟩
      have h1 : ℓ (a' • c + b' • γ s₁) = ℓ p + b * ε₀ * ℓ d := by
        rw [← hz, hseg₁ a b hab]; simp only [map_add, map_smul, smul_eq_mul]
      rw [hℓseg₂ a' b' hab'] at h1
      have hb1 : b ≤ 1 := by linarith
      have hb'0 : b' = 0 := by
        by_contra hne'
        have hb'pos : 0 < b' := lt_of_le_of_ne hb' (Ne.symm hne')
        have := mul_pos hb'pos (sub_pos.2 (show ℓ c < ℓ (γ s₁) by linarith))
        nlinarith [mul_le_mul_of_nonneg_right hb1 hε₀d.le]
      have ha'1 : a' = 1 := by linarith
      rw [hb'0, ha'1]; simp
    · rintro _ rfl
      exact ⟨right_mem_segment ℝ p c, left_mem_segment ℝ c (γ s₁)⟩
  have hL' : Jordan.IsArc (segment ℝ p c ∪ segment ℝ c (γ s₁)) p (γ s₁) :=
    hL₁.union hL₂ hL₁₂
  have hL'A : segment ℝ p c ∪ segment ℝ c (γ s₁) ⊆ interior A ∪ {p, γ s₁} := by
    rintro z (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · rw [hseg₁ a b hab]
      rcases hb.eq_or_lt with h0 | h0
      · exact Or.inr (Or.inl (by rw [← h0]; simp))
      left
      rw [hint]
      have hb1 : b ≤ 1 := by linarith
      have h1 : dist (p + (b * ε₀) • d) p = b * (ε₀ * ‖d‖) := by
        simp [dist_eq_norm, abs_of_pos hε₀, abs_of_pos h0, mul_assoc]
      have h2 : ℓ (p + (b * ε₀) • d) = ℓ p + b * (ε₀ * ℓ d) := by
        simp only [map_add, map_smul, smul_eq_mul, mul_assoc]
      change max (dist (p + (b * ε₀) • d) p - ρ) (ℓ p - ℓ (p + (b * ε₀) • d)) < 0
      refine max_lt ?_ ?_
      · rw [h1]
        nlinarith [mul_le_mul_of_nonneg_right hb1 (mul_pos hε₀ hd0).le]
      · rw [h2]
        nlinarith [mul_pos h0 hε₀d]
    · rcases ha.eq_or_lt with h0 | h0
      · refine Or.inr (Or.inr ?_)
        have hb1 : b = 1 := by linarith
        rw [← h0, hb1]; simp
      left
      rw [hint]
      have := hgconv.2 (mem_univ c) (mem_univ (γ s₁)) ha hb hab
      rw [hgx₁, smul_zero, add_zero, smul_eq_mul] at this
      exact this.trans_lt (mul_neg_of_pos_of_neg h0 hgc)
  have hpfr : p ∈ frontier A := by rw [hfr]; exact hgp
  have hxfr : γ s₁ ∈ frontier A := by rw [hfr]; exact hgx₁
  obtain ⟨Φ, hΦfix, hΦimg⟩ := Jordan.exists_homeomorph_crosscut_of_convex hAconv hAcomp ht₁ hL'
    hpfr hxfr ht₁A hL'A
  have hΦp : Φ p = p := hΦfix p (by rw [hint]; simp [hgp])
  -- the rest of the arc and the second segment stay away from `p`
  have ht₂ : IsClosed (Φ '' (γ '' Icc s₁ 1)) :=
    ((isCompact_Icc.image_of_continuousOn (hγc.mono hsub₂)).image Φ.continuous).isClosed
  have hpt₂ : p ∉ Φ '' (γ '' Icc s₁ 1) := by
    rintro ⟨_, ⟨s, hs, rfl⟩, hsp⟩
    exact hne s (hsub₂ hs) (hs₁.1.trans_le hs.1).ne' (Φ.injective (hsp.trans hΦp.symm))
  obtain ⟨ε₁, hε₁, hε₁t⟩ := Metric.mem_nhds_iff.1 (ht₂.isOpen_compl.mem_nhds hpt₂)
  have hpL₂ : p ∉ segment ℝ c (γ s₁) := by
    rintro ⟨a, b, ha, hb, hab, hz⟩
    have h1 := hℓseg₂ a b hab
    rw [hz] at h1
    nlinarith [mul_nonneg hb (sub_pos.2 (show ℓ c < ℓ (γ s₁) by linarith)).le]
  obtain ⟨ε₂, hε₂, hε₂L⟩ := Metric.mem_nhds_iff.1 (hL₂.isClosed.isOpen_compl.mem_nhds hpL₂)
  have htu : t = γ '' Icc 0 s₁ ∪ γ '' Icc s₁ 1 := by
    rw [← image_union, Icc_union_Icc_eq_Icc hs₁.1.le hs₁.2, hγt]
  refine ⟨Φ, min (min ε₁ ε₂) (ε₀ * ‖d‖), lt_min (lt_min hε₁ hε₂) (mul_pos hε₀ hd0), ?_, ?_⟩
  · intro z hz
    apply hΦfix
    rw [hint]
    change ¬ max (dist z p - ρ) (ℓ p - ℓ z) < 0
    refine not_lt.2 ?_
    rcases hz with hz | hz
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  · intro z hz
    rw [mem_ball] at hz
    have hz₁ : dist z p < ε₁ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hz₂ : dist z p < ε₂ := hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hz₀ : dist z p < ε₀ * ‖d‖ := hz.trans_le (min_le_right _ _)
    rw [htu, image_union, hΦimg]
    constructor
    · rintro ((⟨a, b, ha, hb, hab, rfl⟩ | hz') | hz')
      · exact ⟨b * ε₀, mul_nonneg hb hε₀.le, hseg₁ a b hab⟩
      · exact absurd hz' (hε₂L (mem_ball.2 hz₂))
      · exact absurd hz' (hε₁t (mem_ball.2 hz₁))
    · rintro ⟨s, hs, rfl⟩
      have hsε : s < ε₀ := by
        have : dist (p + s • d) p = s * ‖d‖ := by
          simp [dist_eq_norm, abs_of_nonneg hs]
        rw [this] at hz₀
        exact lt_of_mul_lt_mul_right hz₀ hd0.le
      refine Or.inl (Or.inl ⟨1 - s / ε₀, s / ε₀, ?_, div_nonneg hs hε₀.le, by ring, ?_⟩)
      · rw [sub_nonneg, div_le_one hε₀]; exact hsε.le
      · rw [hseg₁ _ _ (by ring), div_mul_cancel₀ _ hε₀.ne']

end MarkedSurface
