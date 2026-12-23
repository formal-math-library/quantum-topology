/-
The first level at which an annulus meets the upper side in a null circle.
-/
import Canon.Lemmas.Jordan.AnnulusFilling

/-!
# The sweep of an annulus

An annulus meets the levels of a height in finitely many circles, and nearby levels can be
compared by a relation, which in the applications says that their circles have disjoint
projections. If a circle null below and a circle null above are never so related, the annulus has
at the bottom no circle null above, at the top none null below, and cannot be pushed below a
level keeping an arc across, then on some level a circle about the hole is homotopic to the inner
rim below that level. The level is either related to one with a circle null above or the top one.

## Main results

* `Manifold3.SeifertIsotopy.exists_unlabelled_labelled`: two related values at the first change.
* `Manifold3.SeifertIsotopy.exists_core_below_null`: the circle about the hole.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A predicate false at the left end and true at the right end changes at two related points. -/
theorem exists_unlabelled_labelled {R : Set ℝ} {t₀ t₁ : ℝ} {T : ℝ → Prop} {P : ℝ → ℝ → Prop}
    (hdense : ∀ u v, t₀ ≤ u → u < v → v ≤ t₁ → (R ∩ Ioo u v).Nonempty)
    (ht₀ : t₀ ∈ R) (ht₁ : t₁ ∈ R) (h01 : t₀ < t₁)
    (hnear : ∀ s ∈ Icc t₀ t₁, ∃ δ > 0, ∀ t ∈ R, ∀ t' ∈ R, |t - s| < δ → |t' - s| < δ → P t t')
    (h₀ : ¬T t₀) (h₁ : T t₁) :
    ∃ t t', t ∈ R ∧ t' ∈ R ∧ t ∈ Icc t₀ t₁ ∧ t' ∈ Icc t₀ t₁ ∧ P t t' ∧ ¬T t ∧ T t' := by
  set B := {t ∈ R ∩ Icc t₀ t₁ | T t}
  have hB : B.Nonempty := ⟨t₁, ⟨ht₁, right_mem_Icc.2 h01.le⟩, h₁⟩
  have hbdd : BddBelow B := ⟨t₀, fun t ht => ht.1.2.1⟩
  set s := sInf B
  have hs : s ∈ Icc t₀ t₁ :=
    ⟨le_csInf hB fun t ht => ht.1.2.1, csInf_le hbdd ⟨⟨ht₁, right_mem_Icc.2 h01.le⟩, h₁⟩⟩
  obtain ⟨δ, hδ, hP⟩ := hnear s hs
  obtain ⟨t', ⟨⟨ht'R, ht'I⟩, hT'⟩, ht'⟩ :=
    exists_lt_of_csInf_lt hB (lt_add_of_pos_right s hδ)
  have ht's : |t' - s| < δ := by
    rw [abs_of_nonneg (sub_nonneg.2 (csInf_le hbdd ⟨⟨ht'R, ht'I⟩, hT'⟩))]
    linarith
  rcases eq_or_lt_of_le hs.1 with hst | hst
  · exact ⟨t₀, t', ht₀, ht'R, left_mem_Icc.2 h01.le, ht'I,
      hP t₀ ht₀ t' ht'R (by rwa [← hst, sub_self, abs_zero]) ht's, h₀, hT'⟩
  · obtain ⟨t, htR, ht⟩ := hdense (max t₀ (s - δ)) s (le_max_left _ _)
      (max_lt hst (sub_lt_self s hδ)) hs.2
    have htI : t ∈ Icc t₀ t₁ := ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans hs.2⟩
    refine ⟨t, t', htR, ht'R, htI, ht'I, hP t htR t' ht'R ?_ ht's,
      fun hT => ht.2.not_ge (csInf_le hbdd ⟨⟨htR, htI⟩, hT⟩), hT'⟩
    rw [abs_of_neg (sub_neg.2 ht.2)]
    linarith [le_max_right t₀ (s - δ), ht.1]

variable {M : Type*} [TopologicalSpace M]

/-- **The circle about the hole below the first null circle.** The circles of the level `t` are
`𝒞 t`; `lo t`, `hi t` and `S t` are the two sides and the level. -/
theorem exists_core_below_null {a : ℂ → M} {g : ℂ → ℝ} {R : Set ℝ} {t₀ t₁ : ℝ}
    {𝒞 : ℝ → Set (Set ℂ)} {S lo hi : ℝ → Set M} {P : ℝ → ℝ → Prop}
    (ha : ContinuousOn a (closedBall 0 2 \ ball 0 1))
    (hg : ContinuousOn g (closedBall 0 2 \ ball 0 1))
    (hdense : ∀ u v, t₀ ≤ u → u < v → v ≤ t₁ → (R ∩ Ioo u v).Nonempty)
    (ht₀ : t₀ ∈ R) (ht₁ : t₁ ∈ R) (h01 : t₀ < t₁)
    (hfin : ∀ t ∈ R, (𝒞 t).Finite) (hC : ∀ t ∈ R, ∀ C ∈ 𝒞 t, Jordan.IsJordanCurve C)
    (hd : ∀ t ∈ R, (𝒞 t).PairwiseDisjoint id)
    (hin : ∀ t ∈ R, ∀ C ∈ 𝒞 t, C ⊆ ball 0 2 \ closedBall 0 1)
    (hlev : ∀ t ∈ R, ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1, g z = t → z ∈ ⋃₀ 𝒞 t)
    (hgC : ∀ t ∈ R, ∀ C ∈ 𝒞 t, ∀ z ∈ C, g z = t)
    (hrims : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, g z < t₀)
    (hlo : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 2 \ ball 0 1, g z ≤ t → a z ∈ lo t)
    (hhi : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 2 \ ball 0 1, t ≤ g z → a z ∈ hi t)
    (hSlo : ∀ t, S t ⊆ lo t) (hShi : ∀ t, S t ⊆ hi t)
    (hnear : ∀ s ∈ Icc t₀ t₁, ∃ δ > 0, ∀ t ∈ R, ∀ t' ∈ R, |t - s| < δ → |t' - s| < δ → P t t')
    (hirr : ∀ t ∈ R, ∀ t' ∈ R, P t t' → ∀ C ∈ 𝒞 t, ∀ C' ∈ 𝒞 t',
      ¬Jordan.HasFilling a C (S t) → Jordan.HasFilling a C (lo t) →
      ¬Jordan.HasFilling a C' (S t') → Jordan.HasFilling a C' (hi t') → False)
    (hbot : ∀ C ∈ 𝒞 t₀, ¬Jordan.HasFilling a C (S t₀) → ¬Jordan.HasFilling a C (hi t₀))
    (htop : ∀ C ∈ 𝒞 t₁, ¬Jordan.HasFilling a C (S t₁) → ¬Jordan.HasFilling a C (lo t₁))
    (hspan : ∀ t ∈ R, ∀ F : ℂ → M, ContinuousOn F (closedBall 0 2 \ ball 0 1) →
      MapsTo F (closedBall 0 2 \ ball 0 1) (lo t) → EqOn F a (sphere 0 1 ∪ sphere 0 2) →
        ∀ p : Path (1 : ℂ) 2, (∀ r, p r ∈ closedBall (0 : ℂ) 2 \ ball 0 1) →
          ¬EqOn F a (range p)) :
    ∃ t ∈ R, t ∈ Icc t₀ t₁ ∧
      ∃ γ ∈ 𝒞 t, closedBall (0 : ℂ) 1 ⊆ Jordan.inside γ ∧
        (∃ F : ℂ → M, ContinuousOn F (Jordan.cell γ \ ball 0 1) ∧
          MapsTo F (Jordan.cell γ \ ball 0 1) (lo t) ∧ EqOn F a (sphere 0 1 ∪ γ)) ∧
        (t = t₁ ∨ ∃ t' ∈ R, t' ∈ Icc t₀ t₁ ∧ P t t' ∧
          ∃ b ∈ 𝒞 t', ¬Jordan.HasFilling a b (S t') ∧ Jordan.HasFilling a b (hi t')) := by
  let T := fun t => ∃ C ∈ 𝒞 t, ¬Jordan.HasFilling a C (S t) ∧ Jordan.HasFilling a C (hi t)
  obtain ⟨t, htR, htI, hT, hlow, hcase⟩ : ∃ t ∈ R, t ∈ Icc t₀ t₁ ∧ ¬T t ∧
      (∀ C ∈ 𝒞 t, ¬Jordan.HasFilling a C (S t) → ¬Jordan.HasFilling a C (lo t)) ∧
      (t = t₁ ∨ ∃ t' ∈ R, t' ∈ Icc t₀ t₁ ∧ P t t' ∧
        ∃ b ∈ 𝒞 t', ¬Jordan.HasFilling a b (S t') ∧ Jordan.HasFilling a b (hi t')) := by
    by_cases h₁ : T t₁
    · obtain ⟨t, t', htR, ht'R, htI, ht'I, hP, hT, hT'⟩ := exists_unlabelled_labelled (T := T)
        hdense ht₀ ht₁ h01 hnear (fun ⟨C, hC₀, h1, h2⟩ => hbot C hC₀ h1 h2) h₁
      obtain ⟨b, hb, hbS, hbhi⟩ := hT'
      exact ⟨t, htR, htI, hT, fun C hC h1 h2 => hirr t htR t' ht'R hP C hC b hb h1 h2 hbS hbhi,
        Or.inr ⟨t', ht'R, ht'I, hP, b, hb, hbS, hbhi⟩⟩
    · exact ⟨t₁, ht₁, right_mem_Icc.2 h01.le, h₁, htop, Or.inl rfl⟩
  have hfill : ∀ C ∈ 𝒞 t, (0 : ℂ) ∉ Jordan.inside C → Jordan.HasFilling a C (S t) := by
    intro C hCt h0
    by_contra hno
    have hcell : Jordan.cell C ⊆ closedBall 0 2 \ ball 0 1 := by
      obtain ⟨x, hx⟩ := (hC t htR C hCt).nonempty
      have h2 := (Jordan.isJordanCurve_sphere two_pos).cell_subset_inside_of_mem (hC t htR C hCt)
        (disjoint_left.2 fun z hz hzS => by
          have := (hin t htR C hCt hz).1
          rw [mem_ball] at this
          rw [mem_sphere] at hzS
          exact this.ne hzS) hx
        (by rw [Jordan.cell_sphere two_pos]; exact ball_subset_closedBall (hin t htR C hCt hx).1)
      rw [Jordan.inside_sphere two_pos] at h2
      refine fun z hz => ⟨ball_subset_closedBall (h2 hz), fun hzB => ?_⟩
      rcases Jordan.IsJordanCurve.closedBall_subset_or_disjoint zero_le_one
          (C := C) (disjoint_left.2 fun w hw => (hin t htR C hCt hw).2) with h | h
      exacts [h0 (h (mem_closedBall_self zero_le_one)), h.le_bot ⟨hz, ball_subset_closedBall hzB⟩]
    obtain ⟨C', hC', hsub, hC'S, hl | hh⟩ := Jordan.exists_hasFilling_side (ha.mono hcell)
      (hg.mono hcell) (hfin t htR) (hC t htR) (hd t htR) hCt
      (fun z hz hzt => hlev t htR z
        ⟨mem_ball.2 <| (mem_closedBall.1 (hcell hz).1).lt_of_ne fun e => by
          have := hrims z (Or.inr (mem_sphere.2 e)); linarith [htI.1],
         fun h => (hcell hz).2 (mem_ball.2 <| (mem_closedBall.1 h).lt_of_ne fun e => by
          have := hrims z (Or.inl (mem_sphere.2 e)); linarith [htI.1])⟩ hzt)
      (hgC t htR) (fun z hz h => hlo t z (hcell hz) h) (fun z hz h => hhi t z (hcell hz) h)
      (hSlo t) (hShi t) hno
    · exact hlow C' hC' hC'S hl
    · exact hT ⟨C', hC', hC'S, hh⟩
  obtain ⟨J, hJ, F, hF, hFlo, hFa, harc⟩ := Jordan.exists_annulus_filling ha hg (hfin t htR) (hC t htR)
    (hd t htR) (hin t htR) (hlev t htR) (hgC t htR)
    (fun z hz => (hrims z (Or.inl hz)).trans_le htI.1)
    (fun z hz => ((hrims z (Or.inr hz)).trans_le htI.1).le) (hlo t) (hSlo t) hfill
  rcases hJ with rfl | ⟨hJt, hJin⟩
  · rw [Jordan.cell_sphere two_pos] at hF hFlo
    obtain ⟨p, hp, hpa⟩ := harc rfl
    exact absurd hpa (hspan t htR F hF hFlo hFa p hp)
  · exact ⟨t, htR, htI, J, hJt, hJin, ⟨F, hF, hFlo, hFa⟩, hcase⟩

end Manifold3.SeifertIsotopy
