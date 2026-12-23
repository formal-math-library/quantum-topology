/-
The curves of the family that straightens the zigzag of a cap and a cup do not meet (Cooke,
Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.ZigzagProfile

/-!
# The ribbons of a straightening zigzag do not meet

At every time of the straightening of the zigzag of a cap and a cup, the curves of the ribbons
over points that are separated by the pushes of the cap and of the cup are pairwise disjoint,
and each of them is injective.

## Main results

* `RibbonGraphB.zigCurve_injective`: two points of curves of the family at the same time are
  equal only when they are the same point of the same curve.
-/

open Set

noncomputable section

namespace RibbonGraphB

/-! ### Convex combinations -/

/-- A convex combination of two increasing pairs increases. -/
theorem combo_lt_combo {w a a' b b' : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (ha : a < a') (hb : b < b') :
    (1 - w) * a + w * b < (1 - w) * a' + w * b' := by
  rcases le_total w (1 / 2) with h | h
  · have h1 : 0 < (1 - w) * (a' - a) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ w * (b' - b) := mul_nonneg hw.1 (by linarith)
    linarith
  · have h1 : 0 ≤ (1 - w) * (a' - a) := mul_nonneg (by linarith [hw.2]) (by linarith)
    have h2 : 0 < w * (b' - b) := mul_pos (by linarith) (by linarith)
    linarith

/-! ### The heights near the two ends -/

/-- At every time of the straightening, a ribbon is, near its bottom end, below all its later
points. -/
theorem zigLift_lt_of_lt_eighth {u τ τ' : ℝ} (h : τ < τ') (hr : zigParam τ < 1 / 8) :
    zigLift u τ < zigLift u τ' := by
  have hτ : τ ≤ 1 / 3 := by
    by_contra hcon
    have h1 := strictMono_zigParam (not_le.1 hcon)
    rw [zigParam_of_le le_rfl] at h1
    linarith
  have h2 : zigHeight (zigParam τ) = τ := by
    rw [zigHeight_of_le (by linarith), zigParam_of_le hτ]
    ring
  have h3 : τ < zigHeight (zigParam τ') := by
    have h4 := lt_zigHeight hr (strictMono_zigParam h)
    rw [zigParam_of_le hτ] at h4
    linarith
  rw [zigLift, zigLift, h2]
  exact combo_lt_combo (zigStep_mem_Icc _ _) h h3

/-- At every time of the straightening, a ribbon is, near its top end, above all its earlier
points. -/
theorem zigLift_lt_of_gt {u τ τ' : ℝ} (h : τ < τ') (hr : 7 / 8 < zigParam τ') :
    zigLift u τ < zigLift u τ' := by
  have hτ : 2 / 3 ≤ τ' := by
    by_contra hcon
    have h1 := strictMono_zigParam (not_le.1 hcon)
    rw [zigParam_of_ge le_rfl] at h1
    linarith
  have h2 : zigHeight (zigParam τ') = τ' := by
    rw [zigHeight_of_ge (by linarith), zigParam_of_ge hτ]
    ring
  have h3 : zigHeight (zigParam τ) < τ' := by
    have h4 := zigHeight_lt hr (strictMono_zigParam h)
    rw [zigParam_of_ge hτ] at h4
    linarith
  rw [zigLift, zigLift, h2]
  exact combo_lt_combo (zigStep_mem_Icc _ _) h h3

/-! ### A ribbon of the family does not meet itself -/

/-- While the zigzag is folded in height, a tilted ribbon does not meet itself: two distinct
parameters give different heights or different sideways positions. -/
theorem zigzag_fold_injective {w τ τ' : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hT : (1 - w) * τ + w * zigHeight (zigParam τ) =
      (1 - w) * τ' + w * zigHeight (zigParam τ'))
    (hG : zigTilt (zigParam τ) = zigTilt (zigParam τ')) : τ = τ' := by
  have key : ∀ {σ σ' : ℝ}, σ < σ' → zigTilt (zigParam σ) = zigTilt (zigParam σ') →
      (1 - w) * σ + w * zigHeight (zigParam σ) < (1 - w) * σ' + w * zigHeight (zigParam σ') := by
    intro σ σ' h hG
    have hr := strictMono_zigParam h
    have hcase : zigParam σ' ≤ 1 / 4 ∨ 3 / 4 ≤ zigParam σ := by
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      have h1 : zigTilt (min (zigParam σ') (3 / 4)) < zigTilt (max (zigParam σ) (1 / 4)) :=
        zigTilt_lt (max_lt (lt_min hr hcon.2) (lt_min hcon.1 (by norm_num))) (le_max_right _ _)
          (min_le_right _ _)
      have h2 := antitone_zigTilt (le_max_left (zigParam σ) (1 / 4))
      have h3 := antitone_zigTilt (min_le_left (zigParam σ') (3 / 4))
      linarith
    rcases hcase with h1 | h1
    · exact combo_lt_combo hw h (zigHeight_lt_of_le hr (by linarith))
    · exact combo_lt_combo hw h (zigHeight_lt_of_ge hr (by linarith))
  rcases lt_trichotomy τ τ' with h | h | h
  · exact absurd hT (key h hG).ne
  · exact h
  · exact absurd hT (key h hG.symm).ne'

/-- While the fold of the zigzag is squeezed into its two arcs, a ribbon does not meet itself:
two distinct parameters give different heights or different sideways positions. -/
theorem zigzag_squeeze_injective {w r r' : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hT : zigHeight r = zigHeight r')
    (hG : (1 - w) * zigTilt r + w * zigSlide r = (1 - w) * zigTilt r' + w * zigSlide r') :
    r = r' := by
  have key : ∀ {a b : ℝ}, a < b → zigHeight a = zigHeight b →
      (1 - w) * zigTilt b + w * zigSlide b < (1 - w) * zigTilt a + w * zigSlide a := by
    intro a b h hT
    have hanti := antitone_zigTilt
    rcases le_or_gt b (3 / 8) with h1 | h1
    · exact absurd hT (zigHeight_lt_of_le h h1).ne
    rcases le_or_gt (5 / 8) a with h2 | h2
    · exact absurd hT (zigHeight_lt_of_ge h h2).ne
    rcases lt_or_ge a (3 / 8) with h3 | h3
    · -- the first parameter is before the first turn, the second one after it
      have hs : zigSlide b < zigSlide a :=
        (zigSlide_lt_half h1).trans_le (half_le_zigSlide h3.le)
      have ht : zigTilt b < zigTilt a := by
        have e1 := hanti h3.le
        have e2 : zigTilt (min b (3 / 4)) < zigTilt (3 / 8) :=
          zigTilt_lt (lt_min h1 (by norm_num)) (by norm_num) (min_le_right _ _)
        have e3 := hanti (min_le_left b (3 / 4))
        linarith
      exact combo_lt_combo hw ht hs
    · rcases le_or_gt b (5 / 8) with h4 | h4
      · exact absurd hT (zigHeight_gt_of_mem h h3 h4).ne'
      · -- the first parameter is before the second turn, the second one after it
        have hs : zigSlide b < zigSlide a :=
          (zigSlide_le_sixth h4.le).trans_lt (sixth_lt_zigSlide h2)
        have ht : zigTilt b < zigTilt a := by
          have e1 := hanti h4.le
          have e2 : zigTilt (5 / 8) < zigTilt a :=
            zigTilt_lt h2 (by linarith) (by norm_num)
          linarith
        exact combo_lt_combo hw ht hs
  rcases lt_trichotomy r r' with h | h | h
  · exact absurd hG (key h hT).ne'
  · exact h
  · exact absurd hG (key h hT.symm).ne

/-! ### Two ribbons of the zigzag do not meet while their pushes are confined -/

/-- The height of a ribbon of the zigzag where it has crossed in its first arc. -/
theorem zigHeight_five_twelfths : zigHeight (5 / 12) = 2 / 3 := by
  rw [zigHeight_cap le_rfl, arcHeight_of_le (by norm_num)]
  norm_num

/-- The height of a ribbon of the zigzag where it starts to cross in its second arc. -/
theorem zigHeight_seven_twelfths : zigHeight (7 / 12) = 1 / 3 := by
  rw [zigHeight_cup le_rfl, arcHeight_of_ge (by norm_num)]
  norm_num

/-- While the pushes of the ribbons of the zigzag are confined to their arcs, the ribbons over
two points that the pushes separate do not meet, and a ribbon does not meet itself: if two
points of the ribbons have the same height, sideways positions that differ by the difference of
the second coordinates of the points, and the same pushed first coordinate, the parameters are
equal. -/
theorem zigzag_confine_injective {c c' w : ℝ} {p q : ℝ × ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ w ∈ Icc (0 : ℝ) 1,
      p.1 + (c + w * (c' - c)) * p.2 = q.1 + (c + w * (c' - c)) * q.2 → p = q)
    {r r' : ℝ} (hT : zigHeight r = zigHeight r')
    (hS1 : zigSlide r - zigSlide r' < 1 / 3) (hS2 : zigSlide r' - zigSlide r < 1 / 3)
    (hS : p = q → zigSlide r = zigSlide r')
    (hX : p.1 + p.2 * ((1 - w) * c + w * (c' * arcBump (4 * r - 1) + c * arcBump (4 * r - 2))) =
      q.1 + q.2 * ((1 - w) * c + w * (c' * arcBump (4 * r' - 1) + c * arcBump (4 * r' - 2)))) :
    r = r' := by
  have key : ∀ {p q : ℝ × ℝ} {r r' : ℝ}, (∀ w ∈ Icc (0 : ℝ) 1,
      p.1 + (c + w * (c' - c)) * p.2 = q.1 + (c + w * (c' - c)) * q.2 → p = q) →
      zigHeight r = zigHeight r' → zigSlide r - zigSlide r' < 1 / 3 →
      (p = q → zigSlide r = zigSlide r') →
      p.1 + p.2 * ((1 - w) * c + w * (c' * arcBump (4 * r - 1) + c * arcBump (4 * r - 2))) =
        q.1 + q.2 * ((1 - w) * c + w * (c' * arcBump (4 * r' - 1) + c * arcBump (4 * r' - 2))) →
      r < r' → False := by
    intro p q r r' hsep hT hS1 hS hX h
    rcases le_or_gt r' (3 / 8) with h1 | h1
    · exact (zigHeight_lt_of_le h h1).ne hT
    rcases le_or_gt (5 / 8) r with h2 | h2
    · exact (zigHeight_lt_of_ge h h2).ne hT
    rcases lt_or_ge r (3 / 8) with h3 | h3
    · rcases le_or_gt r' (5 / 8) with h4 | h4
      · -- the first parameter is before the first turn, the second one between the turns
        rcases lt_or_ge r (1 / 3) with h5 | h5
        · rcases le_or_gt r' (5 / 12) with h6 | h6
          · have e1 : zigHeight r = 2 * r := zigHeight_of_le h5.le
            have e2 : 2 / 3 ≤ zigHeight r' := by
              rcases h6.eq_or_lt with e | e
              · rw [e, zigHeight_five_twelfths]
              · have := zigHeight_gt_of_mem e h1.le (by norm_num)
                rw [zigHeight_five_twelfths] at this
                exact this.le
            linarith
          · have e1 : zigSlide r = 2 / 3 := zigSlide_of_le h5.le
            have e2 := antitone_zigSlide h6.le
            rw [zigSlide_of_mem ⟨le_rfl, by norm_num⟩] at e2
            linarith
        · rcases le_or_gt r' (5 / 12) with h6 | h6
          · have b1 : arcBump (4 * r - 1) = 1 := arcBump_of_mem ⟨by linarith, by linarith⟩
            have b2 : arcBump (4 * r - 2) = 0 := arcBump_of_le (by linarith)
            have b3 : arcBump (4 * r' - 1) = 1 := arcBump_of_mem ⟨by linarith, by linarith⟩
            have b4 : arcBump (4 * r' - 2) = 0 := arcBump_of_le (by linarith)
            rw [b1, b2, b3, b4] at hX
            have e := hS (hsep w hw (by linear_combination hX))
            linarith [half_le_zigSlide h3.le, zigSlide_lt_half h1]
          · have e1 : 2 / 3 ≤ zigHeight r := by
              rcases h5.eq_or_lt with e | e
              · rw [← e, zigHeight_of_le le_rfl]
                norm_num
              · have := zigHeight_lt_of_le e h3.le
                rw [zigHeight_of_le le_rfl] at this
                linarith
            have e2 := zigHeight_gt_of_mem h6 (by norm_num) h4
            rw [zigHeight_five_twelfths] at e2
            linarith
      · -- the first parameter is before the first turn, the second one after the second turn
        linarith [half_le_zigSlide h3.le, zigSlide_le_sixth h4.le]
    · rcases le_or_gt r' (5 / 8) with h4 | h4
      · exact (zigHeight_gt_of_mem h h3 h4).ne' hT
      · -- the first parameter is between the turns, the second one after the second turn
        rcases le_or_gt r' (2 / 3) with h5 | h5
        · rcases lt_or_ge r (7 / 12) with h6 | h6
          · have e1 : zigHeight r' ≤ 1 / 3 := by
              rcases h5.eq_or_lt with e | e
              · rw [e, zigHeight_of_ge le_rfl]
                norm_num
              · have := zigHeight_lt_of_ge e h4.le
                rw [zigHeight_of_ge le_rfl] at this
                linarith
            have e2 := zigHeight_gt_of_mem h6 h3 (by norm_num)
            rw [zigHeight_seven_twelfths] at e2
            linarith
          · have b1 : arcBump (4 * r - 1) = 0 := arcBump_of_ge (by linarith)
            have b2 : arcBump (4 * r - 2) = 1 := arcBump_of_mem ⟨by linarith, by linarith⟩
            have b3 : arcBump (4 * r' - 1) = 0 := arcBump_of_ge (by linarith)
            have b4 : arcBump (4 * r' - 2) = 1 := arcBump_of_mem ⟨by linarith, by linarith⟩
            rw [b1, b2, b3, b4] at hX
            have e := hS (hsep 0 ⟨le_rfl, zero_le_one⟩ (by linear_combination hX))
            linarith [sixth_lt_zigSlide h2, zigSlide_le_sixth h4.le]
        · rcases lt_or_ge r (7 / 12) with h6 | h6
          · have e1 : zigSlide r' = 0 := zigSlide_of_ge h5.le
            have e2 := antitone_zigSlide h6.le
            rw [zigSlide_of_mem ⟨by norm_num, le_rfl⟩] at e2
            linarith
          · have e1 : zigHeight r' = 2 * r' - 1 := zigHeight_of_ge h5.le
            have e2 : zigHeight r ≤ 1 / 3 := by
              rcases h6.eq_or_lt with e | e
              · rw [← e, zigHeight_seven_twelfths]
              · have := zigHeight_gt_of_mem e (by norm_num) h2.le
                rw [zigHeight_seven_twelfths] at this
                exact this.le
            linarith
  rcases lt_trichotomy r r' with h | h | h
  · exact (key hsep hT hS1 hS hX h).elim
  · exact h
  · exact (key (fun w hw e => (hsep w hw e.symm).symm) hT.symm hS2 (fun e => (hS e.symm).symm)
      hX.symm h).elim

/-! ### The ribbons of the family do not meet -/

/-- At every time of the straightening of the zigzag, the curves of the ribbons over two points
that are separated by all the pushes between that of the cap and that of the cup do not meet,
and each of them is injective: two points of the curves are equal only when the points of the
square and the parameters are equal. -/
theorem zigCurve_injective (mir : Bool) {c c' : ℝ} {p q : ℝ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1)
    (hq : q.2 ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ w ∈ Icc (0 : ℝ) 1,
      p.1 + (c + w * (c' - c)) * p.2 = q.1 + (c + w * (c' - c)) * q.2 → p = q)
    {u τ τ' : ℝ} (h : zigCurve mir c c' p u τ = zigCurve mir c c' q u τ') :
    p = q ∧ τ = τ' := by
  have hx : p.1 + p.2 * zigPush c c' u τ = q.1 + q.2 * zigPush c c' u τ' := congrArg Prod.fst h
  have ht : zigLift u τ = zigLift u τ' := congrArg (fun z => z.2.2) h
  have hy : p.2 / 3 + (if mir then 2 / 3 - zigSide u τ else zigSide u τ) =
      q.2 / 3 + (if mir then 2 / 3 - zigSide u τ' else zigSide u τ') :=
    congrArg (fun z => z.2.1) h
  have hS : p.2 = q.2 ↔ zigSide u τ = zigSide u τ' := by
    cases mir
    · simp only [Bool.false_eq_true, if_false] at hy
      constructor <;> intro e <;> linarith
    · simp only [if_true] at hy
      constructor <;> intro e <;> linarith
  have hS1 : zigSide u τ - zigSide u τ' < 1 / 3 := by
    cases mir
    · simp only [Bool.false_eq_true, if_false] at hy
      linarith [hp.1, hp.2, hq.1, hq.2]
    · simp only [if_true] at hy
      linarith [hp.1, hp.2, hq.1, hq.2]
  have hS2 : zigSide u τ' - zigSide u τ < 1 / 3 := by
    cases mir
    · simp only [Bool.false_eq_true, if_false] at hy
      linarith [hp.1, hp.2, hq.1, hq.2]
    · simp only [if_true] at hy
      linarith [hp.1, hp.2, hq.1, hq.2]
  suffices hτ : τ = τ' by
    subst hτ
    have h2 : p.2 = q.2 := hS.2 rfl
    have h1 : p.1 = q.1 := by
      rw [h2] at hx
      linarith
    exact ⟨Prod.ext h1 h2, rfl⟩
  rcases le_total u (1 / 4) with hu1 | hu1
  · -- the first step: the height is the parameter
    rw [zigLift, zigLift, zigStep_of_le hu1] at ht
    linarith
  have h0 : zigStep 0 u = 1 := zigStep_of_ge (by linarith)
  by_contra hne
  -- two distinct parameters with the same height are in the middle part of the ribbon
  have hmid : zigParam τ ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ zigParam τ' ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have a1 : 1 / 8 ≤ zigParam τ := by
        by_contra hcon
        exact (zigLift_lt_of_lt_eighth hlt (not_le.1 hcon)).ne ht
      have a2 : zigParam τ' ≤ 7 / 8 := by
        by_contra hcon
        exact (zigLift_lt_of_gt hlt (not_le.1 hcon)).ne ht
      have a3 := strictMono_zigParam hlt
      exact ⟨⟨a1, by linarith⟩, ⟨by linarith, a2⟩⟩
    · have a1 : 1 / 8 ≤ zigParam τ' := by
        by_contra hcon
        exact (zigLift_lt_of_lt_eighth hlt (not_le.1 hcon)).ne' ht
      have a2 : zigParam τ ≤ 7 / 8 := by
        by_contra hcon
        exact (zigLift_lt_of_gt hlt (not_le.1 hcon)).ne' ht
      have a3 := strictMono_zigParam hlt
      exact ⟨⟨by linarith, a2⟩, ⟨a1, by linarith⟩⟩
  have hm : zigMid (zigParam τ) = 1 :=
    zigMid_of_mem ⟨by linarith [hmid.1.1], by linarith [hmid.1.2]⟩
  have hm' : zigMid (zigParam τ') = 1 :=
    zigMid_of_mem ⟨by linarith [hmid.2.1], by linarith [hmid.2.2]⟩
  rw [zigPush, zigPush, h0, hm, hm'] at hx
  rw [zigSide, zigSide, h0] at hS hS1 hS2
  rw [zigLift, zigLift] at ht
  rcases le_total u (3 / 4) with hu3 | hu3
  · -- the second and third steps: the pushes are the same all along the middle parts
    rw [zigStep_of_le hu3] at hx
    have hpq : p = q := hsep 0 ⟨le_rfl, zero_le_one⟩ (by linear_combination hx)
    have hs := hS.1 (by rw [hpq])
    rcases le_total u (1 / 2) with hu2 | hu2
    · rw [zigStep_of_le hu2] at hs
      exact hne (zigzag_fold_injective (zigStep_mem_Icc (1 / 4) u) ht (by linarith))
    · rw [zigStep_of_ge (show (1 : ℝ) / 4 + 1 / 4 ≤ u by linarith)] at ht
      exact hne (strictMono_zigParam.injective
        (zigzag_squeeze_injective (zigStep_mem_Icc (1 / 2) u) (by linarith) (by linarith)))
  · -- the fourth step
    rw [zigStep_of_ge (show (1 : ℝ) / 4 + 1 / 4 ≤ u by linarith)] at ht
    rw [zigStep_of_ge (show (1 : ℝ) / 2 + 1 / 4 ≤ u by linarith)] at hS hS1 hS2
    exact hne (strictMono_zigParam.injective
      (zigzag_confine_injective (zigStep_mem_Icc (3 / 4) u) hsep (by linarith) (by linarith)
        (by linarith) (fun e => by have := hS.1 (by rw [e]); linarith)
        (by linear_combination hx)))

end RibbonGraphB

end
