import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlShadows
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.RoundLoop

/-!
# The loop that the curl cuts off turns once round the moving side

The smoothing that cuts the loop off the curl leaves it at one time, to the right of the moving
side at its height, above it on the way to the left, and below it on the way back, with its
direction from the side turning one way.

## Main results

* `Canon.PretzelTwoThree.isRoundLoop_loopKnot`
-/

noncomputable section

open Real Set Function Filter
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

variable {n a : ℤ} {t z : ℝ}

/-- The loop cut off the curl, seen from the moving side. -/
def curlLoopOffset (n a : ℤ) (t : ℝ) : ℝ × ℝ :=
  planeShadow (isSelfCrossing_curlCrossing n a).loopKnot t - (3 / 4 + (a : ℝ), 1 / 4)

/-- The loop at a time in the period is the curl before the box, a corner in it, or the curl after
it, with the speed scaled by the length of the period. -/
lemma curlLoopOffset_cases (t : ℝ) : ∃ z, z = 174 / 1000 + 155 / 1000 * Int.fract t ∧
    ((∃ τ : ℝ, (τ = z ∧ z < 324 / 1000 ∨ τ < 174 / 1000 ∧ 326 / 1000 < z) ∧ 171 / 1000 < τ ∧
        τ < 324 / 1000 ∧ curlLoopOffset n a t = (1 / 12 + curlAside τ, curlRise τ - 1 / 4) ∧
        HasDerivAt (curlLoopOffset n a)
          ((155 / 1000 : ℝ) • (deriv curlAside τ, deriv curlRise τ)) t) ∨
      (z ∈ Icc (324 / 1000 : ℝ) (326 / 1000) ∧ ∃ u w u' w' : ℝ, |u| < 2 / 1000 ∧
        |w| < 2 / 1000 ∧ 0 ≤ u' ∧ 0 ≤ w' ∧ u' + w' = 1 ∧
        curlLoopOffset n a t = (1 / 12 + u, w - 8 / 100) ∧
        HasDerivAt (curlLoopOffset n a) ((155 / 1000 : ℝ) • (u', w')) t)) := by
  have h := isSelfCrossing_curlCrossing n a
  set x : ℝ × ℝ × ℝ := (5 / 6 + (a : ℝ), 17 / 100, 20 / 100)
  set C := cutLoop (curlCrossing n a) x (2 / 1000) (17 / 100) (325 / 1000)
  set z := 174 / 1000 + 155 / 1000 * Int.fract t with hz
  have hz1 : 174 / 1000 ≤ z := by linarith [Int.fract_nonneg t]
  have hz2 : z < 329 / 1000 := by linarith [Int.fract_lt_one t]
  have key : ∀ {p v : ℝ × ℝ}, planeShadow C z = p → HasDerivAt (planeShadow C) v z →
      curlLoopOffset n a t = p - (3 / 4 + (a : ℝ), 1 / 4) ∧
        HasDerivAt (curlLoopOffset n a) ((155 / 1000 : ℝ) • v) t := fun {p v} hp hv => by
    have e : 17 / 100 + 4 / 1000 + (325 / 1000 - 17 / 100) * Int.fract t = z := by
      rw [hz]; ring
    rw [← e] at hp hv
    obtain ⟨h1, h2⟩ := hasDerivAt_planeShadow_unitRepeat (C := C) h.cutLoop_fit hp hv
    refine ⟨?_, (h2.sub_const (3 / 4 + (a : ℝ), (1 / 4 : ℝ))).congr_deriv (by norm_num)⟩
    simp only [Int.cast_zero, mul_zero, Prod.mk_zero_zero, add_zero] at h1
    rw [← h1]
    simp [curlLoopOffset, IsSelfCrossing.loopKnot, C, x, Prod.mk_zero_zero]
  refine ⟨z, rfl, ?_⟩
  rcases lt_or_ge z (324 / 1000) with c | c
  · have hf : C =ᶠ[𝓝 z] fun y => curlCrossing n a (y + 0) := by
      simpa [C] using h.cutLoop_eventuallyEq_before (by linarith)
    obtain ⟨hp, hv⟩ := hasDerivAt_planeShadow_shift hf ⟨by linarith, by linarith⟩
    obtain ⟨e1, e2⟩ := key hp hv
    rw [add_zero] at e1 e2
    exact .inl ⟨z, .inl ⟨rfl, c⟩, by linarith, c, e1.trans (by ext <;> simp; ring), e2⟩
  rcases le_or_gt z (326 / 1000) with d | d
  · obtain ⟨u, w, u', w', hu, hw, -, -, hu', hw', hs, hp, hv⟩ :=
      hasDerivAt_planeShadow_corner (f := C) (z := z) (one_mul 1) (one_mul 1) neg_one_mul_self
        (abs_lt.2 ⟨by linarith, by linarith⟩)
        (cutLoop_eventuallyEq_corner ⟨by linarith, by linarith⟩)
    obtain ⟨e1, e2⟩ := key hp hv
    refine .inr ⟨⟨c, d⟩, u, w, u', w', hu, hw, hu', hw', hs, e1.trans ?_, by simpa using e2⟩
    ext <;> simp [x] <;> ring
  · have hf : C =ᶠ[𝓝 z] fun y => curlCrossing n a (y + -(155 / 1000)) := by
      have := h.cutLoop_eventuallyEq_after (z := z) (by linarith)
      simp only [C]
      norm_num [sub_eq_add_neg] at this ⊢
      exact this
    obtain ⟨hp, hv⟩ := hasDerivAt_planeShadow_shift hf ⟨by linarith, by linarith⟩
    obtain ⟨e1, e2⟩ := key hp hv
    exact .inl ⟨z + -(155 / 1000), .inr ⟨by linarith, d⟩, by linarith, by linarith,
      e1.trans (by ext <;> simp; ring), e2⟩

/-- The loop cut off the curl turns once round the moving side. -/
theorem isRoundLoop_loopKnot (n a : ℤ) :
    IsRoundLoop (curlLoopOffset n a) (76 / 155) (126 / 155) where
  smooth :=
    ((isSelfCrossing_curlCrossing n a).isStraightKnot_loopKnot.1.smooth.fst.prodMk
      (isSelfCrossing_curlCrossing n a).isStraightKnot_loopKnot.1.smooth.snd.fst).sub contDiff_const
  add_one t := by
    simp [curlLoopOffset, planeShadow, IsSelfCrossing.loopKnot, unitRepeat_add_one]
  small t := by
    obtain ⟨z, -, ⟨τ, -, h1, h2, e, -⟩ | ⟨-, u, w, u', w', hu, hw, -, -, -, e, -⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) t <;> rw [e] <;>
      simp only [abs_lt]
    · obtain ⟨a1, a2⟩ := curlAside_mem τ
      have hW : curlRise τ ∈ Icc (17 / 100 : ℝ) (33 / 100) := by
        rcases le_or_gt τ (262 / 1000) with c | c
        · rw [curlRise_of_le c]; exact ⟨by linarith, by linarith⟩
        rcases le_or_gt τ (290 / 1000) with d | d
        · obtain ⟨r1, r2⟩ := curlRise_turn_mem ⟨c.le, d⟩
          exact ⟨by linarith, r2⟩
        · exact curlRise_fall_mem ⟨d.le, by linarith⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith [hW.1], by linarith [hW.2]⟩
    · obtain ⟨u1, u2⟩ := abs_lt.1 hu
      obtain ⟨w1, w2⟩ := abs_lt.1 hw
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  turning t := by
    obtain ⟨z, -, ⟨τ, -, h1, h2, e, he⟩ | ⟨-, u, w, u', w', hu, hw, hu', hw', hs, e, he⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) t
    all_goals
      rw [show deriv (fun u => (curlLoopOffset n a u).2) t = _ from
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he).deriv,
        show deriv (fun u => (curlLoopOffset n a u).1) t = _ from
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he).deriv, e]
      simp only [ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
    · suffices 0 < (1 / 12 + curlAside τ) * deriv curlRise τ -
          (curlRise τ - 1 / 4) * deriv curlAside τ by linarith
      rcases lt_or_ge τ (274 / 1000) with c | c
      · have hA : 0 < 1 / 12 + curlAside τ := by
          linarith [neg_twelfth_lt_curlAside (t := τ) (by linarith)]
        have p := mul_pos hA (deriv_curlRise_pos (t := τ) (.inl c))
        rw [deriv_curlAside_early (by linarith)]
        rcases le_or_gt τ (255 / 1000) with d | d
        · rw [deriv_step_of_off (by norm_num) (.inl d)]
          simpa using p
        · have hW : 0 ≤ curlRise τ - 1 / 4 := by
            linarith [quarter_lt_curlRise (t := τ) ⟨by linarith, by linarith⟩]
          linarith [mul_nonneg hW (deriv_step_nonneg (p := 255 / 1000) (q := 295 / 1000)
            (by norm_num) τ)]
      have hr := deriv_curlRise_fall (t := τ) ⟨c, by linarith⟩
      have hW' : deriv curlRise τ ≤ 0 := by
        rw [hr]
        linarith [deriv_step_nonneg (p := 290 / 1000) (q := 310 / 1000) (by norm_num) τ]
      have hA : τ ≤ 290 / 1000 ∨ 310 / 1000 ≤ τ ∨ 1 / 12 + curlAside τ < 0 := by
        rcases le_or_gt τ (290 / 1000) with d | d
        · exact .inl d
        rcases le_or_gt (310 / 1000) τ with d' | d'
        · exact .inr (.inl d')
        · exact .inr (.inr (by
            linarith [curlAside_lt_neg_twelfth (t := τ) ⟨by linarith, d'.le⟩]))
      have hAW : 0 ≤ (1 / 12 + curlAside τ) * deriv curlRise τ := by
        rcases hA with d | d | d
        · rw [hr, deriv_step_of_off (by norm_num) (.inl d)]; simp
        · rw [hr, deriv_step_of_off (by norm_num) (.inr d)]; simp
        · exact mul_nonneg_of_nonpos_of_nonpos d.le hW'
      rcases lt_or_ge τ (295 / 1000) with d | d
      · have hW := quarter_lt_curlRise (t := τ) ⟨by linarith, by linarith⟩
        have hX : deriv curlAside τ < 0 := by
          rw [deriv_curlAside_early (by linarith)]
          linarith [deriv_step_pos (p := 255 / 1000) (q := 295 / 1000) (by norm_num)
            (show τ ∈ Ioo _ _ from ⟨by linarith, d⟩)]
        linarith [mul_neg_of_pos_of_neg (sub_pos.2 hW) hX]
      rcases le_or_gt τ (305 / 1000) with f | f
      · rw [deriv_curlAside_early f, deriv_step_of_off (p := 255 / 1000) (by norm_num) (.inr d)]
        have p := deriv_step_pos (p := 290 / 1000) (q := 310 / 1000) (by norm_num)
          (show τ ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
        have hA' : 1 / 12 + curlAside τ < 0 := by
          linarith [curlAside_lt_neg_twelfth (t := τ) ⟨by linarith, by linarith⟩]
        linarith [mul_pos_of_neg_of_neg hA' (show deriv curlRise τ < 0 by linarith)]
      · have hW := curlRise_lt_quarter (t := τ) ⟨by linarith, by linarith⟩
        linarith [mul_neg_of_neg_of_pos (sub_neg.2 hW)
          (deriv_curlAside_pos (t := τ) ⟨f, by linarith⟩)]
    · suffices 0 < (1 / 12 + u) * w' - (w - 8 / 100) * u' by linarith
      obtain ⟨u1, -⟩ := abs_lt.1 hu
      obtain ⟨-, w2⟩ := abs_lt.1 hw
      linarith [mul_le_mul_of_nonneg_right (show (7 / 100 : ℝ) ≤ 1 / 12 + u by linarith) hw',
        mul_le_mul_of_nonneg_right (show (7 / 100 : ℝ) ≤ 8 / 100 - w by linarith) hu']
  lt_left := by norm_num
  left_lt := by norm_num
  right_pos := by
    obtain ⟨z, hz, ⟨τ, ⟨rfl, -⟩ | ⟨-, c⟩, -, -, e, -⟩ | ⟨hm, -⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) (76 / 155)
    all_goals rw [Int.fract_eq_self.2 (by norm_num)] at hz; norm_num at hz; subst hz
    · rw [e, curlAside_of_off (.inl (by norm_num))]; norm_num
    · norm_num at c
    · norm_num at hm
  right_zero := by
    obtain ⟨z, hz, ⟨τ, ⟨rfl, -⟩ | ⟨-, c⟩, -, -, e, -⟩ | ⟨hm, -⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) (76 / 155)
    all_goals rw [Int.fract_eq_self.2 (by norm_num)] at hz; norm_num at hz; subst hz
    · rw [e, curlRise_of_le (by norm_num)]; norm_num
    · norm_num at c
    · norm_num at hm
  left_neg := by
    obtain ⟨z, hz, ⟨τ, ⟨rfl, -⟩ | ⟨-, c⟩, -, -, e, -⟩ | ⟨hm, -⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) (126 / 155)
    all_goals rw [Int.fract_eq_self.2 (by norm_num)] at hz; norm_num at hz; subst hz
    · rw [e, curlAside_of_early (by norm_num), step_of_ge (by norm_num) (by norm_num)]; norm_num
    · norm_num at c
    · norm_num at hm
  left_zero := by
    obtain ⟨z, hz, ⟨τ, ⟨rfl, -⟩ | ⟨-, c⟩, -, -, e, -⟩ | ⟨hm, -⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) (126 / 155)
    all_goals rw [Int.fract_eq_self.2 (by norm_num)] at hz; norm_num at hz; subst hz
    · rw [e, curlRise_of_fall (by norm_num),
        show (3 / 10 : ℝ) = (290 / 1000 + 310 / 1000) / 2 by norm_num, step_mid (by norm_num)]
      norm_num
    · norm_num at c
    · norm_num at hm
  upper t ht := by
    have hf : Int.fract t = t := Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨z, hz, ⟨τ, ⟨rfl, -⟩ | ⟨-, c⟩, -, -, e, -⟩ | ⟨hm, -⟩⟩ :=
      curlLoopOffset_cases (n := n) (a := a) t
    · rw [e]
      rw [hf] at hz
      exact sub_pos.2 (quarter_lt_curlRise ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · rw [hf] at hz
      linarith [ht.2]
    · rw [hf] at hz
      linarith [ht.2, hm.1]
  lower t ht := by
    obtain ⟨z, hz, hc⟩ := curlLoopOffset_cases (n := n) (a := a) t
    have hz' : z < 250 / 1000 ∨ 300 / 1000 < z := by
      rcases lt_or_ge t 1 with c | c
      · rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], c⟩] at hz
        exact .inr (by linarith [ht.1])
      · rw [show Int.fract t = t - 1 from
          Int.fract_eq_iff.2 ⟨by linarith, by linarith [ht.2], 1, by simp⟩] at hz
        exact .inl (by linarith [ht.2])
    rcases hc with ⟨τ, hτ, h1, h2, e, -⟩ | ⟨-, u, w, u', w', -, hw, -, -, -, e, -⟩ <;> rw [e]
    · refine sub_neg.2 ?_
      rcases hτ with ⟨rfl, -⟩ | ⟨c, -⟩
      · rcases hz' with d | d
        · rw [curlRise_of_le (by linarith)]; linarith
        · exact curlRise_lt_quarter ⟨d, by linarith⟩
      · rw [curlRise_of_le (by linarith)]; linarith
    · obtain ⟨-, w2⟩ := abs_lt.1 hw
      show w - 8 / 100 < 0
      linarith

end Canon.PretzelTwoThree

end
