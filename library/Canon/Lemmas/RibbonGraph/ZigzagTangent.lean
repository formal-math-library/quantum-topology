/-
The framings of the family that straightens the zigzag of a cap and a cup are nowhere tangent
to its curves (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.ZigzagInjective

/-!
# The framing of a straightening zigzag

At every time of the straightening of the zigzag of a cap and a cup, the framing of a ribbon
is nowhere tangent to its curve: where the curve is horizontal, it runs sideways while the
framing points in the first coordinate direction.

## Main results

* `RibbonGraphB.hasDerivAt_zigCurve`: the velocity of a curve of the family.
* `RibbonGraphB.linearIndependent_deriv_zigCurve_zigFraming`: the velocity and the framing are
  linearly independent.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-! ### Velocities -/

/-- The sideways push of a ribbon of the family is smooth in the parameter of the ribbon. -/
theorem contDiff_zigPush_right (c c' u : ℝ) : ContDiff ℝ ∞ (zigPush c c' u) := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => arcBump (4 * zigParam τ - 1) :=
    contDiff_arcBump.comp ((contDiff_const.mul contDiff_zigParam).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun τ : ℝ => arcBump (4 * zigParam τ - 2) :=
    contDiff_arcBump.comp ((contDiff_const.mul contDiff_zigParam).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ fun τ : ℝ => zigMid (zigParam τ) := contDiff_zigMid.comp contDiff_zigParam
  unfold zigPush
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_const.mul h3)).add
    (contDiff_const.mul ((contDiff_const.mul h1).add (contDiff_const.mul h2))))

/-- The derivative of the height of a ribbon of the family in the parameter of the ribbon. -/
theorem hasDerivAt_zigLift (u τ : ℝ) :
    HasDerivAt (zigLift u) (1 - zigStep (1 / 4) u +
      zigStep (1 / 4) u * (deriv zigHeight (zigParam τ) * deriv zigParam τ)) τ := by
  have hP : HasDerivAt zigParam (deriv zigParam τ) τ :=
    (contDiff_zigParam.differentiable (by simp)).differentiableAt.hasDerivAt
  have hH : HasDerivAt zigHeight (deriv zigHeight (zigParam τ)) (zigParam τ) :=
    (contDiff_zigHeight.differentiable (by simp)).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id τ).const_mul (1 - zigStep (1 / 4) u)).add
    ((hH.comp τ hP).const_mul (zigStep (1 / 4) u))
  exact h.congr_deriv (by ring)

/-- The derivative of the sideways position of a ribbon of the family in the parameter of the
ribbon. -/
theorem hasDerivAt_zigSide (u τ : ℝ) :
    HasDerivAt (zigSide u) ((1 - zigStep 0 u) *
        (2 / 3 * -deriv (smoothStep (1 / 3) (2 / 3)) τ) +
      zigStep 0 u * ((1 - zigStep (1 / 2) u) * (deriv zigTilt (zigParam τ) * deriv zigParam τ) +
        zigStep (1 / 2) u * (deriv zigSlide (zigParam τ) * deriv zigParam τ))) τ := by
  have hP : HasDerivAt zigParam (deriv zigParam τ) τ :=
    (contDiff_zigParam.differentiable (by simp)).differentiableAt.hasDerivAt
  have hT : HasDerivAt zigTilt (deriv zigTilt (zigParam τ)) (zigParam τ) :=
    (contDiff_zigTilt.differentiable (by simp)).differentiableAt.hasDerivAt
  have hG : HasDerivAt zigSlide (deriv zigSlide (zigParam τ)) (zigParam τ) :=
    (contDiff_zigSlide.differentiable (by simp)).differentiableAt.hasDerivAt
  have hS : HasDerivAt (smoothStep (1 / 3) (2 / 3)) (deriv (smoothStep (1 / 3) (2 / 3)) τ) τ :=
    ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 := (((hasDerivAt_const τ (1 : ℝ)).sub hS).const_mul (2 / 3 : ℝ)).const_mul
    (1 - zigStep 0 u)
  have h2 := ((((hT.comp τ hP).const_mul (1 - zigStep (1 / 2) u)).add
    ((hG.comp τ hP).const_mul (zigStep (1 / 2) u))).const_mul (zigStep 0 u))
  exact (h1.add h2).congr_deriv (by ring)

/-- The velocity of a curve of the family that straightens the zigzag. -/
theorem hasDerivAt_zigCurve (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ) (u τ : ℝ) :
    HasDerivAt (zigCurve mir c c' p u)
      (p.2 * deriv (zigPush c c' u) τ,
        if mir then -deriv (zigSide u) τ else deriv (zigSide u) τ, deriv (zigLift u) τ) τ := by
  have h0 : HasDerivAt (fun τ : ℝ => p.1 + p.2 * zigPush c c' u τ)
      (p.2 * deriv (zigPush c c' u) τ) τ := by
    have h := ((contDiff_zigPush_right c c' u).differentiable
      (by simp)).differentiableAt.hasDerivAt (x := τ)
    exact (h.const_mul p.2).const_add p.1
  have hs := (hasDerivAt_zigSide u τ).differentiableAt.hasDerivAt
  have h1 : HasDerivAt
      (fun τ : ℝ => p.2 / 3 + if mir then 2 / 3 - zigSide u τ else zigSide u τ)
      (if mir then -deriv (zigSide u) τ else deriv (zigSide u) τ) τ := by
    cases mir
    · simp only [Bool.false_eq_true, if_false]
      exact hs.const_add (p.2 / 3)
    · simp only [if_true]
      exact (hs.const_sub (2 / 3)).const_add (p.2 / 3)
  have h2 := (hasDerivAt_zigLift u τ).differentiableAt.hasDerivAt
  exact h0.prodMk (h1.prodMk h2)

/-! ### The framing -/

/-- The turn of the framing of a ribbon of the family is between `0` and `1`. -/
theorem zigTurn_mem_Icc (u τ : ℝ) : zigTurn u τ ∈ Icc (0 : ℝ) 1 := by
  have h0 := zigStep_mem_Icc 0 u
  have h3 := zigStep_mem_Icc (3 / 4) u
  have hm := zigMid_mem_Icc (zigParam τ)
  have hb := arcBump_add_arcBump_le_one (zigParam τ)
  have hb1 := arcBump_nonneg (4 * zigParam τ - 1)
  have hb2 := arcBump_nonneg (4 * zigParam τ - 2)
  have e1 : 0 ≤ (1 - zigStep (3 / 4) u) * zigMid (zigParam τ) +
      zigStep (3 / 4) u * (arcBump (4 * zigParam τ - 1) + arcBump (4 * zigParam τ - 2)) :=
    add_nonneg (mul_nonneg (by linarith [h3.2]) hm.1) (mul_nonneg h3.1 (by linarith))
  have e2 : (1 - zigStep (3 / 4) u) * zigMid (zigParam τ) +
      zigStep (3 / 4) u * (arcBump (4 * zigParam τ - 1) + arcBump (4 * zigParam τ - 2)) ≤ 1 := by
    have a1 : (1 - zigStep (3 / 4) u) * zigMid (zigParam τ) ≤ (1 - zigStep (3 / 4) u) * 1 :=
      mul_le_mul_of_nonneg_left hm.2 (by linarith [h3.2])
    have a2 : zigStep (3 / 4) u * (arcBump (4 * zigParam τ - 1) + arcBump (4 * zigParam τ - 2)) ≤
        zigStep (3 / 4) u * 1 := mul_le_mul_of_nonneg_left hb h3.1
    linarith
  rw [zigTurn]
  exact ⟨mul_nonneg h0.1 e1, by nlinarith [h0.1, h0.2]⟩

/-- The framing of a ribbon of the family over a point with a framing vector that is not zero
never vanishes. -/
theorem zigFraming_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) (u τ : ℝ) : zigFraming v u τ ≠ 0 := by
  intro h
  obtain ⟨hb0, hb1⟩ := zigTurn_mem_Icc u τ
  have h1 : (1 - zigTurn u τ) * v.1 + zigTurn u τ * (if 0 ≤ v.1 then 1 else -1) = 0 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
  have h2 : (1 - zigTurn u τ) * (v.2 / 3) = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  by_cases hβ : zigTurn u τ = 1
  · rw [hβ] at h1
    split_ifs at h1 <;> norm_num at h1
  · have hlt : 0 < 1 - zigTurn u τ := by
      rcases lt_or_eq_of_le hb1 with h3 | h3
      · linarith
      · exact absurd h3 hβ
    have hv2 : v.2 = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    have hv1 : v.1 ≠ 0 := fun h0 => hv (Prod.ext h0 hv2)
    split_ifs at h1 with hpos
    · have : 0 < v.1 := lt_of_le_of_ne hpos (Ne.symm hv1)
      nlinarith [mul_pos hlt this]
    · have : v.1 < 0 := not_le.1 hpos
      nlinarith [mul_pos hlt (neg_pos.2 this)]

/-- Where a curve of the family is horizontal, its framing is turned all the way to the first
coordinate direction and the curve moves sideways. -/
theorem zigTurn_eq_one_of_deriv_zigLift_eq_zero {u τ : ℝ} (h : deriv (zigLift u) τ = 0) :
    zigTurn u τ = 1 ∧ deriv (zigSide u) τ < 0 := by
  rw [(hasDerivAt_zigLift u τ).deriv] at h
  rw [(hasDerivAt_zigSide u τ).deriv]
  have hP := deriv_zigParam_pos τ
  have hw := zigStep_mem_Icc (1 / 4) u
  rcases le_total u (1 / 4) with hu1 | hu1
  · rw [zigStep_of_le hu1] at h
    norm_num at h
  have h0 : zigStep 0 u = 1 := zigStep_of_ge (by linarith)
  rcases le_total u (1 / 2) with hu2 | hu2
  · -- the second step: the curve is horizontal only between the two turns
    have hr : zigParam τ ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
      have hneg : ¬ 0 < deriv zigHeight (zigParam τ) := by
        intro hpos
        have := mul_nonneg hw.1 (mul_pos hpos hP).le
        have e : zigStep (1 / 4) u = 1 := by linarith [hw.2]
        rw [e] at h
        have := mul_pos hpos hP
        linarith
      constructor
      · by_contra hcon
        exact hneg (deriv_zigHeight_pos_of_lt (not_le.1 hcon))
      · by_contra hcon
        exact hneg (deriv_zigHeight_pos_of_gt (not_le.1 hcon))
    have hm : zigMid (zigParam τ) = 1 :=
      zigMid_of_mem ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have ht := deriv_zigTilt_neg (r := zigParam τ) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [zigTurn, h0, zigStep_of_le (show u ≤ 3 / 4 by linarith), hm, zigStep_of_le hu2]
    refine ⟨by ring, ?_⟩
    have := mul_neg_of_neg_of_pos ht hP
    linarith
  · -- the third and fourth steps: the curve is horizontal only at the two turns
    rw [zigStep_of_ge (show (1 : ℝ) / 4 + 1 / 4 ≤ u by linarith)] at h
    have hH : deriv zigHeight (zigParam τ) = 0 := by
      rcases mul_eq_zero.1 (show deriv zigHeight (zigParam τ) * deriv zigParam τ = 0 by
        linarith) with e | e
      · exact e
      · exact absurd e hP.ne'
    have hr : zigParam τ = 3 / 8 ∨ zigParam τ = 5 / 8 := by
      by_contra hcon
      rw [not_or] at hcon
      rcases lt_or_gt_of_ne hcon.1 with e1 | e1
      · exact (deriv_zigHeight_pos_of_lt e1).ne' hH
      · rcases lt_or_gt_of_ne hcon.2 with e2 | e2
        · exact (deriv_zigHeight_neg e1 e2).ne hH
        · exact (deriv_zigHeight_pos_of_gt e2).ne' hH
    have hw2 := zigStep_mem_Icc (1 / 2) u
    have hm : zigMid (zigParam τ) = 1 := by
      rcases hr with e | e <;> exact zigMid_of_mem ⟨by linarith, by linarith⟩
    have hb : arcBump (4 * zigParam τ - 1) + arcBump (4 * zigParam τ - 2) = 1 := by
      rcases hr with e | e
      · rw [arcBump_of_mem ⟨by linarith, by linarith⟩, arcBump_of_le (by linarith), add_zero]
      · rw [arcBump_of_ge (by linarith), arcBump_of_mem ⟨by linarith, by linarith⟩, zero_add]
    have ht : deriv zigTilt (zigParam τ) * deriv zigParam τ < 0 := by
      refine mul_neg_of_neg_of_pos (deriv_zigTilt_neg ?_) hP
      rcases hr with e | e <;> exact ⟨by linarith, by linarith⟩
    have hg : deriv zigSlide (zigParam τ) * deriv zigParam τ < 0 := by
      refine mul_neg_of_neg_of_pos ?_ hP
      rcases hr with e | e
      · rw [e]
        exact deriv_zigSlide_three_eighths
      · rw [e]
        exact deriv_zigSlide_five_eighths
    rw [zigTurn, h0, hm, hb]
    refine ⟨by ring, ?_⟩
    have := combo_lt_combo hw2 ht hg
    linarith

/-- At every time of the straightening of the zigzag, the framing of a ribbon over a point with
a framing vector that is not zero is nowhere tangent to the curve of the ribbon. -/
theorem linearIndependent_deriv_zigCurve_zigFraming (mir : Bool) (c c' : ℝ) (p : ℝ × ℝ)
    {v : ℝ × ℝ} (hv : v ≠ 0) (u τ : ℝ) :
    LinearIndependent ℝ ![deriv (zigCurve mir c c' p u) τ, zigFraming v u τ] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  rw [(hasDerivAt_zigCurve mir c c' p u τ).deriv] at h
  have h3 : a * deriv (zigLift u) τ = 0 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    simpa [zigFraming] using this
  by_cases hL : deriv (zigLift u) τ = 0
  · obtain ⟨hB, hD⟩ := zigTurn_eq_one_of_deriv_zigLift_eq_zero hL
    have h2 : a * (if mir then -deriv (zigSide u) τ else deriv (zigSide u) τ) = 0 := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
      simpa [zigFraming, hB] using this
    have ha : a = 0 := by
      rcases mul_eq_zero.1 h2 with e | e
      · exact e
      · exfalso
        cases mir
        · simp only [Bool.false_eq_true, if_false] at e
          linarith
        · simp only [if_true] at e
          linarith
    subst ha
    refine ⟨rfl, ?_⟩
    have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
    simp only [zigFraming, hB, zero_smul, zero_add, Prod.smul_mk, smul_eq_mul,
      Prod.fst_zero] at h1
    split_ifs at h1 <;> simpa using h1
  · have ha : a = 0 := by
      rcases mul_eq_zero.1 h3 with e | e
      · exact e
      · exact absurd e hL
    subst ha
    refine ⟨rfl, ?_⟩
    rw [zero_smul, zero_add] at h
    rcases smul_eq_zero.1 h with e | e
    · exact e
    · exact absurd e (zigFraming_ne_zero hv u τ)

end RibbonGraphB

end
