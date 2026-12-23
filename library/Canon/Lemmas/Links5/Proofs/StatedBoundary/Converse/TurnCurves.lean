/-
The turnback and the cap in a column at the edge as curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Converse.FlatPicture
import Canon.Lemmas.Links5.Proofs.StatedBoundary.LiftedCurves
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Models

/-!
# The turnback and the cap in a column

In the half box the turnback of a boundary relation and the cap of an exchange of states are two
turnbacks in the plane `z = -y`, which agree near the far side of the box.

## Main results

* `Links5.isUShape_turnbackCurve`, `Links5.isUShape_capCurve`: both are turnbacks.
* `Links5.turnbackModel_inter_halfBox`, `Links5.capTurnModel_inter_halfBox`: the models as curves.
-/

open Set Real Skein
open Canon.Skein (halfBox turnbackModel turnWidth)
open Canon.Skein.Bigon (IsUShape)
open scoped ContDiff

noncomputable section

namespace Links5

/-- The point of the plane `z = -y` over `(x, y)`. -/
def slantPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, -y]

/-- The distance from the edge along the turnback. -/
def turnbackX (s : ℝ) : ℝ := 1 - cos (π / 2 * s) / 2

/-- The coordinate along the edge of the turnback. -/
def turnbackY (s : ℝ) : ℝ := turnWidth (2 * sin (π / 2 * s))

/-- The distance from the edge along the cap. -/
def capX (s : ℝ) : ℝ := turnbackX s - smoothTransition (3 - 4 * s ^ 2) / 4

/-- The coordinate along the edge of the cap. -/
def capY (s : ℝ) : ℝ := capCoord (√6 * sin (π / 4 * s)) / 4

variable {s : ℝ}

/-! ### Both curves are turnbacks -/

theorem cos_pos_of_mem (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < cos (π / 2 * s) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩

theorem cos_nonneg_of_mem (hs : s ∈ Icc (-1 : ℝ) 1) : 0 ≤ cos (π / 2 * s) :=
  cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩

/-- The square of the angle of the cap. -/
theorem sq_capAngle (s : ℝ) : (√6 * sin (π / 4 * s)) ^ 2 = 3 * (1 - cos (π / 2 * s)) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num), show π / 2 * s = 2 * (π / 4 * s) by ring, cos_two_mul,
    cos_sq']
  ring

/-- Far from the middle the cosine is small. -/
theorem cos_le_of_le (hs : s ∈ Icc (-1 : ℝ) 1) (h : 1 / 2 ≤ s ^ 2) : cos (π / 2 * s) ≤ 5 / 6 := by
  have h0 : |s| ≤ sin (π / 2 * |s|) := by
    have := mul_le_sin (x := π / 2 * |s|) (by positivity)
      (by nlinarith [pi_pos, abs_le.2 hs])
    rwa [← mul_assoc, div_mul_div_comm, mul_comm 2 π, div_self (by positivity), one_mul] at this
  have h1 : s ^ 2 ≤ sin (π / 2 * |s|) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) h0 2
  have h2 : cos (π / 2 * |s|) = cos (π / 2 * s) := by
    rcases abs_choice s with h | h <;> rw [h]
    rw [mul_neg, cos_neg]
  rw [← h2]
  nlinarith [sin_sq_add_cos_sq (π / 2 * |s|)]

theorem hasDerivAt_turnbackX (s : ℝ) : HasDerivAt turnbackX (π / 4 * sin (π / 2 * s)) s :=
  ((((hasDerivAt_id' s).const_mul (π / 2)).cos.div_const 2).const_sub 1).congr_deriv (by ring)

theorem contDiff_turnbackX : ContDiff ℝ ∞ turnbackX := by
  unfold turnbackX
  fun_prop

theorem contDiff_turnbackY : ContDiff ℝ ∞ turnbackY :=
  Canon.Skein.contDiff_turnWidth.comp (by fun_prop)

theorem contDiff_capX : ContDiff ℝ ∞ capX :=
  contDiff_turnbackX.sub ((smoothTransition.contDiff.comp (by fun_prop)).div_const 4)

theorem contDiff_capY : ContDiff ℝ ∞ capY :=
  (contDiff_capCoord.comp (by fun_prop)).div_const 4

theorem abs_turnbackY_le (s : ℝ) : |turnbackY s| ≤ 1 / 4 :=
  Canon.Skein.abs_turnWidth_le _

theorem abs_capY_le (s : ℝ) : |capY s| ≤ 1 / 4 := by
  have h : |capCoord (√6 * sin (π / 4 * s))| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, capCoord_sq]
    exact (capProfile_le_one _).trans_eq (one_pow 2).symm
  rw [capY, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- The derivative of the distance of the turnback from the edge points to its ends. -/
theorem mul_sin_pos (hs : s ∈ Icc (-1 : ℝ) 1) (h : s ≠ 0) : 0 < s * (π / 4 * sin (π / 2 * s)) := by
  have hp := pi_pos
  rcases lt_or_gt_of_ne h with h | h
  · exact mul_pos_of_neg_of_neg h (mul_neg_of_pos_of_neg (by positivity)
      (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [hs.1])))
  · exact mul_pos h (mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [hs.2])))

theorem ne_zero_of_le_abs (h : 1 / 192 ≤ |s|) : s ≠ 0 := by
  rintro rfl
  norm_num at h

theorem slant_height_mem {y : ℝ} (h : |y| ≤ 1 / 4) : 1 / 2 - y / 2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

/-- **The turnback of a boundary relation** is a turnback. -/
theorem isUShape_turnbackCurve :
    IsUShape (1 / 192) 1 1 turnbackX turnbackY fun s => 1 / 2 - turnbackY s / 2 := by
  have hd : ∀ s, deriv turnbackY s =
      deriv turnWidth (2 * sin (π / 2 * s)) * (π * cos (π / 2 * s)) := fun s =>
    (((Canon.Skein.contDiff_turnWidth.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul (π / 2)).sin.const_mul 2)).deriv.trans (by ring)
  refine ⟨⟨contDiff_turnbackX, contDiff_turnbackY, contDiff_const.sub
    (contDiff_turnbackY.div_const 2)⟩, ?_, fun s hs => ?_, fun s _ => slant_height_mem
    (abs_turnbackY_le s), fun s hs => ?_, fun s hs => ?_, fun s hs h => ?_⟩
  · simp [turnbackX]
  · have h1 := cos_pos_of_mem hs
    have h2 := cos_le_one (π / 2 * s)
    constructor <;> rw [turnbackX] <;> linarith
  · rw [hd]
    exact mul_nonneg (Canon.Skein.deriv_turnWidth_nonneg _)
      (mul_nonneg pi_pos.le (cos_nonneg_of_mem hs))
  · have hs' := abs_le.1 hs
    rw [hd]
    refine mul_pos (Canon.Skein.deriv_turnWidth_pos ?_)
      (mul_pos pi_pos (cos_pos_of_mem ⟨by linarith, by linarith⟩))
    have h1 := abs_sin_le_abs (x := π / 2 * s)
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)] at h1
    rw [abs_mul, abs_of_pos two_pos]
    nlinarith [pi_lt_four, pi_pos, abs_nonneg s]
  · rw [(hasDerivAt_turnbackX s).deriv, one_mul]
    exact mul_sin_pos hs (ne_zero_of_le_abs h)

/-- **The cap of an exchange of states** is a turnback. -/
theorem isUShape_capCurve : IsUShape (1 / 192) 1 1 capX capY fun s => 1 / 2 - capY s / 2 := by
  have hd : ∀ s, deriv capY s =
      deriv capCoord (√6 * sin (π / 4 * s)) * (√6 * (π / 16) * cos (π / 4 * s)) := fun s =>
    ((((contDiff_capCoord.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul (π / 4)).sin.const_mul (√6))).div_const 4).deriv.trans
        (by ring)
  have hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < √6 * (π / 16) * cos (π / 4 * s) := fun s hs =>
    mul_pos (by positivity) (cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos, hs.2]⟩)
  refine ⟨⟨contDiff_capX, contDiff_capY, contDiff_const.sub (contDiff_capY.div_const 2)⟩, ?_,
    fun s hs => ?_, fun s _ => slant_height_mem (abs_capY_le s), fun s hs => ?_, fun s hs => ?_,
    fun s hs h => ?_⟩
  · have : smoothTransition (3 - 4) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    simp [capX, turnbackX, this]
  · have h1 := cos_pos_of_mem hs
    have h2 := cos_le_one (π / 2 * s)
    have h3 := smoothTransition.nonneg (3 - 4 * s ^ 2)
    have h4 := smoothTransition.le_one (3 - 4 * s ^ 2)
    constructor <;> rw [capX, turnbackX] <;> linarith
  · rw [hd]
    exact mul_nonneg (deriv_capCoord_nonneg _) (hc s hs).le
  · have hs' := abs_le.1 hs
    rw [hd]
    refine mul_pos (deriv_capCoord_pos ?_) (hc s ⟨by linarith, by linarith⟩)
    have h1 := one_sub_sq_div_two_le_cos (x := π / 2 * s)
    have h2 : s ^ 2 ≤ (1 / 192) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (a := 1 / 192) (by norm_num)])
    have h3 : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2
    rw [sq_capAngle]
    nlinarith [sq_nonneg s, sq_nonneg π]
  · have h2 : HasDerivAt (fun s : ℝ => smoothTransition (3 - 4 * s ^ 2))
        (deriv smoothTransition (3 - 4 * s ^ 2) * -(8 * s)) s := by
      have hi : HasDerivAt (fun s : ℝ => 3 - 4 * s ^ 2) (-(8 * s)) s :=
        (((hasDerivAt_pow 2 s).const_mul 4).const_sub 3).congr_deriv (by norm_num; ring)
      exact (((smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt.comp s hi
    have h4 : HasDerivAt capX _ s := (hasDerivAt_turnbackX s).sub (h2.div_const 4)
    rw [h4.deriv, one_mul, mul_sub]
    have h3 := mul_nonneg (smoothTransition.monotone.deriv_nonneg (x := 3 - 4 * s ^ 2))
      (sq_nonneg s)
    linarith [mul_sin_pos hs (ne_zero_of_le_abs h)]

/-- Near the far side the two curves agree. -/
theorem turnback_eq_cap (hs : s ∈ Icc (-1 : ℝ) 1) (h : 31 / 32 ≤ |s|) :
    turnbackX s = capX s ∧ turnbackY s = capY s := by
  have h2 : (31 / 32 : ℝ) ^ 2 ≤ s ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_pos (a := 31 / 32) (by norm_num)])
  refine ⟨?_, ?_⟩
  · rw [capX, smoothTransition.zero_of_nonpos (by linarith), zero_div, sub_zero]
  · have hq : 1 / 2 ≤ (√6 * sin (π / 4 * s)) ^ 2 := by
      rw [sq_capAngle]
      linarith [cos_le_of_le hs (by linarith)]
    have h6 : 0 < √6 := by positivity
    have key : ∀ t ∈ Icc (0 : ℝ) 1, 31 / 32 ≤ t → 1 / 2 ≤ sin (π / 2 * t) := fun t ht h => by
      have := mul_le_sin (x := π / 2 * t) (mul_nonneg (by positivity) ht.1)
        (by nlinarith [pi_pos, ht.2])
      rw [← mul_assoc, div_mul_div_comm, mul_comm 2 π, div_self (by positivity), one_mul] at this
      linarith
    rcases le_abs.1 h with h | h
    · rw [turnbackY, capY, capCoord_eq_one (mul_pos h6 (sin_pos_of_pos_of_lt_pi
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hs.2]))) hq,
        Canon.Skein.turnWidth_of_ge (by linarith [key s ⟨by linarith, hs.2⟩ h])]
    · have h3 := key (-s) ⟨by linarith, by linarith [hs.1]⟩ h
      rw [mul_neg, sin_neg] at h3
      rw [turnbackY, capY, capCoord_eq_neg_one (mul_neg_of_pos_of_neg h6
        (sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hs.1]))) hq,
        Canon.Skein.turnWidth_of_le (by linarith)]
      norm_num

/-! ### The models -/

theorem slantPoint_mem_halfBox {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : |y| ≤ 1 / 4) :
    slantPoint x y ∈ halfBox := by
  refine ⟨hx.1, fun i => ?_⟩
  fin_cases i
  · exact (abs_of_nonneg hx.1).trans_lt hx.2
  · exact hy.trans_lt (by norm_num)
  · exact (abs_neg y).trans_lt (hy.trans_lt (by norm_num))

theorem eq_slantPoint {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = -(p 1)) :
    p = slantPoint (p 0) (p 1) := by
  ext i
  fin_cases i
  exacts [rfl, rfl, h]

/-- The turnback of a boundary relation as a curve. -/
theorem turnbackModel_inter_halfBox : turnbackModel ∩ halfBox =
    (fun s => slantPoint (turnbackX s) (turnbackY s)) '' Ioo (-1) 1 := by
  rw [Canon.Skein.StatedCharacter.turnbackModel_inter_halfBox]
  have e : ∀ u, Canon.Skein.StatedCharacter.turnArc u =
      slantPoint (turnbackX (2 * u - 1)) (turnbackY (2 * u - 1)) := fun u => by
    have h : Canon.Skein.StatedCharacter.halfAngle u = π / 2 * (2 * u - 1) := by
      rw [Canon.Skein.StatedCharacter.halfAngle]
      ring
    show Canon.Skein.modelPoint _ _ _ = _
    rw [h]
    rfl
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, (e u).symm⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, (e _).trans ?_⟩
    rw [show 2 * ((s + 1) / 2) - 1 = s by ring]

/-- The curve of the cap. -/
theorem sq_capY (hs : s ∈ Icc (-1 : ℝ) 1) :
    (4 * capY s) ^ 2 + 2 * smoothTransition (2 - 6 * capX s) = 1 := by
  have h : smoothTransition (1 / 2 - 3 * (1 - cos (π / 2 * s))) =
      smoothTransition (2 - 6 * capX s) := by
    rcases le_total (1 / 2) (s ^ 2) with h | h
    · have h1 := cos_le_of_le hs h
      have h2 := smoothTransition.le_one (3 - 4 * s ^ 2)
      rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos]
      rw [capX, turnbackX]
      linarith
    · rw [capX, smoothTransition.one_of_one_le (x := 3 - 4 * s ^ 2) (by linarith), turnbackX]
      congr 1
      ring
  rw [capY, mul_div_cancel₀ _ four_ne_zero, capCoord_sq, capProfile, sq_capAngle, h]
  ring

/-- The cap of an exchange of states as a curve. -/
theorem capTurnModel_inter_halfBox : capTurnModel ∩ halfBox =
    (fun s => slantPoint (capX s) (capY s)) '' Ioo (-1) 1 := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩, h0, hb⟩
    have hx : 1 / 4 ≤ p 0 := by
      by_contra hn
      have := capProfile_neg (δ := 6 * p 0 - 3 / 2) (by linarith)
      rw [capProfile, show 1 / 2 - (6 * p 0 - 3 / 2) = 2 - 6 * p 0 by ring] at this
      nlinarith [sq_nonneg (4 * p 1)]
    have hx1 : p 0 < 1 := (abs_lt.1 (hb 0)).2
    have e0 : capX 0 = 1 / 4 := by
      rw [capX, turnbackX, smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one contDiff_capX.continuous.continuousOn
      (show p 0 ∈ Icc (capX 0) (capX 1) by rw [e0, isUShape_capCurve.ends.2]; exact ⟨hx, hx1.le⟩)
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by
      rw [h, isUShape_capCurve.ends.2] at e
      linarith
    have h3 := sq_capY ⟨by linarith [hs.1], hs.2⟩
    rw [e] at h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (capY s) ^ 2 = (p 1) ^ 2 by linarith) with h | h
    · exact ⟨s, ⟨by linarith [hs.1], hs1⟩, by
        simp only
        rw [e, h, ← eq_slantPoint h2]⟩
    · refine ⟨-s, ⟨by linarith, by linarith [hs.1]⟩, ?_⟩
      have e1 : capX (-s) = capX s := by simp [capX, turnbackX]
      have e2 : capY (-s) = -capY s := by
        rw [capY, capY, mul_neg, sin_neg, mul_neg, capCoord_neg, neg_div]
      simp only
      rw [e1, e2, e, h, neg_neg, ← eq_slantPoint h2]
  · rintro ⟨s, hs, rfl⟩
    have h := isUShape_capCurve.interior s hs
    exact ⟨⟨sq_capY (Ioo_subset_Icc_self hs), rfl⟩,
      slantPoint_mem_halfBox ⟨h.1.le, h.2⟩ (abs_capY_le s)⟩

end Links5
