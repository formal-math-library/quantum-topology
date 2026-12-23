import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.TurnAngle
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# A two-lobed plane curve through prescribed nodes

A figure-eight shaped plane curve whose crossing lies alone in the strip `0 ≤ x ≤ 1`, deformed in
each lobe so that it passes `4J` times through a centre of that lobe, with pairwise independent
velocities. It is the shadow of the singular knots that realise chord diagrams with an isolated
chord.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Function Filter

namespace Canon.TwoLobe

variable (J : ℕ)

/-- A cut-off that is one on `|u| ≤ 2J - 1/2` and zero on `|u| ≥ 2J + 1/2`. -/
def window (u : ℝ) : ℝ := smoothTransition (((2 * J + 1 / 2) ^ 2 - u ^ 2) / (4 * J))

/-- The amount by which the lobe is contracted towards its centre. -/
def dip (u : ℝ) : ℝ := window J u * (1 - cos (π * u) / 4)

/-- A smoothed sign, exact for `3/4 ≤ |s|` and zero for `|s| ≤ 1/2`. -/
def side (s : ℝ) : ℝ := smoothTransition (4 * s - 2) - smoothTransition (-4 * s - 2)

/-- The vertical profile of the crossing. -/
def profile (s : ℝ) : ℝ := cos (π * smoothTransition (1 / 2 + 2 * s))

/-- The contraction at the parameter `t`. -/
def dipAt (t : ℝ) : ℝ := dip J ((4 * J + 1) * cos (2 * π * t))

/-- The first coordinate of the curve. -/
def planeX (t : ℝ) : ℝ :=
  1 / 2 + 2 * (sin (2 * π * t) * (1 - dipAt J t) + dipAt J t * side (sin (2 * π * t)) / 2)

/-- The second coordinate of the curve. -/
def planeY (t : ℝ) : ℝ := cos (2 * π * t) * (1 - dipAt J t) * profile (sin (2 * π * t))

/-- The value of the `i`-th node parameter in units of the window. -/
def nodeValue (i : Fin (4 * J)) : ℝ := 2 * J - 1 / 2 - (i : ℕ)

/-- The parameter of the `i`-th node on the right lobe (`true`) or the left lobe (`false`). -/
def node (right : Bool) (i : Fin (4 * J)) : ℝ :=
  (if right then 0 else 1 / 2) + arccos (nodeValue J i / (4 * J + 1)) / (2 * π)

variable {J}

theorem window_nonneg (u : ℝ) : 0 ≤ window J u := smoothTransition.nonneg _

theorem window_le_one (u : ℝ) : window J u ≤ 1 := smoothTransition.le_one _

theorem dip_nonneg (u : ℝ) : 0 ≤ dip J u :=
  mul_nonneg (window_nonneg u) (by linarith [cos_le_one (π * u)])

theorem dip_le (u : ℝ) : dip J u ≤ 5 / 4 := by
  have h := mul_le_mul (window_le_one (J := J) u)
    (show 1 - cos (π * u) / 4 ≤ 5 / 4 by linarith [neg_one_le_cos (π * u)])
    (by linarith [cos_le_one (π * u)]) zero_le_one
  simpa [dip] using h

theorem abs_lt_of_dip_ne_zero {u : ℝ} (h : dip J u ≠ 0) : |u| < 2 * J + 1 / 2 := by
  by_contra hu
  have hJ : (0 : ℝ) ≤ 4 * J := by positivity
  have hle := not_lt.mp hu
  have hsq : (2 * (J : ℝ) + 1 / 2) ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (by positivity) hle 2
  exact h (by rw [dip, window, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hJ), zero_mul])

theorem window_eq_one {u : ℝ} (hJ : 0 < J) (h : |u| ≤ 2 * J - 1 / 2) : window J u = 1 := by
  have hsq : u ^ 2 ≤ (2 * (J : ℝ) - 1 / 2) ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) h 2
  refine smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem dip_eq_one_iff (hJ : 0 < J) {u : ℝ} :
    dip J u = 1 ↔ cos (π * u) = 0 ∧ |u| ≤ 2 * J - 1 / 2 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by simp [dip, window_eq_one hJ h₂, h₁]⟩
  have hu := abs_lt_of_dip_ne_zero (J := J) (by rw [h]; exact one_ne_zero)
  by_cases hb : |u| ≤ 2 * J - 1 / 2
  · rw [dip, window_eq_one hJ hb] at h
    exact ⟨by linarith, hb⟩
  · exfalso
    push Not at hb
    have hcos : 0 < cos (π * u) := by
      rw [← cos_abs, abs_mul, abs_of_pos pi_pos,
        show π * |u| = π * (|u| - 2 * J) + (J : ℤ) * (2 * π) by push_cast; ring,
        cos_add_int_mul_two_pi]
      exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have : window J u < 1 := by
      refine smoothTransition.lt_one_of_lt_one ?_
      rw [div_lt_one (by positivity)]
      have hsq : (2 * (J : ℝ) - 1 / 2) ^ 2 < u ^ 2 := by
        rw [← sq_abs u]
        exact pow_lt_pow_left₀ hb (by
          have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
          linarith) two_ne_zero
      nlinarith
    rw [dip] at h
    nlinarith [window_nonneg (J := J) u, cos_le_one (π * u)]

theorem side_eq_one {s : ℝ} (h : 3 / 4 ≤ s) : side s = 1 := by
  rw [side, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem side_eq_neg_one {s : ℝ} (h : s ≤ -(3 / 4)) : side s = -1 := by
  rw [side, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith), zero_sub]

theorem side_eq_zero {s : ℝ} (h : |s| ≤ 1 / 2) : side s = 0 := by
  rw [abs_le] at h
  rw [side, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem profile_eq_neg_one {s : ℝ} (h : 1 / 4 ≤ s) : profile s = -1 := by
  rw [profile, smoothTransition.one_of_one_le (by linarith), mul_one, cos_pi]

theorem profile_eq_one {s : ℝ} (h : s ≤ -(1 / 4)) : profile s = 1 := by
  rw [profile, smoothTransition.zero_of_nonpos (by linarith), mul_zero, cos_zero]

theorem profile_eq_zero_iff {s : ℝ} : profile s = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by
    simp only [h, profile, mul_zero, add_zero, smoothTransition_half]
    rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]⟩
  set x : ℝ := 1 / 2 + 2 * s with hx
  have hρ₀ := smoothTransition.nonneg x
  have hρ₁ := smoothTransition.le_one x
  have hρ : smoothTransition x = 1 / 2 := by
    have h' := congrArg arccos (show cos (π * smoothTransition x) = cos (π / 2) by
      rw [cos_pi_div_two]; exact h)
    rw [arccos_cos (by positivity) (by nlinarith [pi_pos]),
      arccos_cos (by positivity) (by linarith [pi_pos])] at h'
    exact mul_left_cancel₀ pi_ne_zero (by linarith)
  have h0 : 0 < x := by
    by_contra h0
    rw [smoothTransition.zero_of_nonpos (not_lt.mp h0)] at hρ
    norm_num at hρ
  have h1 : x < 1 := by
    by_contra h1
    rw [smoothTransition.one_of_one_le (not_lt.mp h1)] at hρ
    norm_num at hρ
  have hd := smoothTransition.pos_denom x
  rw [smoothTransition, div_eq_iff hd.ne'] at hρ
  have he : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
  simp only [expNegInvGlue, not_le.mpr h0, not_le.mpr (sub_pos.mpr h1), if_false] at he
  have := inv_injective (neg_injective (exp_injective he))
  linarith

/-- Two arcs of the unit circle near the ends of a diameter, seen from a point halfway along it:
the direction determines the point. -/
theorem eq_of_collinear {s s' c c' : ℝ} (hs : 3 / 4 < s) (hs' : 3 / 4 < s')
    (h1 : s ^ 2 + c ^ 2 = 1) (h2 : s' ^ 2 + c' ^ 2 = 1)
    (h : (s - 1 / 2) * c' = (s' - 1 / 2) * c) : c = c' := by
  by_contra hne
  have h3 : (c' - c) / 2 * (s * c' + s' * c) = (c' - c) * (c' + c) := by
    linear_combination (c' ^ 2) * h1 - (c ^ 2) * h2 - (s * c' + s' * c) * h
  have h4 : (s * c' + s' * c) / 2 = c' + c :=
    mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)) (by linarith)
  by_cases hc : c = 0
  · subst hc
    rcases mul_eq_zero.mp (show (s - 1 / 2) * c' = 0 by linarith) with h' | h'
    · linarith
    · exact hne h'.symm
  · have h5 : c' * (2 - s) = -(c * (2 - s')) := by linarith
    have h6 : c * ((s' - 1 / 2) * (2 - s) + (s - 1 / 2) * (2 - s')) = 0 := by
      linear_combination (s - 1 / 2) * h5 - (2 - s) * h
    rcases mul_eq_zero.mp h6 with h' | h'
    · exact hc h'
    · have hs1 : s ≤ 1 := by nlinarith
      have hs1' : s' ≤ 1 := by nlinarith
      nlinarith

/-- The lobe of a parameter with non-zero contraction. -/
theorem abs_sin_gt {t : ℝ} (h : dipAt J t ≠ 0) : 3 / 4 < |sin (2 * π * t)| := by
  have hu := abs_lt_of_dip_ne_zero h
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * J + 1)] at hu
  have hc : |cos (2 * π * t)| < 1 / 2 := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) (by positivity : (0 : ℝ) ≤ 4 * J + 1)]
  have h1 := sin_sq_add_cos_sq (2 * π * t)
  have h2 : cos (2 * π * t) ^ 2 < (1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hc (abs_nonneg _) two_ne_zero
  by_contra h3
  have h4 : sin (2 * π * t) ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp h3) 2
  nlinarith

theorem coe_eq_of_cos_sin {s t : ℝ} (hs : sin (2 * π * s) = sin (2 * π * t))
    (hc : cos (2 * π * s) = cos (2 * π * t)) : (s : UnitAddCircle) = t := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs :
    ((2 * π * s : ℝ) : Real.Angle) = (2 * π * t : ℝ))
  refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
  simp
  refine mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_
  linear_combination hk

/-- A contracted point is not on the rest of the curve. -/
theorem contracted_ne {t : ℝ} (hq : dipAt J t ≠ 0) {s c : ℝ} (hs : s ^ 2 + c ^ 2 = 1) :
    ¬(sin (2 * π * t) * (1 - dipAt J t) + dipAt J t * side (sin (2 * π * t)) / 2 = s ∧
      (cos (2 * π * t) * (1 - dipAt J t)) ^ 2 = c ^ 2) := by
  rintro ⟨h1, h2⟩
  have ha := abs_sin_gt hq
  have hpos : 0 < dipAt J t := lt_of_le_of_ne (dip_nonneg _) (Ne.symm hq)
  have hle : dipAt J t ≤ 5 / 4 := dip_le _
  have hone := sin_sq_add_cos_sq (2 * π * t)
  have hside : sin (2 * π * t) * side (sin (2 * π * t)) = |sin (2 * π * t)| ∧
      side (sin (2 * π * t)) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne (show sin (2 * π * t) ≠ 0 from fun e => by simp [e] at ha; linarith)
      with hneg | hp
    · rw [abs_of_neg hneg] at ha ⊢
      rw [side_eq_neg_one (by linarith)]; constructor <;> ring
    · rw [abs_of_pos hp] at ha ⊢
      rw [side_eq_one ha.le]; constructor <;> ring
  set a := |sin (2 * π * t)|
  set q := dipAt J t
  have hexp : q * ((5 / 4) * q - 2 + (1 - q) * a) = 0 := by
    linear_combination
      (sin (2 * π * t) * (1 - q) + q * side (sin (2 * π * t)) / 2 + s) * h1 + h2 + hs
        - (1 - q) ^ 2 * hone - q * (1 - q) * hside.1 - (q ^ 2 / 4) * hside.2
  have hA : a ≤ 1 := abs_sin_le_one _
  rcases mul_eq_zero.mp hexp with h | h
  · exact hq h
  · rcases le_or_gt q 1 with hq1 | hq1
    · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hA)]
    · nlinarith

theorem sign_eq_of_planeX_eq {t : ℝ} (hq : dipAt J t ≠ 0) :
    (0 < sin (2 * π * t) → 3 / 8 ≤ sin (2 * π * t) * (1 - dipAt J t) +
      dipAt J t * side (sin (2 * π * t)) / 2) ∧
    (sin (2 * π * t) < 0 → sin (2 * π * t) * (1 - dipAt J t) +
      dipAt J t * side (sin (2 * π * t)) / 2 ≤ -(3 / 8)) := by
  have ha := abs_sin_gt hq
  have h0 : 0 ≤ dipAt J t := dip_nonneg _
  have h5 : dipAt J t ≤ 5 / 4 := dip_le _
  constructor <;> intro hsgn
  · rw [abs_of_pos hsgn] at ha
    rw [side_eq_one ha.le]
    rcases le_or_gt (dipAt J t) 1 with h | h
    · nlinarith [sin_le_one (2 * π * t)]
    · nlinarith [sin_le_one (2 * π * t)]
  · rw [abs_of_neg hsgn] at ha
    rw [side_eq_neg_one (by linarith)]
    rcases le_or_gt (dipAt J t) 1 with h | h
    · nlinarith [neg_one_le_sin (2 * π * t)]
    · nlinarith [neg_one_le_sin (2 * π * t)]

/-- Away from the crossing, the plane curve meets itself only at nodes of one lobe. -/
theorem coincidence {t t' : ℝ} (hx : planeX J t = planeX J t') (hy : planeY J t = planeY J t')
    (hne : (t : UnitAddCircle) ≠ t') :
    (sin (2 * π * t) = 0 ∧ sin (2 * π * t') = 0) ∨
      (dipAt J t = 1 ∧ dipAt J t' = 1 ∧ 0 < sin (2 * π * t) * sin (2 * π * t')) := by
  unfold planeX at hx
  unfold planeY at hy
  have hone := sin_sq_add_cos_sq (2 * π * t)
  have hone' := sin_sq_add_cos_sq (2 * π * t')
  by_cases hq : dipAt J t = 0 <;> by_cases hq' : dipAt J t' = 0
  · rw [hq, hq'] at hx hy
    have hs : sin (2 * π * t) = sin (2 * π * t') := by linarith
    by_cases hp : profile (sin (2 * π * t)) = 0
    · have h0 := profile_eq_zero_iff.mp hp
      exact Or.inl ⟨h0, hs ▸ h0⟩
    · refine absurd (coe_eq_of_cos_sin hs (mul_right_cancel₀ hp ?_)) hne
      rw [← hs] at hy
      linarith
  · exfalso
    refine contracted_ne hq' hone ⟨by rw [hq] at hx; linarith, ?_⟩
    have hsgn := sign_eq_of_planeX_eq hq'
    have ha := abs_sin_gt hq'
    rw [hq, sub_zero, mul_one] at hy
    have hX : sin (2 * π * t) = sin (2 * π * t') * (1 - dipAt J t') +
        dipAt J t' * side (sin (2 * π * t')) / 2 := by rw [hq] at hx; linarith
    rcases lt_or_gt_of_ne (show sin (2 * π * t') ≠ 0 from fun e => by simp [e] at ha; linarith)
      with h | h
    · rw [abs_of_neg h] at ha
      rw [profile_eq_one (by linarith [hsgn.2 h]), profile_eq_one (by linarith)] at hy
      linear_combination (-(cos (2 * π * t) + cos (2 * π * t') * (1 - dipAt J t'))) * hy
    · rw [abs_of_pos h] at ha
      rw [profile_eq_neg_one (by linarith [hsgn.1 h]), profile_eq_neg_one (by linarith)] at hy
      linear_combination (cos (2 * π * t) + cos (2 * π * t') * (1 - dipAt J t')) * hy
  · exfalso
    refine contracted_ne hq hone' ⟨by rw [hq'] at hx; linarith, ?_⟩
    have hsgn := sign_eq_of_planeX_eq hq
    have ha := abs_sin_gt hq
    rw [hq', sub_zero, mul_one] at hy
    have hX : sin (2 * π * t') = sin (2 * π * t) * (1 - dipAt J t) +
        dipAt J t * side (sin (2 * π * t)) / 2 := by rw [hq'] at hx; linarith
    rcases lt_or_gt_of_ne (show sin (2 * π * t) ≠ 0 from fun e => by simp [e] at ha; linarith)
      with h | h
    · rw [abs_of_neg h] at ha
      rw [profile_eq_one (s := sin (2 * π * t')) (by linarith [hsgn.2 h]),
        profile_eq_one (by linarith)] at hy
      linear_combination (cos (2 * π * t') + cos (2 * π * t) * (1 - dipAt J t)) * hy
    · rw [abs_of_pos h] at ha
      rw [profile_eq_neg_one (s := sin (2 * π * t')) (by linarith [hsgn.1 h]),
        profile_eq_neg_one (by linarith)] at hy
      linear_combination (-(cos (2 * π * t') + cos (2 * π * t) * (1 - dipAt J t))) * hy
  · have ha := abs_sin_gt hq
    have ha' := abs_sin_gt hq'
    have hs := sign_eq_of_planeX_eq hq
    have hs' := sign_eq_of_planeX_eq hq'
    right
    rcases lt_or_gt_of_ne (show sin (2 * π * t) ≠ 0 from fun e => by simp [e] at ha; linarith)
      with h | h <;>
      rcases lt_or_gt_of_ne (show sin (2 * π * t') ≠ 0 from fun e => by simp [e] at ha'; linarith)
        with h' | h'
    · rw [abs_of_neg h] at ha
      rw [abs_of_neg h'] at ha'
      rw [side_eq_neg_one (by linarith), side_eq_neg_one (by linarith)] at hx
      rw [profile_eq_one (by linarith), profile_eq_one (by linarith)] at hy
      by_cases h1 : dipAt J t = 1
      · rw [h1] at hx
        rcases mul_eq_zero.mp (show (1 - dipAt J t') * (sin (2 * π * t') + 1 / 2) = 0 by linarith)
          with e | e
        · exact ⟨h1, by linarith, by nlinarith⟩
        · linarith
      · refine absurd ?_ hne
        have hcc : cos (2 * π * t) = cos (2 * π * t') := by
          refine eq_of_collinear (s := -sin (2 * π * t)) (s' := -sin (2 * π * t')) ha ha'
            (by rw [neg_sq]; exact hone) (by rw [neg_sq]; exact hone') ?_
          refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h1)) ?_
          linear_combination (-cos (2 * π * t') / 2) * hx - (-sin (2 * π * t') - 1 / 2) * hy
        refine coe_eq_of_cos_sin ?_ hcc
        rw [hcc] at hone
        have hsq : (sin (2 * π * t) - sin (2 * π * t')) *
            (sin (2 * π * t) + sin (2 * π * t')) = 0 := by linear_combination hone - hone'
        rcases mul_eq_zero.mp hsq with e | e <;> linarith
    · linarith [hs.2 h, hs'.1 h']
    · linarith [hs.1 h, hs'.2 h']
    · rw [abs_of_pos h] at ha
      rw [abs_of_pos h'] at ha'
      rw [side_eq_one ha.le, side_eq_one ha'.le] at hx
      rw [profile_eq_neg_one (by linarith), profile_eq_neg_one (by linarith)] at hy
      by_cases h1 : dipAt J t = 1
      · rw [h1] at hx
        rcases mul_eq_zero.mp (show (1 - dipAt J t') * (sin (2 * π * t') - 1 / 2) = 0 by linarith)
          with e | e
        · exact ⟨h1, by linarith, by nlinarith⟩
        · linarith
      · refine absurd ?_ hne
        have hcc : cos (2 * π * t) = cos (2 * π * t') := by
          refine eq_of_collinear ha ha' hone hone' ?_
          refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h1)) ?_
          linear_combination (cos (2 * π * t') / 2) * hx + (sin (2 * π * t') - 1 / 2) * hy
        refine coe_eq_of_cos_sin ?_ hcc
        rw [hcc] at hone
        have hsq : (sin (2 * π * t) - sin (2 * π * t')) *
            (sin (2 * π * t) + sin (2 * π * t')) = 0 := by linear_combination hone - hone'
        rcases mul_eq_zero.mp hsq with e | e <;> linarith

/-! ### Smoothness and velocities -/

theorem contDiff_dip : ContDiff ℝ ∞ (dip J) :=
  ((smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)).mul
    (contDiff_const.sub ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _)))

theorem contDiff_side : ContDiff ℝ ∞ side :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_cos.comp (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id))))

theorem contDiff_dipAt : ContDiff ℝ ∞ (dipAt J) :=
  contDiff_dip.comp (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id)))

theorem contDiff_planeX : ContDiff ℝ ∞ (planeX J) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => sin (2 * π * t) :=
    contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.add (contDiff_const.mul ((hs.mul (contDiff_const.sub contDiff_dipAt)).add
    ((contDiff_dipAt.mul (contDiff_side.comp hs)).div_const 2)))

theorem contDiff_planeY : ContDiff ℝ ∞ (planeY J) :=
  ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub contDiff_dipAt)).mul
      (contDiff_profile.comp (contDiff_sin.comp (contDiff_const.mul contDiff_id)))

theorem periodic_planeX : Periodic (planeX J) 1 := fun t => by
  simp [planeX, dipAt, mul_add]

theorem periodic_planeY : Periodic (planeY J) 1 := fun t => by
  simp [planeY, dipAt, mul_add]

theorem hasDerivAt_dipAt (t : ℝ) : HasDerivAt (dipAt J) (deriv (dipAt J) t) t :=
  (contDiff_dipAt.differentiable (by simp) t).hasDerivAt

theorem deriv_dipAt_eq_zero {t : ℝ} (h : dipAt J t = 0) : deriv (dipAt J) t = 0 :=
  IsLocalMin.deriv_eq_zero <| Filter.Eventually.of_forall fun u => by
    rw [h]; exact dip_nonneg _

/-- The velocity in a lobe, whose sign is `σ`. -/
theorem hasDerivAt_lobe {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 3 / 4 < σ * sin (2 * π * t)) :
    HasDerivAt (planeX J) (2 * (cos (2 * π * t) * (2 * π) * (1 - dipAt J t) +
      sin (2 * π * t) * -deriv (dipAt J) t + deriv (dipAt J) t * σ / 2)) t ∧
    HasDerivAt (planeY J) (-σ * (-sin (2 * π * t) * (2 * π) * (1 - dipAt J t) +
      cos (2 * π * t) * -deriv (dipAt J) t)) t := by
  have hc : Continuous fun u : ℝ => σ * sin (2 * π * u) := by fun_prop
  have hev : ∀ᶠ u in 𝓝 t, 3 / 4 < σ * sin (2 * π * u) :=
    hc.continuousAt.eventually (lt_mem_nhds h)
  have hside : ∀ᶠ u in 𝓝 t, side (sin (2 * π * u)) = σ ∧ profile (sin (2 * π * u)) = -σ := by
    filter_upwards [hev] with u hu
    rcases hσ with rfl | rfl
    · exact ⟨side_eq_one (by linarith), profile_eq_neg_one (by linarith)⟩
    · exact ⟨side_eq_neg_one (by linarith),
        by rw [profile_eq_one (by linarith), neg_neg]⟩
  have hq := hasDerivAt_dipAt (J := J) t
  constructor
  · refine ((((hasDerivAt_two_pi_mul t).sin.mul (hq.const_sub 1)).add
      ((hq.mul_const σ).div_const 2)).const_mul 2 |>.const_add (1 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [hside] with u hu
    simp [planeX, hu.1]
  · refine ((((hasDerivAt_two_pi_mul t).cos.mul (hq.const_sub 1))).const_mul (-σ)
      ).congr_of_eventuallyEq ?_
    filter_upwards [hside] with u hu
    simp [planeY, hu.2]
    ring

theorem exists_lobe {t : ℝ} (h : dipAt J t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 3 / 4 < σ * sin (2 * π * t) := by
  have ha := abs_sin_gt h
  rcases le_total 0 (sin (2 * π * t)) with hs | hs
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg hs] at ha; linarith⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos hs] at ha; linarith⟩

theorem deriv_dipAt_ne_zero (hJ : 0 < J) {t : ℝ} (h : dipAt J t = 1) :
    deriv (dipAt J) t ≠ 0 := by
  obtain ⟨hcos, hu⟩ := (dip_eq_one_iff hJ).1 h
  set u := (4 * (J : ℝ) + 1) * cos (2 * π * t) with hudef
  have hw : window J u = 1 := window_eq_one hJ hu
  have hmax : deriv (window J) u = 0 :=
    IsLocalMax.deriv_eq_zero <| Filter.Eventually.of_forall fun v => by
      rw [hw]; exact window_le_one v
  have hwd : Differentiable ℝ (window J) :=
    ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)).differentiable (by simp)
  have hd : HasDerivAt (dip J) (π * sin (π * u) / 4) u := by
    have h2 : HasDerivAt (fun v : ℝ => 1 - cos (π * v) / 4) (π * sin (π * u) / 4) u := by
      have h3 := ((((hasDerivAt_id u).const_mul π).cos).div_const 4).const_sub 1
      simp only [id_eq, mul_one] at h3
      exact h3.congr_deriv (by ring)
    have h4 := (hwd u).hasDerivAt.mul h2
    rw [hmax, hw, zero_mul, one_mul, zero_add] at h4
    exact h4
  have h5 : HasDerivAt (dipAt J) (π * sin (π * u) / 4 *
      ((4 * (J : ℝ) + 1) * (-sin (2 * π * t) * (2 * π)))) t :=
    hd.comp t ((hasDerivAt_two_pi_mul t).cos.const_mul (4 * (J : ℝ) + 1))
  rw [h5.deriv]
  have hs : sin (π * u) ≠ 0 := fun e => by
    have := sin_sq_add_cos_sq (π * u)
    simp [e, hcos] at this
  have ha := abs_sin_gt (J := J) (t := t) (by rw [h]; exact one_ne_zero)
  have hst : sin (2 * π * t) ≠ 0 := fun e => by simp [e] at ha; linarith
  have : (4 * (J : ℝ) + 1) ≠ 0 := by positivity
  simp [hs, hst, this, pi_ne_zero]

/-- The plane curve is regular. -/
theorem regular (hJ : 0 < J) (t : ℝ) :
    deriv (planeX J) t ≠ 0 ∨ deriv (planeY J) t ≠ 0 := by
  have hone := sin_sq_add_cos_sq (2 * π * t)
  by_cases hq : dipAt J t = 0
  · have hq' := deriv_dipAt_eq_zero hq
    have hd := hasDerivAt_dipAt (J := J) t
    have hsd := (contDiff_side.differentiable (by simp) (sin (2 * π * t))).hasDerivAt.comp t
      (hasDerivAt_two_pi_mul t).sin
    have hpd := (contDiff_profile.differentiable (by simp) (sin (2 * π * t))).hasDerivAt.comp t
      (hasDerivAt_two_pi_mul t).sin
    have hX : HasDerivAt (planeX J) (2 * (cos (2 * π * t) * (2 * π))) t := by
      refine ((((hasDerivAt_two_pi_mul t).sin.mul (hd.const_sub 1)).add
        ((hd.mul hsd).div_const 2)).const_mul 2 |>.const_add (1 / 2)).congr_deriv ?_
      simp [hq, hq']
    have hY : HasDerivAt (planeY J) (-sin (2 * π * t) * (2 * π) * profile (sin (2 * π * t)) +
        cos (2 * π * t) * (deriv profile (sin (2 * π * t)) * (cos (2 * π * t) * (2 * π)))) t := by
      refine ((((hasDerivAt_two_pi_mul t).cos.mul (hd.const_sub 1))).mul hpd).congr_deriv ?_
      simp [hq, hq']
    rw [hX.deriv, hY.deriv]
    by_cases hc : cos (2 * π * t) = 0
    · right
      rw [hc] at hone ⊢
      have hp : profile (sin (2 * π * t)) ≠ 0 := fun e => by
        simp [profile_eq_zero_iff.1 e] at hone
      have hs : sin (2 * π * t) ≠ 0 := fun e => by simp [e] at hone
      simp [hp, hs, pi_ne_zero]
    · left; simp [hc, pi_ne_zero]
  · obtain ⟨σ, hσ, hσs⟩ := exists_lobe hq
    obtain ⟨hX, hY⟩ := hasDerivAt_lobe (J := J) hσ hσs
    rw [hX.deriv, hY.deriv]
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
    have h2' : -sin (2 * π * t) * (2 * π) * (1 - dipAt J t) +
        cos (2 * π * t) * -deriv (dipAt J) t = 0 := by
      rcases mul_eq_zero.mp h2 with e | e
      · rw [neg_eq_zero] at e; simp [e] at hσ2
      · exact e
    have hd : deriv (dipAt J) t * (1 - σ * sin (2 * π * t) / 2) = 0 := by
      linear_combination (-sin (2 * π * t) / 2) * h1 - cos (2 * π * t) * h2' -
        deriv (dipAt J) t * hone
    have hd0 : deriv (dipAt J) t = 0 := by
      rcases mul_eq_zero.mp hd with e | e
      · exact e
      · rcases hσ with rfl | rfl
        · linarith [sin_le_one (2 * π * t)]
        · linarith [neg_one_le_sin (2 * π * t)]
    rw [hd0] at h1 h2'
    have h3 : 2 * π * (1 - dipAt J t) = 0 := by
      linear_combination (cos (2 * π * t) / 2) * h1 - sin (2 * π * t) * h2' -
        2 * π * (1 - dipAt J t) * hone
    exact deriv_dipAt_ne_zero hJ
      (by linarith [(mul_eq_zero.mp h3).resolve_left (by positivity)]) hd0

/-- Two different nodes of one lobe are passed in independent directions. -/
theorem cross_ne_zero_node (hJ : 0 < J) {t t' : ℝ} (h : dipAt J t = 1) (h' : dipAt J t' = 1)
    (hs : 0 < sin (2 * π * t) * sin (2 * π * t')) (hne : (t : UnitAddCircle) ≠ t') :
    deriv (planeX J) t * deriv (planeY J) t' - deriv (planeY J) t * deriv (planeX J) t' ≠ 0 := by
  obtain ⟨σ, hσ, hσs⟩ := exists_lobe (J := J) (t := t) (by rw [h]; exact one_ne_zero)
  obtain ⟨σ', hσ', hσs'⟩ := exists_lobe (J := J) (t := t') (by rw [h']; exact one_ne_zero)
  obtain rfl : σ = σ' := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | nlinarith
  obtain ⟨hX, hY⟩ := hasDerivAt_lobe (J := J) hσ hσs
  obtain ⟨hX', hY'⟩ := hasDerivAt_lobe (J := J) hσ hσs'
  rw [hX.deriv, hY.deriv, hX'.deriv, hY'.deriv, h, h']
  set a := deriv (dipAt J) t
  set a' := deriv (dipAt J) t'
  have ha : a ≠ 0 := deriv_dipAt_ne_zero hJ h
  have ha' : a' ≠ 0 := deriv_dipAt_ne_zero hJ h'
  intro e
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have e' : a * a' * ((σ * sin (2 * π * t) - 1 / 2) * cos (2 * π * t') -
      (σ * sin (2 * π * t') - 1 / 2) * cos (2 * π * t)) = 0 := by
    linear_combination (-1 / 2 : ℝ) * e +
      (1 / 2) * a * a' * (cos (2 * π * t') - cos (2 * π * t)) * hσ2
  have hk := (mul_eq_zero.mp e').resolve_left (mul_ne_zero ha ha')
  have hc : cos (2 * π * t) = cos (2 * π * t') := by
    refine eq_of_collinear hσs hσs' ?_ ?_ (sub_eq_zero.mp hk)
    · linear_combination sin_sq_add_cos_sq (2 * π * t) + sin (2 * π * t) ^ 2 * hσ2
    · linear_combination sin_sq_add_cos_sq (2 * π * t') + sin (2 * π * t') ^ 2 * hσ2
  refine hne (coe_eq_of_cos_sin ?_ hc)
  rw [hc] at hk
  have hne' : cos (2 * π * t') = 0 ∨ σ * (sin (2 * π * t) - sin (2 * π * t')) = 0 := by
    rcases mul_eq_zero.mp (show cos (2 * π * t') *
      (σ * (sin (2 * π * t) - sin (2 * π * t'))) = 0 by linear_combination hk) with e | e
    · exact Or.inl e
    · exact Or.inr e
  rcases hne' with e0 | e0
  · have h1 := sin_sq_add_cos_sq (2 * π * t)
    have h2 := sin_sq_add_cos_sq (2 * π * t')
    rw [hc, e0] at h1
    rw [e0] at h2
    have hh : (sin (2 * π * t) - sin (2 * π * t')) *
        (sin (2 * π * t) + sin (2 * π * t')) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp hh with e1 | e1
    · linarith
    · nlinarith
  · rcases mul_eq_zero.mp e0 with e1 | e1
    · simp [e1] at hσ2
    · linarith

theorem dipAt_eq_zero_of_slab {t : ℝ} (h0 : 0 < planeX J t) (h1 : planeX J t < 1) :
    dipAt J t = 0 := by
  by_contra hq
  have hs := sign_eq_of_planeX_eq hq
  have ha := abs_sin_gt hq
  unfold planeX at h0 h1
  rcases lt_or_gt_of_ne (show sin (2 * π * t) ≠ 0 from fun e => by simp [e] at ha; linarith)
    with h | h
  · linarith [hs.2 h]
  · linarith [hs.1 h]

theorem dipAt_eq_zero_of_sin_eq_zero {t : ℝ} (h : sin (2 * π * t) = 0) : dipAt J t = 0 := by
  by_contra hq
  have := abs_sin_gt hq
  rw [h, abs_zero] at this
  linarith

theorem deriv_smoothTransition_half : deriv smoothTransition (1 / 2) = 2 := by
  have he : smoothTransition =ᶠ[𝓝 (1 / 2)]
      fun x => exp (-x⁻¹) / (exp (-x⁻¹) + exp (-(1 - x)⁻¹)) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 < 1 by norm_num)] with x hx
    simp [smoothTransition, expNegInvGlue, not_le.mpr hx.1, not_le.mpr (sub_pos.mpr hx.2)]
  rw [he.deriv_eq]
  have h1 : HasDerivAt (fun x : ℝ => exp (-x⁻¹)) (exp (-(1 / 2 : ℝ)⁻¹) * 4) (1 / 2) :=
    ((hasDerivAt_inv (by norm_num)).neg.exp).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => exp (-(1 - x)⁻¹)) (exp (-(1 / 2 : ℝ)⁻¹) * -4) (1 / 2) :=
    ((((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).inv (by norm_num)).neg.exp).congr_deriv
      (by norm_num)
  refine ((h1.div (h1.add h2) (add_pos (exp_pos _) (exp_pos _)).ne').deriv).trans ?_
  simp only [Pi.add_apply]
  norm_num
  field_simp
  ring

/-- The two branches through the crossing rise to the same side, in opposite directions. -/
theorem crossing_velocity :
    deriv (planeX J) 0 = 4 * π ∧ deriv (planeX J) (1 / 2) = -(4 * π) ∧
      deriv (planeY J) 0 = -(8 * π ^ 2) ∧ deriv (planeY J) (1 / 2) = -(8 * π ^ 2) := by
  have hp : HasDerivAt profile (-(4 * π)) 0 := by
    have hd : HasDerivAt smoothTransition 2 (1 / 2) := by
      have := ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
        (1 / 2)).hasDerivAt
      rwa [deriv_smoothTransition_half] at this
    have hlin : HasDerivAt (fun s : ℝ => 1 / 2 + 2 * s) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (1 / 2 : ℝ)
    have hcomp : HasDerivAt (fun s : ℝ => smoothTransition (1 / 2 + 2 * s)) (2 * 2) 0 :=
      HasDerivAt.comp (h₂ := smoothTransition) (h := fun s : ℝ => 1 / 2 + 2 * s) (0 : ℝ)
        (by simpa using hd) hlin
    have hfin := (hcomp.const_mul π).cos
    have : π * smoothTransition (1 / 2 + 2 * 0) = π / 2 := by
      rw [mul_zero, add_zero, smoothTransition_half]; ring
    rw [this, sin_pi_div_two] at hfin
    exact hfin.congr_deriv (by ring)
  have key : ∀ t, sin (2 * π * t) = 0 → HasDerivAt (planeX J) (2 * (cos (2 * π * t) * (2 * π))) t ∧
      HasDerivAt (planeY J)
        (cos (2 * π * t) * (-(4 * π) * (cos (2 * π * t) * (2 * π)))) t := by
    intro t ht
    have hq := dipAt_eq_zero_of_sin_eq_zero (J := J) ht
    have hq' := deriv_dipAt_eq_zero hq
    have hd := hasDerivAt_dipAt (J := J) t
    have hsd := (contDiff_side.differentiable (by simp) (sin (2 * π * t))).hasDerivAt.comp t
      (hasDerivAt_two_pi_mul t).sin
    have hpd := (show HasDerivAt profile (-(4 * π)) (sin (2 * π * t)) by rw [ht]; exact hp).comp t
      (hasDerivAt_two_pi_mul t).sin
    constructor
    · refine ((((hasDerivAt_two_pi_mul t).sin.mul (hd.const_sub 1)).add
        ((hd.mul hsd).div_const 2)).const_mul 2 |>.const_add (1 / 2)).congr_deriv ?_
      simp [hq, hq']
    · refine ((((hasDerivAt_two_pi_mul t).cos.mul (hd.const_sub 1))).mul hpd).congr_deriv ?_
      simp [hq, hq', ht]
  obtain ⟨a0, b0⟩ := key 0 (by simp)
  have h12 : 2 * π * (1 / 2 : ℝ) = π := by ring
  obtain ⟨a1, b1⟩ := key (1 / 2) (by rw [h12]; exact sin_pi)
  rw [a0.deriv, a1.deriv, b0.deriv, b1.deriv, h12, cos_pi, mul_zero, cos_zero]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### The nodes -/

theorem nodeValue_bounds (hJ : 0 < J) (i : Fin (4 * J)) :
    |nodeValue J i| ≤ 2 * J - 1 / 2 ∧ -1 < nodeValue J i / (4 * J + 1) ∧
      nodeValue J i / (4 * J + 1) < 1 := by
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ 4 * J := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  refine ⟨by rw [abs_le, nodeValue]; constructor <;> linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity), nodeValue]; linarith
  · rw [div_lt_iff₀ (by positivity), nodeValue]; linarith

theorem node_spec (hJ : 0 < J) (right : Bool) (i : Fin (4 * J)) :
    (if right then 0 else 1 / 2 : ℝ) < node J right i ∧
      node J right i < (if right then 1 / 2 else 1 : ℝ) ∧ dipAt J (node J right i) = 1 := by
  obtain ⟨hb, hl, hu⟩ := nodeValue_bounds hJ i
  have h0 : 0 < arccos (nodeValue J i / (4 * J + 1)) / (2 * π) :=
    div_pos (arccos_pos.2 hu) (by positivity)
  have h1 : arccos (nodeValue J i / (4 * J + 1)) / (2 * π) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [arccos_lt_pi.2 hl]
  have hcos : cos (π * nodeValue J i) = 0 :=
    Real.cos_eq_zero_iff.2 ⟨2 * (J : ℤ) - 1 - (i : ℕ), by rw [nodeValue]; push_cast; ring⟩
  cases right <;> simp only [node, Bool.false_eq_true, if_false, if_true]
  · refine ⟨by linarith, by linarith, (dip_eq_one_iff hJ).2 ?_⟩
    rw [show 2 * π * (1 / 2 + arccos (nodeValue J i / (4 * J + 1)) / (2 * π)) =
        arccos (nodeValue J i / (4 * J + 1)) + π by field_simp; ring, cos_add_pi,
      cos_arccos hl.le hu.le,
      show (4 * (J : ℝ) + 1) * -(nodeValue J i / (4 * J + 1)) = -nodeValue J i by field_simp,
      mul_neg, cos_neg, abs_neg]
    exact ⟨hcos, hb⟩
  · refine ⟨by linarith, by linarith, (dip_eq_one_iff hJ).2 ?_⟩
    rw [show 2 * π * (0 + arccos (nodeValue J i / (4 * J + 1)) / (2 * π)) =
        arccos (nodeValue J i / (4 * J + 1)) by field_simp; ring,
      cos_arccos hl.le hu.le,
      show (4 * (J : ℝ) + 1) * (nodeValue J i / (4 * J + 1)) = nodeValue J i by field_simp]
    exact ⟨hcos, hb⟩

theorem node_strictMono (hJ : 0 < J) (right : Bool) : StrictMono (node J right) := by
  intro i j hij
  obtain ⟨-, hl, hu⟩ := nodeValue_bounds hJ i
  obtain ⟨-, hl', hu'⟩ := nodeValue_bounds hJ j
  have hlt : nodeValue J j / (4 * J + 1) < nodeValue J i / (4 * J + 1) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simp only [nodeValue]
    linarith
  have := strictAntiOn_arccos ⟨hl'.le, hu'.le⟩ ⟨hl.le, hu.le⟩ hlt
  simp only [node]
  gcongr

theorem exists_node (hJ : 0 < J) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : dipAt J t = 1) :
    ∃ right i, t = node J right i := by
  obtain ⟨hcos, hb⟩ := (dip_eq_one_iff hJ).1 h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos
  have hu : (4 * (J : ℝ) + 1) * cos (2 * π * t) = k + 1 / 2 :=
    mul_left_cancel₀ pi_ne_zero (by rw [hk]; ring)
  rw [hu, abs_le] at hb
  have hk1 : -(2 * (J : ℤ)) ≤ k := by
    have : -(2 * (J : ℝ)) ≤ k := by linarith
    exact_mod_cast this
  have hk2 : k + 1 ≤ 2 * (J : ℤ) := by
    have : (k : ℝ) + 1 ≤ 2 * (J : ℝ) := by linarith
    exact_mod_cast this
  by_cases hhalf : t ≤ 1 / 2
  · refine ⟨true, ⟨(2 * (J : ℤ) - 1 - k).toNat, by omega⟩, ?_⟩
    have hc : (((2 * (J : ℤ) - 1 - k).toNat : ℕ) : ℝ) = 2 * J - 1 - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    simp only [node, nodeValue, if_true]
    rw [hc, show (2 * (J : ℝ) - 1 / 2 - (2 * J - 1 - k)) = k + 1 / 2 by ring, ← hu,
      mul_div_cancel_left₀ _ (by positivity),
      arccos_cos (by nlinarith [ht.1, pi_pos]) (by nlinarith [pi_pos])]
    field_simp
    ring
  · refine ⟨false, ⟨(2 * (J : ℤ) + k).toNat, by omega⟩, ?_⟩
    have hc : (((2 * (J : ℤ) + k).toNat : ℕ) : ℝ) = 2 * J + k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    simp only [node, nodeValue, Bool.false_eq_true, if_false]
    rw [hc, show (2 * (J : ℝ) - 1 / 2 - (2 * J + k)) =
      (4 * (J : ℝ) + 1) * cos (2 * π * t - π) by rw [cos_sub_pi]; linarith,
      mul_div_cancel_left₀ _ (by positivity),
      arccos_cos (by nlinarith [pi_pos]) (by nlinarith [ht.2, pi_pos])]
    field_simp
    ring

end Canon.TwoLobe
