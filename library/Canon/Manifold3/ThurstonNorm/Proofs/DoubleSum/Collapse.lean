/-
The collapse of a map to the circle into a window about one.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Compress
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# The collapse of a map to the circle into a window about one

Outside the window of turns of absolute value less than `w` the collapsed map is one; inside it
goes once round with the profile `smoothTransition ((t + w) / (2w))`. It is the map turned by a
smooth function of its value, so it is in the same class. At the turns of absolute value `c w`
it is `i` or `-i`.

## Main definitions

* `Manifold3.DoubleSum.windowStep`, `Manifold3.DoubleSum.collapse`, `Manifold3.DoubleSum.collapsed`

## Main results

* `Manifold3.DoubleSum.collapsed_eq_exp`, `Manifold3.DoubleSum.collapsed_eq_one`
* `Manifold3.DoubleSum.exists_quarterWidth`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

/-- The step from zero to one in the window of half width `w`. -/
def windowStep (w t : ℝ) : ℝ := smoothTransition ((t + w) / (2 * w))

/-- The step of a window vanishes before it. -/
theorem windowStep_of_le {w t : ℝ} (hw : 0 < w) (h : t ≤ -w) : windowStep w t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The step of a window is one after it. -/
theorem windowStep_of_ge {w t : ℝ} (hw : 0 < w) (h : w ≤ t) : windowStep w t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step of a window takes values in `[0, 1]`. -/
theorem windowStep_mem {w t : ℝ} : windowStep w t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Reflecting the time reflects the step of a window about one half. -/
theorem windowStep_neg (w : ℝ) (hw : w ≠ 0) (t : ℝ) : windowStep w (-t) = 1 - windowStep w t := by
  rw [windowStep, windowStep, ← smoothTransition_one_sub]
  congr 1
  field_simp
  ring

/-- The step of a window increases strictly inside it. -/
theorem strictMonoOn_windowStep {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (windowStep w) (Icc (-w) w) := fun x hx y hy hxy => by
  refine smoothTransition_strictMonoOn ⟨?_, ?_⟩ ⟨?_, ?_⟩
    ((div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith))
  · exact div_nonneg (by linarith [hx.1]) (by linarith)
  · exact (div_le_one (by linarith)).2 (by linarith [hx.2])
  · exact div_nonneg (by linarith [hy.1]) (by linarith)
  · exact (div_le_one (by linarith)).2 (by linarith [hy.2])

/-- The step of a window is smooth. -/
theorem contDiff_windowStep (w : ℝ) : ContDiff ℝ ∞ (windowStep w) :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

/-- The derivative of the step of a window. -/
theorem hasDerivAt_windowStep (w t : ℝ) :
    HasDerivAt (windowStep w) (deriv smoothTransition ((t + w) / (2 * w)) / (2 * w)) t := by
  have h := HasDerivAt.comp t
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) ((t + w) / (2 * w))).hasDerivAt
    (((hasDerivAt_id t).add_const w).div_const (2 * w))
  exact h.congr_deriv (by ring)

/-- Inside the window the step has positive derivative. -/
theorem deriv_windowStep_pos {w t : ℝ} (ht : |t| < w) :
    0 < deriv smoothTransition ((t + w) / (2 * w)) / (2 * w) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hw : (0 : ℝ) < 2 * w := by linarith
  exact div_pos (deriv_smoothTransition_pos (div_pos (by linarith) hw)
    ((div_lt_one hw).2 (by linarith))) hw

/-- The profile is a quarter turn from one at turns of a fixed fraction of the half width. -/
theorem exists_quarterWidth {w : ℝ} (hw : 0 < w) : ∃ c ∈ Ioo 0 w, windowStep w c = 3 / 4 ∧
    windowStep w (-c) = 1 / 4 ∧
    ∀ t, windowStep w t ∈ Ioo (1 / 4 : ℝ) (3 / 4) ↔ |t| < c := by
  have h0 : windowStep w 0 = 1 / 2 := by
    rw [windowStep, zero_add, show w / (2 * w) = 1 / 2 by field_simp, smoothTransition_half]
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hw.le
    (contDiff_windowStep w).continuous.continuousOn
    (show (3 / 4 : ℝ) ∈ Icc (windowStep w 0) (windowStep w w) by
      rw [h0, windowStep_of_ge hw le_rfl]; constructor <;> norm_num)
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 fun e => by rw [← e, h0] at hcv; norm_num at hcv
  have hcw : c < w := lt_of_le_of_ne hc.2 fun e => by
    rw [e, windowStep_of_ge hw le_rfl] at hcv; norm_num at hcv
  have hneg : windowStep w (-c) = 1 / 4 := by rw [windowStep_neg w hw.ne', hcv]; norm_num
  refine ⟨c, ⟨hc0, hcw⟩, hcv, hneg, fun t => ?_⟩
  have hm := strictMonoOn_windowStep hw
  have hcm : c ∈ Icc (-w) w := ⟨by linarith, hcw.le⟩
  have hcm' : -c ∈ Icc (-w) w := ⟨by linarith, by linarith⟩
  rcases le_or_gt t (-w) with h1 | h1
  · rw [windowStep_of_le hw h1]
    exact ⟨fun h => absurd h.1 (by norm_num), fun h => absurd (abs_lt.1 h).1 (by linarith)⟩
  rcases le_or_gt w t with h2 | h2
  · rw [windowStep_of_ge hw h2]
    exact ⟨fun h => absurd h.2 (by norm_num), fun h => absurd (abs_lt.1 h).2 (by linarith)⟩
  have ht : t ∈ Icc (-w) w := ⟨h1.le, h2.le⟩
  rw [mem_Ioo, ← hneg, ← hcv, hm.lt_iff_lt hcm' ht, hm.lt_iff_lt ht hcm, abs_lt]

/-- The exponent by which a point of the circle is turned into the window. -/
def collapse (w : ℝ) (z : ℂ) : ℝ :=
  smoothTransition (4 * z.re - 1) * (windowStep w (nearTurn z) - nearTurn z) +
    (1 - smoothTransition (4 * z.re - 1)) * (1 - farTurn (turnWidth w) z)

/-- The collapsing angle is smooth. -/
theorem contDiff_collapse (w : ℝ) : ContDiff ℝ ∞ (collapse w) := by
  have hμ : ContDiff ℝ ∞ fun z : ℂ => smoothTransition (4 * z.re - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)
  exact (hμ.mul (((contDiff_windowStep w).comp contDiff_nearTurn).sub contDiff_nearTurn)).add
    ((contDiff_const.sub hμ).mul (contDiff_const.sub (contDiff_farTurn _)))

/-- The half width of a window is small. -/
def IsWindow (w : ℝ) : Prop := 0 < w ∧ w ≤ 1 / 40

/-- Where the real part is at most one half the turn is outside the window. -/
theorem IsWindow.lt_abs_nearTurn {w : ℝ} (hw : IsWindow w) {z : ℂ} (hz : ‖z‖ = 1)
    (h1 : 1 / 4 ≤ z.re) (h2 : z.re ≤ 7 / 8) : w < |nearTurn z| := by
  by_contra hle
  have hb : |2 * π * nearTurn z| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_pos two_pi_pos]
    nlinarith [mul_le_mul pi_lt_four.le ((not_lt.1 hle).trans hw.2) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 4)]
  have hre : z.re = cos (2 * π * nearTurn z) := by
    rw [nearTurn_eq h1]
    conv_lhs => rw [← exp_signedTurn hz (by linarith)]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * nearTurn z),
    sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]

/-- Near one the collapsing angle is the step less the turn. -/
theorem IsWindow.collapse_eq {w : ℝ} (hw : IsWindow w) {z : ℂ} (hz : ‖z‖ = 1)
    (h : 1 / 4 ≤ z.re) : collapse w z = windowStep w (nearTurn z) - nearTurn z := by
  rcases le_or_gt (1 / 2) z.re with h2 | h2
  · rw [collapse, smoothTransition.one_of_one_le (by linarith)]; ring
  have hne : z ≠ 1 := fun e => by rw [e, Complex.one_re] at h2; norm_num at h2
  have hlt := hw.lt_abs_nearTurn hz h (by linarith)
  obtain ⟨n, hn⟩ := (exp_two_pi_eq_iff (s := sheetTurn z) (t := nearTurn z)).1 (Subtype.ext (by
    rw [exp_sheetTurn hz hne, nearTurn_eq h, exp_signedTurn hz (by linarith)]))
  obtain ⟨hs0, hs1⟩ := sheetTurn_mem_Ioo z
  obtain ⟨ht0, ht1⟩ : nearTurn z ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
    rw [nearTurn_eq h]; exact signedTurn_mem_Ioo z
  have hfar : farTurn (turnWidth w) z = sheetTurn z := by
    refine farTurn_eq (turnWidth_pos hw.1 (by linarith [hw.2])) hz ?_
    rw [normSq_sub_one hz, turnWidth]
    have hb : |2 * π * w| ≤ 1 / 5 := by
      rw [abs_of_pos (mul_pos two_pi_pos hw.1)]
      nlinarith [mul_le_mul pi_lt_four.le hw.2 hw.1.le (by norm_num : (0 : ℝ) ≤ 4)]
    nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w),
      sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
  have key : 1 - farTurn (turnWidth w) z = windowStep w (nearTurn z) - nearTurn z := by
    rw [hfar]
    have hn' : (-1 : ℝ) < n ∧ (n : ℝ) < 2 := ⟨by linarith, by linarith⟩
    have h3 : (-1 : ℤ) < n := by exact_mod_cast hn'.1
    have h4 : n < (2 : ℤ) := by exact_mod_cast hn'.2
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rw [Int.cast_zero, add_zero] at hn
      rw [windowStep_of_ge hw.1 (by
        rw [abs_of_pos (by linarith : 0 < nearTurn z)] at hlt; linarith)]
      linarith
    · rw [Int.cast_one] at hn
      rw [windowStep_of_le hw.1 (by
        rw [abs_of_neg (by linarith : nearTurn z < 0)] at hlt; linarith)]
      linarith
  rw [collapse, key]; ring

variable {N : Type}

/-- The map collapsed into the window. -/
def collapsed (w : ℝ) (φ : N → ℂ) : N → ℂ := turn φ fun x => collapse w (φ x)

/-- Where the real part is large the collapsed map has the step of the turn as turn. -/
theorem collapsed_eq_exp {w : ℝ} (hw : IsWindow w) {φ : N → ℂ} {x : N} (hn : ‖φ x‖ = 1)
    (h : 1 / 4 ≤ (φ x).re) :
    collapsed w φ x = (Circle.exp (2 * π * windowStep w (nearTurn (φ x))) : ℂ) := by
  show φ x * (Circle.exp (2 * π * collapse w (φ x)) : ℂ) = _
  rw [hw.collapse_eq hn h]
  conv_lhs => arg 1; rw [← exp_signedTurn hn (by linarith), ← nearTurn_eq h]
  rw [← Circle.coe_mul, ← Circle.exp_add]
  ring_nf

/-- Outside the window the collapsed map is one. -/
theorem collapsed_eq_one {w : ℝ} (hw : IsWindow w) {φ : N → ℂ} {x : N} (hn : ‖φ x‖ = 1)
    (h : ¬ (7 / 8 < (φ x).re ∧ |nearTurn (φ x)| < w)) : collapsed w φ x = 1 := by
  rcases lt_or_ge (φ x).re (1 / 4) with h1 | h1
  · have hne : φ x ≠ 1 := fun e => by rw [e, Complex.one_re] at h1; norm_num at h1
    show φ x * (Circle.exp (2 * π * collapse w (φ x)) : ℂ) = 1
    rw [collapse, smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_add, sub_zero,
      one_mul, farTurn_eq (turnWidth_pos hw.1 (by linarith [hw.2])) hn ?_]
    · conv_lhs => arg 1; rw [← exp_sheetTurn hn hne]
      rw [← Circle.coe_mul, ← Circle.exp_add,
        show 2 * π * sheetTurn (φ x) + 2 * π * (1 - sheetTurn (φ x)) = 2 * π by ring,
        Circle.exp_two_pi, Circle.coe_one]
    · rw [normSq_sub_one hn, turnWidth]
      have hb : |2 * π * w| ≤ 1 / 5 := by
        rw [abs_of_pos (mul_pos two_pi_pos hw.1)]
        nlinarith [mul_le_mul pi_lt_four.le hw.2 hw.1.le (by norm_num : (0 : ℝ) ≤ 4)]
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w),
        sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
  · rw [collapsed_eq_exp hw hn h1]
    have hout : w ≤ |nearTurn (φ x)| := by
      rcases not_and_or.1 h with h2 | h2
      · exact (hw.lt_abs_nearTurn hn h1 (not_lt.1 h2)).le
      · exact not_lt.1 h2
    rcases le_abs'.1 hout with h2 | h2
    · rw [windowStep_of_le hw.1 h2, mul_zero, Circle.exp_zero, Circle.coe_one]
    · rw [windowStep_of_ge hw.1 h2, mul_one, Circle.exp_two_pi, Circle.coe_one]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Composed with a smooth map, the collapsing angle is smooth. -/
theorem contMDiff_collapse {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (w : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => collapse w (φ x) :=
  (contDiff_collapse w).contMDiff.comp hφ

end Manifold3.DoubleSum

end
