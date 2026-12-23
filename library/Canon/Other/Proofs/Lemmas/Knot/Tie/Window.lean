import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Changes of parameter that straighten a tangent of half the angle

For `0 < c ≤ 3` there is a change of parameter of the circle that is `s ↦ arctan (c s) / π` on
`[-3/8, 3/8]`. It makes the parameter `t ↦ tan (π t)` of a line affine.
-/

noncomputable section

open scoped ContDiff Topology
open Real Filter

namespace Canon.Tie

/-- The arctangent of a number of at most three times `s ≥ 3/8`, divided by `π`, is at most
`s`. -/
lemma arctan_div_pi_le {c s : ℝ} (hc : c ≤ 3) (hs : 3 / 8 ≤ s) :
    arctan (c * s) / π ≤ s := by
  rw [div_le_iff₀ pi_pos]
  rcases le_total (1 / 2) s with h | h
  · have := arctan_lt_pi_div_two (c * s)
    nlinarith [pi_pos]
  · have h1 : arctan (c * s) ≤ arctan (3 / 2) :=
      arctan_le_arctan_iff.2 (by nlinarith)
    have h2 : arctan (3 / 2) = π / 4 + arctan (1 / 5) := by
      rw [← arctan_one, arctan_add (by norm_num)]
      norm_num
    have h3 : arctan (1 / 5) ≤ 1 / 5 := by
      have := le_tan (x := arctan (1 / 5)) (arctan_nonneg.2 (by norm_num))
        (arctan_lt_pi_div_two _)
      rwa [tan_arctan] at this
    nlinarith [pi_gt_three]

/-- One period of the change of parameter: the arctangent blended to the identity. -/
def windowBlend (c s : ℝ) : ℝ :=
  s + smoothTransition ((49 / 256 - s ^ 2) * (256 / 13)) * (arctan (c * s) / π - s)

/-- The blend is smooth. -/
lemma contDiff_windowBlend (c : ℝ) : ContDiff ℝ ∞ (windowBlend c) :=
  contDiff_id.add ((smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)).mul
    (((contDiff_const.mul contDiff_id).arctan.div_const π).sub contDiff_id))

/-- In the inner window the blend is the arctangent. -/
lemma windowBlend_of_le {c s : ℝ} (h : |s| ≤ 3 / 8) : windowBlend c s = arctan (c * s) / π := by
  rw [windowBlend, smoothTransition.one_of_one_le ?_]
  · ring
  · have : s ^ 2 ≤ (3 / 8) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    linarith

/-- Outside the outer window the blend is the identity. -/
lemma windowBlend_of_ge {c s : ℝ} (h : 7 / 16 ≤ |s|) : windowBlend c s = s := by
  rw [windowBlend, smoothTransition.zero_of_nonpos ?_]
  · ring
  · have h' := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 7 / 16) h
    rw [abs_mul_abs_self] at h'
    nlinarith

/-- The blend increases. -/
lemma deriv_windowBlend_pos {c : ℝ} (h0 : 0 < c) (hc : c ≤ 3) (s : ℝ) :
    0 < deriv (windowBlend c) s := by
  set a : ℝ → ℝ := fun s => (49 / 256 - s ^ 2) * (256 / 13)
  have ha : HasDerivAt a (-(2 * s) * (256 / 13)) s := by
    simpa [a] using (((hasDerivAt_id' s).pow 2).const_sub (49 / 256 : ℝ)).mul_const (256 / 13)
  have hq : HasDerivAt (fun s => arctan (c * s) / π) (1 / (1 + (c * s) ^ 2) * c / π) s := by
    simpa using (((hasDerivAt_id' s).const_mul c).arctan).div_const π
  have hT : DifferentiableAt ℝ smoothTransition (a s) :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have hd : HasDerivAt (windowBlend c) _ s :=
    (hasDerivAt_id' s).add ((hT.hasDerivAt.comp s ha).mul (hq.sub (hasDerivAt_id' s)))
  rw [hd.deriv]
  simp only [Function.comp_apply]
  have hT0 := smoothTransition.nonneg (a s)
  have hT1 := smoothTransition.le_one (a s)
  have hT' : 0 ≤ deriv smoothTransition (a s) := Monotone.deriv_nonneg smoothTransition.monotone
  have hkey : 0 ≤ deriv smoothTransition (a s) * (s * (s - arctan (c * s) / π)) := by
    rcases lt_or_ge |s| (3 / 8) with h | h
    · have : smoothTransition =ᶠ[𝓝 (a s)] fun _ => 1 := by
        have : 1 < a s := by
          have : s ^ 2 < (3 / 8) ^ 2 := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
          simp only [a]; linarith
        filter_upwards [Ioi_mem_nhds this] with y hy
        exact smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · refine mul_nonneg hT' ?_
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs] at h
        exact mul_nonneg hs (sub_nonneg.2 (arctan_div_pi_le hc h))
      · rw [abs_of_nonpos hs] at h
        have := arctan_div_pi_le hc (s := -s) h
        rw [mul_neg, arctan_neg, neg_div] at this
        exact mul_nonneg_of_nonpos_of_nonpos hs (by linarith)
  have hq' : 0 < 1 / (1 + (c * s) ^ 2) * c / π := by positivity
  have hpos : 0 < 1 - smoothTransition (a s) +
      smoothTransition (a s) * (1 / (1 + (c * s) ^ 2) * c / π) := by
    rcases eq_or_lt_of_le hT0 with e | e
    · rw [← e]; norm_num
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos e hq')
  linarith [hkey, hpos]

/-- For `0 < c ≤ 3` some change of parameter is the arctangent of `c` times the parameter,
divided by `π`, on `[-3/8, 3/8]`. -/
theorem exists_windowReparam {c : ℝ} (h0 : 0 < c) (hc : c ≤ 3) :
    ∃ h : CircleReparam, ∀ s, |s| ≤ 3 / 8 → h.toFun s = arctan (c * s) / π := by
  set g : ℝ → ℝ := fun t => round t + windowBlend c (t - round t) with hg
  have hloc : ∀ t, ∃ k : ℤ, g =ᶠ[𝓝 t] fun y => k + windowBlend c (y - k) := fun t => by
    by_cases ht : |t - round t| < 1 / 2
    · refine ⟨round t, ?_⟩
      filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - round t|) (by fun_prop)
        continuous_const).mem_nhds ht] with y hy
      have : round y = round t := by
        have h0 : round (y - round t) = 0 :=
          round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 hy).1], (abs_lt.1 hy).2⟩
        rwa [round_sub_intCast, sub_eq_zero] at h0
      simp [hg, this]
    · refine ⟨round t, ?_⟩
      have ht' : |t - round t| = 1 / 2 := le_antisymm (abs_sub_round t) (not_lt.1 ht)
      filter_upwards [(isOpen_Ioo.preimage (f := fun y : ℝ => |y - round t|) (by fun_prop)).mem_nhds
        (show |t - round t| ∈ Set.Ioo (7 / 16 : ℝ) (9 / 16) by rw [ht']; norm_num)] with y hy
      have h1 : 7 / 16 ≤ |y - round y| := by
        rcases eq_or_ne (round y) (round t) with e | e
        · rw [e]; exact hy.1.le
        · have h1 : (1 : ℝ) ≤ |(round t : ℝ) - round y| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm e))
          have h2 : |(round t : ℝ) - round y| ≤ |y - round t| + |y - round y| := by
            rw [show (round t : ℝ) - round y = -(y - round t) + (y - round y) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
          linarith [hy.2]
      simp only [hg, windowBlend_of_ge h1, windowBlend_of_ge hy.1.le]
      ring
  refine ⟨⟨g, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨k, hk⟩ := hloc t
    exact ((contDiff_const.add ((contDiff_windowBlend c).comp
      (contDiff_id.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq hk
  · obtain ⟨k, hk⟩ := hloc t
    rw [hk.deriv_eq, deriv_const_add, deriv_comp_sub_const (f := windowBlend c)]
    exact deriv_windowBlend_pos h0 hc _
  · simp only [hg, round_add_one]
    push_cast
    ring_nf
  · show g s = _
    have : round s = 0 := round_eq_zero_iff.2
      ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
    simp [hg, this, windowBlend_of_le hs]

end Canon.Tie
