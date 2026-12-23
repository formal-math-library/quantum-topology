import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The profile that carries one more copy of a part of the edge

The rounded cut along a sheet has its sutures where the angle of the sheet map and the angle
`1/2 + arctan (2σ/h)/π`, of the suture value `σ` and the height `h`, add up to a full turn. On the
edge that angle jumps at the sutures. The shift profile of scale `w` is this angle above height `w`
and a smooth step of width `w` below `w/2`; away from the sutures it is flat and near a whole
number, and where it is not near one it is steep.

## Main definitions

* `Canon.Sutured.cutAngle`
* `Canon.Sutured.shiftProfile`

## Main results

* `Canon.Sutured.exists_le_deriv_shiftProfile`: the profile is steep where it is not near a whole
  number.
* `Canon.Sutured.shiftProfile_near_whole`, `Canon.Sutured.abs_deriv_shiftProfile_le`: far from
  zero it is flat and near a whole number.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.Sutured

/-- The angle, in turns, that a point at suture value `σ` and height `h` adds on a rounded cut. -/
def cutAngle (σ h : ℝ) : ℝ := 1 / 2 + arctan (2 * σ / h) / π

/-- The cut angle above height `w`, blended below into a step of width `w`. -/
def shiftProfile (w σ h : ℝ) : ℝ :=
  (1 - smoothTransition (2 * h / w - 1)) * smoothTransition (σ / w) +
    smoothTransition (2 * h / w - 1) * cutAngle σ h

theorem cutAngle_mem_Ioo (σ h : ℝ) : cutAngle σ h ∈ Ioo (0 : ℝ) 1 := by
  have h1 := neg_pi_div_two_lt_arctan (2 * σ / h)
  have h2 := arctan_lt_pi_div_two (2 * σ / h)
  have hπ := pi_pos
  unfold cutAngle
  constructor
  · have : -(1 / 2 : ℝ) < arctan (2 * σ / h) / π := by
      rw [lt_div_iff₀ hπ]
      linarith
    linarith
  · have : arctan (2 * σ / h) / π < 1 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith
    linarith

theorem cutAngle_neg (σ h : ℝ) : cutAngle (-σ) h = 1 - cutAngle σ h := by
  rw [cutAngle, cutAngle, mul_neg, neg_div, arctan_neg, neg_div]
  ring

/-- Far from zero the cut angle is near zero or one. -/
theorem one_sub_cutAngle_le {σ h : ℝ} (hσ : 0 < σ) (hh : 0 < h) :
    1 - cutAngle σ h ≤ h / (2 * π * σ) := by
  have hx : 0 < 2 * σ / h := by positivity
  have h1 : π / 2 - arctan (2 * σ / h) ≤ h / (2 * σ) := by
    rw [← arctan_inv_of_pos hx, inv_div]
    have h0 : (0 : ℝ) < h / (2 * σ) := by positivity
    refine le_of_lt ?_
    have hm : arctan (h / (2 * σ)) < tan (arctan (h / (2 * σ))) :=
      lt_tan (arctan_pos.2 h0) (arctan_lt_pi_div_two _)
    rwa [tan_arctan] at hm
  have hπ := pi_pos
  rw [show 1 - cutAngle σ h = (π / 2 - arctan (2 * σ / h)) / π by
    rw [cutAngle]; field_simp; ring, div_le_iff₀ hπ]
  refine h1.trans (le_of_eq ?_)
  field_simp

theorem hasDerivAt_cutAngle {h : ℝ} (hh : h ≠ 0) (σ : ℝ) :
    HasDerivAt (fun s => cutAngle s h) (2 / π * h / (h ^ 2 + 4 * σ ^ 2)) σ := by
  have hd := ((((hasDerivAt_id' σ).const_mul 2).div_const h).arctan.div_const π).const_add (1 / 2)
  refine hd.congr_deriv ?_
  have : h ^ 2 + 4 * σ ^ 2 ≠ 0 := by positivity
  have : 1 + (2 * σ / h) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem shiftProfile_of_le {w σ h : ℝ} (hw : 0 < w) (hh : h ≤ w / 2) :
    shiftProfile w σ h = smoothTransition (σ / w) := by
  rw [shiftProfile, smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hw]; linarith), sub_zero, one_mul, zero_mul, add_zero]

theorem shiftProfile_of_ge {w σ h : ℝ} (hw : 0 < w) (hh : w ≤ h) :
    shiftProfile w σ h = cutAngle σ h := by
  rw [shiftProfile, smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hw]; linarith), sub_self, one_mul, zero_mul, zero_add]

theorem shiftProfile_mem_Icc (w σ h : ℝ) : shiftProfile w σ h ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothTransition.nonneg (2 * h / w - 1)
  have h2 := smoothTransition.le_one (2 * h / w - 1)
  have h3 := smoothTransition.nonneg (σ / w)
  have h4 := smoothTransition.le_one (σ / w)
  have h5 := cutAngle_mem_Ioo σ h
  unfold shiftProfile
  constructor <;> nlinarith [h5.1, h5.2]

/-- The step that the profile is on the edge. -/
theorem monotone_smoothTransition_div {w : ℝ} (hw : 0 < w) :
    Monotone fun t => smoothTransition (t / w) := fun _ _ hst =>
  smoothTransition.monotone ((div_le_div_iff_of_pos_right hw).2 hst)

theorem contDiff_shiftProfile {w : ℝ} (hw : 0 < w) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shiftProfile w p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => smoothTransition (q.1 / w)) p :=
    smoothTransition.contDiff.contDiffAt.comp p (contDiffAt_fst.div_const w)
  rcases lt_or_ge p.2 (w / 2) with hp | hp
  · refine hb.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto p).eventually (gt_mem_nhds hp)] with q hq
    exact shiftProfile_of_le hw hq.le
  · have hν : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => smoothTransition (2 * q.2 / w - 1)) p :=
      smoothTransition.contDiff.contDiffAt.comp p
        (((contDiffAt_const.mul contDiffAt_snd).div_const w).sub contDiffAt_const)
    have hA : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cutAngle q.1 q.2) p :=
      contDiffAt_const.add ((contDiff_arctan.contDiffAt.comp p
        ((contDiffAt_const.mul contDiffAt_fst).div contDiffAt_snd (by linarith))).div_const π)
    exact ((contDiffAt_const.sub hν).mul hb).add (hν.mul hA)

/-- The slope of the profile across the sutures. -/
theorem hasDerivAt_shiftProfile {w : ℝ} (hw : 0 < w) (σ h : ℝ) :
    HasDerivAt (fun s => shiftProfile w s h)
      ((1 - smoothTransition (2 * h / w - 1)) * (deriv smoothTransition (σ / w) / w) +
        smoothTransition (2 * h / w - 1) * (2 / π * h / (h ^ 2 + 4 * σ ^ 2))) σ := by
  have hb : HasDerivAt (fun s => smoothTransition (s / w))
      (deriv smoothTransition (σ / w) / w) σ :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp σ
      ((hasDerivAt_id' σ).div_const w) |>.congr_deriv (by simp [div_eq_mul_inv])
  rcases le_or_gt h (w / 2) with hh | hh
  · have h0 : smoothTransition (2 * h / w - 1) = 0 :=
      smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hw]; linarith)
    rw [h0, sub_zero, one_mul, zero_mul, add_zero]
    exact hb.congr_of_eventuallyEq (Eventually.of_forall fun s => shiftProfile_of_le hw hh)
  · exact (hb.const_mul _).add ((hasDerivAt_cutAngle (by linarith) σ).const_mul _)

/-- Far from zero the profile is near zero on the negative side and near one on the positive. -/
theorem shiftProfile_near_whole {σ₀ w σ h : ℝ} (hσ₀ : 0 < σ₀) (hw : 0 < w) (hwσ : w ≤ σ₀)
    (hh : 0 ≤ h) :
    (σ ≤ -σ₀ → shiftProfile w σ h ≤ h / σ₀) ∧ (σ₀ ≤ σ → 1 - shiftProfile w σ h ≤ h / σ₀) := by
  have hν0 := smoothTransition.nonneg (2 * h / w - 1)
  have hν1 := smoothTransition.le_one (2 * h / w - 1)
  have hbound : ∀ s, σ₀ ≤ s → h / (2 * π * s) ≤ h / σ₀ := fun s hs =>
    div_le_div_of_nonneg_left hh hσ₀ (by nlinarith [pi_gt_three])
  refine ⟨fun hσ => ?_, fun hσ => ?_⟩
  · have hb : smoothTransition (σ / w) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
    rcases le_or_gt h (w / 2) with hh' | hh'
    · rw [shiftProfile_of_le hw hh', hb]
      positivity
    have hA := one_sub_cutAngle_le (σ := -σ) (by linarith) (by linarith : 0 < h)
    rw [cutAngle_neg, sub_sub_cancel] at hA
    rw [shiftProfile, hb, mul_zero, zero_add]
    nlinarith [hA.trans (hbound _ (by linarith : σ₀ ≤ -σ)), (cutAngle_mem_Ioo σ h).1]
  · have hb : smoothTransition (σ / w) = 1 :=
      smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith))
    rcases le_or_gt h (w / 2) with hh' | hh'
    · rw [shiftProfile_of_le hw hh', hb, sub_self]
      positivity
    have hA := (one_sub_cutAngle_le (σ := σ) (by linarith) (by linarith : 0 < h)).trans
      (hbound _ hσ)
    rw [shiftProfile, hb]
    nlinarith [(cutAngle_mem_Ioo σ h).2]

/-- Far from zero the profile is flat across the sutures. -/
theorem abs_deriv_shiftProfile_le {σ₀ w σ h : ℝ} (hσ₀ : 0 < σ₀) (hw : 0 < w) (hwσ : w ≤ σ₀)
    (hh : 0 ≤ h) (hσ : σ₀ ≤ |σ|) : |deriv (fun s => shiftProfile w s h) σ| ≤ h / σ₀ ^ 2 := by
  have hb : deriv smoothTransition (σ / w) = 0 := by
    refine deriv_smoothTransition_eq_zero ?_
    rcases le_or_gt σ 0 with hs | hs
    · exact Or.inl (div_nonpos_of_nonpos_of_nonneg hs hw.le)
    · exact Or.inr ((one_le_div hw).2 (by rw [abs_of_pos hs] at hσ; linarith))
  rw [(hasDerivAt_shiftProfile hw σ h).deriv, hb, zero_div, mul_zero, zero_add, abs_mul,
    abs_of_nonneg (smoothTransition.nonneg _)]
  have hsq : σ₀ ^ 2 ≤ h ^ 2 + 4 * σ ^ 2 := by
    nlinarith [sq_abs σ, pow_le_pow_left₀ hσ₀.le hσ 2, sq_nonneg h, sq_nonneg σ]
  have hpos : 0 < h ^ 2 + 4 * σ ^ 2 := (pow_pos hσ₀ 2).trans_le hsq
  refine (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans ?_
  rw [abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hσ₀ 2) hsq).trans ?_
  gcongr
  calc 2 / π * h ≤ 1 * h := by
        gcongr
        rw [div_le_one pi_pos]
        linarith [pi_gt_three]
    _ = h := one_mul h

/-- Where the profile is not near a whole number it is steep across the sutures, the more the
smaller the scale. -/
theorem exists_le_deriv_shiftProfile {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ η > 0, ∀ w ∈ Ioc 0 η, ∀ h ∈ Icc 0 η, ∀ σ, shiftProfile w σ h ∈ Icc c (1 - c) →
      M ≤ deriv (fun s => shiftProfile w s h) σ := by
  -- the middle part of the step has slope bounded below
  obtain ⟨d, hd, hdle⟩ : ∃ d > 0, ∀ x, smoothTransition x ∈ Icc (c / 2) (1 - c / 2) →
      d ≤ deriv smoothTransition x := by
    set S : Set ℝ := Icc 0 1 ∩ smoothTransition ⁻¹' Icc (c / 2) (1 - c / 2)
    have hS : IsCompact S :=
      isCompact_Icc.inter_right (isClosed_Icc.preimage smoothTransition.continuous)
    have hmem : ∀ x, smoothTransition x ∈ Icc (c / 2) (1 - c / 2) → x ∈ Ioo (0 : ℝ) 1 :=
      fun x hx => ⟨lt_of_not_ge fun h => by
        rw [smoothTransition.zero_of_nonpos h] at hx
        linarith [hx.1], lt_of_not_ge fun h => by
        rw [smoothTransition.one_of_one_le h] at hx
        linarith [hx.2]⟩
    rcases S.eq_empty_or_nonempty with hS0 | hne
    · exact ⟨1, one_pos, fun x hx => absurd
        (show x ∈ S from ⟨Ioo_subset_Icc_self (hmem x hx), hx⟩) (hS0 ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne
        ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
      exact ⟨_, deriv_smoothTransition_pos (hmem x₀ hx₀.2).1 (hmem x₀ hx₀.2).2,
        fun x hx => hmin ⟨Ioo_subset_Icc_self (hmem x hx), hx⟩⟩
  set T : ℝ := max 4 (tan (π / 2 - π * min c (1 / 4)))
  have hT : 0 ≤ T := le_trans (by norm_num) (le_max_left _ _)
  set K : ℝ := c / 2 * (2 / π / (1 + T ^ 2))
  have hK : 0 < K := by positivity
  refine ⟨min (K / (|M| + 1)) (d / 2 / (|M| + 1)), lt_min (by positivity) (by positivity),
    fun w hw h hh σ hB => ?_⟩
  obtain ⟨hw0, hwη⟩ := hw
  obtain ⟨hh0, hhη⟩ := hh
  have hM : M ≤ |M| + 1 := (le_abs_self M).trans (by linarith)
  rw [(hasDerivAt_shiftProfile hw0 σ h).deriv]
  set ν := smoothTransition (2 * h / w - 1) with hνdef
  set b := smoothTransition (σ / w) with hbdef
  have hν0 : 0 ≤ ν := smoothTransition.nonneg _
  have hν1 : ν ≤ 1 := smoothTransition.le_one _
  have hb0 : 0 ≤ deriv smoothTransition (σ / w) := smoothTransition.monotone.deriv_nonneg
  have hA := cutAngle_mem_Ioo σ h
  have hval : shiftProfile w σ h = (1 - ν) * b + ν * cutAngle σ h := rfl
  rw [hval] at hB
  have hT1 : 0 ≤ (1 - ν) * (deriv smoothTransition (σ / w) / w) :=
    mul_nonneg (by linarith) (by positivity)
  have hT2 : 0 ≤ ν * (2 / π * h / (h ^ 2 + 4 * σ ^ 2)) := by positivity
  rcases le_or_gt (c / 2) ν with hν | hν
  · -- the angle is steep
    have hh2 : w / 2 < h := by
      by_contra hle
      have : ν = 0 := smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hw0]; linarith [not_lt.1 hle])
      linarith
    have hhp : 0 < h := by linarith
    have hX : |2 * σ / h| ≤ T := by
      have hc4 : min c (1 / 4) ≤ c := min_le_left _ _
      have hc0 : 0 < min c (1 / 4 : ℝ) := lt_min hc (by norm_num)
      have hπ := pi_pos
      have harc : ∀ x : ℝ, π * c ≤ π / 2 - arctan x → x ≤ T := fun x hx => by
        refine le_trans ?_ (le_max_right _ _)
        by_contra hlt
        have h1 := arctan_strictMono (not_le.1 hlt)
        rw [arctan_tan (by nlinarith [min_le_right c (1 / 4 : ℝ)]) (by nlinarith)] at h1
        nlinarith
      rcases le_or_gt σ 0 with hs | hs
      · have hb : b = 0 :=
          smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hw0.le)
        rw [hb, mul_zero, zero_add] at hB
        have hAc : c ≤ cutAngle σ h := hB.1.trans (mul_le_of_le_one_left hA.1.le hν1)
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hhp.le)]
        refine harc _ ?_
        rw [arctan_neg]
        have : cutAngle σ h * π = π / 2 + arctan (2 * σ / h) := by
          rw [cutAngle]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left hAc hπ.le]
      · rw [abs_of_pos (by positivity)]
        rcases le_or_gt w σ with hsw | hsw
        · have hb : b = 1 := smoothTransition.one_of_one_le ((one_le_div hw0).2 hsw)
          rw [hb, mul_one] at hB
          have hAc : c ≤ 1 - cutAngle σ h :=
            (show c ≤ ν * (1 - cutAngle σ h) by linarith [hB.2]).trans
              (mul_le_of_le_one_left (by linarith [hA.2]) hν1)
          refine harc _ ?_
          have : (1 - cutAngle σ h) * π = π / 2 - arctan (2 * σ / h) := by
            rw [cutAngle]; field_simp; ring
          nlinarith [mul_le_mul_of_nonneg_left hAc hπ.le]
        · refine le_trans ?_ (le_max_left _ _)
          rw [div_le_iff₀ hhp]
          linarith
    have hsl : 2 / π / (1 + T ^ 2) / h ≤ 2 / π * h / (h ^ 2 + 4 * σ ^ 2) := by
      have hsq : (2 * σ / h) ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
      have : 2 / π * h / (h ^ 2 + 4 * σ ^ 2) = 2 / π / (1 + (2 * σ / h) ^ 2) / h := by
        field_simp; ring
      rw [this]
      gcongr
    have hKh : |M| + 1 ≤ K / h := by
      have := hhη.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hhp]
      linarith
    calc M ≤ K / h := hM.trans hKh
      _ = c / 2 * (2 / π / (1 + T ^ 2) / h) := by ring
      _ ≤ ν * (2 / π * h / (h ^ 2 + 4 * σ ^ 2)) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hT1
  · -- the step is steep
    have hbm : b ∈ Icc (c / 2) (1 - c / 2) := by
      have hνA : ν * cutAngle σ h ≤ ν := mul_le_of_le_one_right hν0 hA.2.le
      have hbb := smoothTransition.le_one (σ / w)
      have hbn := smoothTransition.nonneg (σ / w)
      constructor <;> nlinarith [hB.1, hB.2, hA.1]
    have hdw : |M| + 1 ≤ d / 2 / w := by
      have := hwη.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hw0]
      linarith
    have hc1 : c ≤ 1 := by linarith [hB.1, hB.2, hc]
    calc M ≤ d / 2 / w := hM.trans hdw
      _ = 1 / 2 * (d / w) := by ring
      _ ≤ (1 - ν) * (deriv smoothTransition (σ / w) / w) := by
          gcongr
          · linarith
          · exact hdle _ hbm
      _ ≤ _ := le_add_of_nonneg_right hT2

end Canon.Sutured

end
