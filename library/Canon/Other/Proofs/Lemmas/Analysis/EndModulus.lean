import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A modulus for an interval with prescribed ends

A smooth decreasing bijection of `(-11/5, 11/5)` onto the positive reals whose inverse derivative
never vanishes is `1 / (5 (t - 2)) - 1` near the upper end and the reciprocal of the same
expression in `-t` near the lower one: it is the exponential of an odd function that is a line
in the middle.

## Main results

* `Canon.exists_endModulus`
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Manifold Topology

namespace Canon

/-- The exponent near the upper end. -/
private def endExponent (t : ℝ) : ℝ := log (1 / (5 * (t - 2)) - 1)

/-- The weight of that exponent. -/
private def endWeight (t : ℝ) : ℝ := smoothTransition ((t - 43 / 20) / (3 / 100))

/-- The slope of the line in the middle. -/
private def middleSlope : ℝ := log 3 / 3

/-- The exponent: a line blended into the ends. -/
private def modulusExponent (t : ℝ) : ℝ :=
  -(middleSlope * t) + endWeight t * (endExponent t + middleSlope * t) -
    endWeight (-t) * (endExponent (-t) - middleSlope * t)

private lemma endWeight_of_le {t : ℝ} (h : t ≤ 43 / 20) : endWeight t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

private lemma endWeight_of_ge {t : ℝ} (h : 109 / 50 ≤ t) : endWeight t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 (by linarith))

private lemma contDiff_endWeight : ContDiff ℝ ∞ endWeight :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma middleSlope_pos : 0 < middleSlope := div_pos (log_pos (by norm_num)) (by norm_num)

private lemma modulus_pos {t : ℝ} (h : 2 < t) (h' : t < 11 / 5) : 0 < 1 / (5 * (t - 2)) - 1 := by
  rw [sub_pos, lt_div_iff₀ (by linarith)]
  linarith

private lemma endExponent_le {t : ℝ} (h : 43 / 20 ≤ t) (h' : t < 11 / 5) :
    endExponent t ≤ -log 3 := by
  rw [← log_inv]
  refine log_le_log (modulus_pos (by linarith) h') ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith

private lemma hasDerivAt_endExponent {t : ℝ} (h : 2 < t) (h' : t < 11 / 5) :
    ∃ d < 0, HasDerivAt endExponent d t := by
  have hne : 5 * (t - 2) ≠ 0 := by linarith
  refine ⟨_, ?_, ((((((hasDerivAt_id t).sub_const 2).const_mul 5).inv hne).sub_const 1).log
    (by simpa [one_div] using (modulus_pos h h').ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [endExponent, one_div])⟩
  refine div_neg_of_neg_of_pos ?_ (by simpa [one_div] using modulus_pos h h')
  exact div_neg_of_neg_of_pos (by norm_num) (pow_two_pos_of_ne_zero hne)

private lemma contDiffAt_modulusExponent {t : ℝ} (h : t ∈ Ioo (-(11 / 5) : ℝ) (11 / 5)) :
    ContDiffAt ℝ ∞ modulusExponent t := by
  have key : ∀ s : ℝ, s < 11 / 5 →
      ContDiffAt ℝ ∞ (fun t => endWeight t * (endExponent t + middleSlope * t)) s := fun s hs => by
    rcases lt_or_ge s (43 / 20) with hlt | hge
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [endWeight_of_le (le_of_lt hu), zero_mul]
    · refine contDiff_endWeight.contDiffAt.mul
        (ContDiffAt.add ?_ (contDiffAt_const.mul contDiffAt_id))
      have hne : (5 : ℝ) * (s - 2) ≠ 0 := by linarith
      refine (((((contDiffAt_const (c := (5 : ℝ))).mul
        (contDiffAt_id.sub (contDiffAt_const (c := (2 : ℝ))))).inv hne).sub
          (contDiffAt_const (c := (1 : ℝ)))).log ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by simp [endExponent, one_div])
      simpa [one_div] using (modulus_pos (t := s) (by linarith) hs).ne'
  have h1 : ContDiffAt ℝ ∞ (fun u => endWeight (-u) * (endExponent (-u) - middleSlope * u)) t :=
    ((key (-t) (by linarith [h.1])).comp t contDiffAt_id.neg).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [sub_eq_add_neg])
  exact ((contDiffAt_const.mul contDiffAt_id).neg.add (key t h.2)).sub h1

private lemma modulusExponent_neg (t : ℝ) : modulusExponent (-t) = -modulusExponent t := by
  simp only [modulusExponent, neg_neg]
  ring

private lemma deriv_modulusExponent_neg {t : ℝ} (h : t ∈ Ioo (-(11 / 5) : ℝ) (11 / 5)) :
    deriv modulusExponent t < 0 := by
  wlog h0 : 0 ≤ t generalizing t
  · have h' : -t ∈ Ioo (-(11 / 5) : ℝ) (11 / 5) := ⟨by linarith [h.2], by linarith [h.1]⟩
    have heq : deriv modulusExponent t = deriv modulusExponent (-t) := by
      have h1 := ((contDiffAt_modulusExponent h').differentiableAt (by simp)).hasDerivAt.comp t
        (hasDerivAt_neg t)
      have h2 : HasDerivAt (fun u => -modulusExponent u) (-deriv modulusExponent t) t :=
        ((contDiffAt_modulusExponent h).differentiableAt (by simp)).hasDerivAt.neg
      have := (h1.congr_of_eventuallyEq
        (Eventually.of_forall fun u => (modulusExponent_neg u).symm)).unique h2
      linarith
    rw [heq]
    exact this h' (by linarith)
  -- on the upper side the mirrored end does not count
  have hloc : modulusExponent =ᶠ[𝓝 t]
      fun u => -(middleSlope * u) + endWeight u * (endExponent u + middleSlope * u) := by
    filter_upwards [Ioi_mem_nhds (show -1 < t by linarith)] with u hu
    simp only [modulusExponent]
    rw [endWeight_of_le (t := -u) (by linarith [show -1 < u from hu]), zero_mul, sub_zero]
  rw [hloc.deriv_eq]
  have hw := ((contDiff_endWeight.differentiable (by simp)) t).hasDerivAt
  have hline : HasDerivAt (fun u => middleSlope * u) middleSlope t := by
    simpa using (hasDerivAt_id t).const_mul middleSlope
  rcases lt_or_ge t (43 / 20) with hlt | hge
  · have : (fun u => -(middleSlope * u) + endWeight u * (endExponent u + middleSlope * u))
        =ᶠ[𝓝 t] fun u => -(middleSlope * u) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [endWeight_of_le (le_of_lt hu), zero_mul, add_zero]
    rw [this.deriv_eq, hline.fun_neg.deriv]
    exact neg_neg_of_pos middleSlope_pos
  obtain ⟨d, hd, hψ⟩ := hasDerivAt_endExponent (by linarith : 2 < t) h.2
  rw [(hline.fun_neg.fun_add (hw.fun_mul (hψ.fun_add hline))).deriv]
  have hb : endExponent t + middleSlope * t ≤ 0 := by
    have : middleSlope * t ≤ middleSlope * 3 :=
      mul_le_mul_of_nonneg_left (by linarith [h.2]) middleSlope_pos.le
    have h3 : middleSlope * 3 = log 3 := by rw [middleSlope]; ring
    linarith [endExponent_le hge h.2]
  have hw' : 0 ≤ deriv endWeight t :=
    (smoothTransition.monotone.comp (f := fun u : ℝ => (u - 43 / 20) / (3 / 100))
      fun _ _ h => div_le_div_of_nonneg_right (by linarith) (by norm_num)).deriv_nonneg
  have h1 := smoothTransition.le_one ((t - 43 / 20) / (3 / 100))
  have h2 := smoothTransition.nonneg ((t - 43 / 20) / (3 / 100))
  have hsum : -middleSlope + endWeight t * (d + middleSlope) < 0 := by
    rcases (show endWeight t ≤ 1 from h1).lt_or_eq with hlt1 | heq1
    · nlinarith [middleSlope_pos, show 0 ≤ endWeight t from h2]
    · rw [heq1]; linarith
  nlinarith

/-- A smooth decreasing bijection of `(-11/5, 11/5)` onto the positive reals with nowhere zero
derivative and prescribed behaviour near both ends. -/
theorem exists_endModulus : ∃ (m : ℝ → ℝ) (T : ℝ), 2 < T ∧ T < 11 / 5 ∧
    BijOn m (Ioo (-(11 / 5)) (11 / 5)) (Ioi 0) ∧
    (∀ t ∈ Ioo (-(11 / 5) : ℝ) (11 / 5), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ m t) ∧
    (∀ t, T ≤ t → t < 11 / 5 → m t = 1 / (5 * (t - 2)) - 1) ∧
    ∀ t, -(11 / 5) < t → t ≤ -T → (m t)⁻¹ = 1 / (5 * (-t - 2)) - 1 := by
  set J := Ioo (-(11 / 5) : ℝ) (11 / 5)
  have hc : ContinuousOn modulusExponent J := fun t ht =>
    (contDiffAt_modulusExponent ht).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn modulusExponent J :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hc fun t ht =>
      deriv_modulusExponent_neg (interior_subset ht)
  have htop : ∀ t, 109 / 50 ≤ t → t < 11 / 5 → modulusExponent t = endExponent t :=
    fun t ht _ => by
      simp only [modulusExponent]
      rw [endWeight_of_ge ht, endWeight_of_le (t := -t) (by linarith)]
      ring
  refine ⟨fun t => exp (modulusExponent t), 109 / 50, by norm_num, by norm_num,
    ⟨fun t _ => exp_pos _, exp_injective.comp_injOn hanti.injOn, fun y hy => ?_⟩,
    fun t ht => ?_, fun t ht ht' => ?_, fun t ht ht' => ?_⟩
  · -- every positive value is reached
    set M := |log y| + 9
    have hM : 0 ≤ |log y| := abs_nonneg _
    set E := exp (-M)
    have hE : 9 * E ≤ 1 := by
      have h1 := add_one_le_exp M
      have h2 : E * exp M = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      nlinarith [exp_pos (-M)]
    have hE0 : 0 < E := exp_pos _
    set t₁ := 2 + 1 / (5 * (E + 1))
    have ht₁ : 109 / 50 ≤ t₁ ∧ t₁ < 11 / 5 := by
      have h1 : 9 / 50 ≤ 1 / (5 * (E + 1)) := by rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : 1 / (5 * (E + 1)) < 1 / 5 :=
        div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hv : modulusExponent t₁ = -M := by
      rw [htop _ ht₁.1 ht₁.2, endExponent]
      have : 1 / (5 * (t₁ - 2)) - 1 = E := by
        simp only [t₁, add_sub_cancel_left]
        field_simp
        ring
      rw [this, log_exp]
    have hsub : Icc (-t₁) t₁ ⊆ J := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (by linarith : -t₁ ≤ t₁) (hc.mono hsub)
      (show log y ∈ Icc (modulusExponent t₁) (modulusExponent (-t₁)) by
        rw [modulusExponent_neg, hv, neg_neg]
        exact ⟨by linarith [neg_abs_le (log y)], by linarith [le_abs_self (log y)]⟩)
    exact ⟨t, hsub ht, show exp (modulusExponent t) = y by rw [hty, exp_log hy]⟩
  · have hsm : ContDiffOn ℝ ∞ (fun t => exp (modulusExponent t)) J := fun s hs =>
      (contDiffAt_modulusExponent hs).exp.contDiffWithinAt
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_Ioo hsm.contMDiffOn ht ?_
    have hd : HasDerivAt (fun t => exp (modulusExponent t))
        (exp (modulusExponent t) * deriv modulusExponent t) t :=
      ((contDiffAt_modulusExponent ht).differentiableAt (by simp)).hasDerivAt.exp
    have hne : exp (modulusExponent t) * deriv modulusExponent t ≠ 0 :=
      mul_ne_zero (exp_pos _).ne' (deriv_modulusExponent_neg ht).ne
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    show Function.Bijective (ContinuousLinearMap.toSpanSingleton ℝ
      (exp (modulusExponent t) * deriv modulusExponent t) : ℝ →L[ℝ] ℝ)
    exact ⟨fun a b hab => mul_right_cancel₀ hne (by simpa using hab),
      fun b => ⟨b / (exp (modulusExponent t) * deriv modulusExponent t), by simp [hne]⟩⟩
  · simp only [htop t ht ht', endExponent]
    exact exp_log (modulus_pos (by linarith) ht')
  · have h := modulusExponent_neg (-t)
    rw [neg_neg] at h
    simp only [h, exp_neg, inv_inv, htop (-t) (by linarith) (by linarith), endExponent]
    exact exp_log (modulus_pos (by linarith) (by linarith))

end Canon

end
