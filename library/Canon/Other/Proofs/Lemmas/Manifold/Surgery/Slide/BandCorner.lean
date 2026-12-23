import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingBand
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Lemmas.Skein.Slide.CornerArcs

/-!
# Corners in the band at a crossing

The two rounded corners of a crossing smoothed along its directions, taken with the band at the
crossing for model, lie in the plane of the band: in its coordinates each is the same arc or its
reflection.

## Main definitions

* `Canon.BandAxes.cornerArc`: the corner in the coordinates of the band.

## Main results

* `Canon.BandAxes.exists_bandProfile`: the profile and the step of such corners.
-/

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace Canon.BandAxes

open Skein.Slide

/-- The corner in one half of the band, from the side `x = 1` to the side `x = -1`. -/
def cornerArc (t : ℝ) : ℂ := ⟨-roundSign 1 t, roundAbs 1 t⟩

@[simp] lemma cornerArc_re (t : ℝ) : (cornerArc t).re = -roundSign 1 t := rfl

@[simp] lemma cornerArc_im (t : ℝ) : (cornerArc t).im = roundAbs 1 t := rfl

lemma contDiff_cornerArc : ContDiff ℝ ∞ cornerArc :=
  UnknotTube.contDiff_mk (contDiff_roundSign 1).neg (contDiff_roundAbs 1)

lemma deriv_cornerArc (t : ℝ) :
    deriv cornerArc t = ⟨-deriv (roundSign 1) t, deriv (roundAbs 1) t⟩ := by
  have h := (contDiff_cornerArc.differentiable (by simp) t).hasDerivAt
  apply Complex.ext
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).unique
      (((contDiff_roundSign 1).differentiable (by simp) t).hasDerivAt.neg)
  · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h).unique
      ((contDiff_roundAbs 1).differentiable (by simp) t).hasDerivAt

private lemma deriv_roundAbs_neg (t : ℝ) :
    deriv (roundAbs 1) (-t) = -deriv (roundAbs 1) t := by
  have h := congrArg (fun f : ℝ → ℝ => deriv f t) (funext (roundAbs_neg 1))
  simp only [deriv_comp_neg] at h
  linarith

private lemma deriv_roundSign_zero : deriv (roundSign 1) 0 = 2 := by
  rw [(hasDerivAt_roundSign one_pos 0).deriv]
  norm_num [smoothTransition_hasDerivAt_half.deriv]

lemma deriv_cornerArc_ne_zero (t : ℝ) : deriv cornerArc t ≠ 0 := by
  rw [deriv_cornerArc]
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im, neg_eq_zero] at h1 h2
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := deriv_roundAbs_pos one_pos (neg_pos.2 ht)
    rw [deriv_roundAbs_neg, h2] at this
    linarith
  · rw [deriv_roundSign_zero] at h1
    norm_num at h1
  · exact (deriv_roundAbs_pos one_pos ht).ne' h2

lemma cornerArc_injective : Injective cornerArc := by
  have key : ∀ s t, s < t → cornerArc s ≠ cornerArc t := fun s t hst e => by
    obtain ⟨hs, ht⟩ := roundAbs_eq one_pos hst (congrArg Complex.im e)
    have h := congrArg Complex.re e
    have h1 := roundSign_pos one_pos (neg_pos.2 hs)
    have h2 := roundSign_pos one_pos ht
    simp only [cornerArc_re, roundSign_neg] at h h1
    linarith
  intro s t e
  rcases lt_trichotomy s t with h | h | h
  exacts [absurd e (key _ _ h), h, absurd e.symm (key _ _ h)]

lemma abs_roundSign_le (σ t : ℝ) : |roundSign σ t| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (t / (2 * σ) + 1 / 2)
  have h1 := Real.smoothTransition.le_one (t / (2 * σ) + 1 / 2)
  rw [roundSign, abs_le]
  constructor <;> linarith

lemma cornerArc_of_ge {t : ℝ} (h : 1 ≤ t) : cornerArc t = ⟨-1, t⟩ := by
  apply Complex.ext
  · simp [roundSign_of_le one_pos h]
  · simp [roundAbs_of_le one_pos (show 1 ≤ |t| from h.trans (le_abs_self t)),
      abs_of_pos (one_pos.trans_le h)]

lemma cornerArc_of_le {t : ℝ} (h : t ≤ -1) : cornerArc t = ⟨1, -t⟩ := by
  have := cornerArc_of_ge (show 1 ≤ -t by linarith)
  simp only [Complex.ext_iff, cornerArc_re, cornerArc_im, roundSign_neg, roundAbs_neg] at this
  apply Complex.ext
  · simp only [cornerArc_re]
    linarith [this.1]
  · simpa using this.2

lemma cornerArc_mem {t : ℝ} (h : |t| < 2) :
    |(cornerArc t).re| ≤ 2 ∧ 0 < (cornerArc t).im ∧ (cornerArc t).im < 2 := by
  refine ⟨by simpa using (abs_roundSign_le 1 t).trans (by norm_num), roundAbs_pos one_pos t, ?_⟩
  exact lt_of_le_of_lt (roundAbs_le one_pos (le_max_left 1 |t|) (le_max_right _ _))
    (max_lt (by norm_num) h)

/-- Turned back, the turn of the band is a rounded sign. -/
lemma neg_turn (x : ℝ) : -turn x = roundSign (1 / 2) x := by
  simp [turn, roundSign, mix]

/-- The distance along the branches, as a function of the parameter of the corner. -/
private def cornerLength (t : ℝ) : ℝ := roundAbs 1 t * -turn (roundSign 1 t)

private lemma cornerLength_of_ge {t : ℝ} (h : 1 ≤ |t|) : cornerLength t = t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    simp [cornerLength, roundSign_of_le one_pos h, turn_of_ge (show (1 / 2 : ℝ) ≤ 1 by norm_num),
      roundAbs_of_le one_pos (show 1 ≤ |t| by rwa [abs_of_nonneg ht]), abs_of_nonneg ht]
  · rw [abs_of_nonpos ht] at h
    have e : roundSign 1 t = -1 := by
      linarith [roundSign_neg 1 t, roundSign_of_le one_pos h]
    rw [cornerLength, e, turn_of_le (by norm_num),
      roundAbs_of_le one_pos (show 1 ≤ |t| by rwa [abs_of_nonpos ht]), abs_of_nonpos ht]
    ring

private lemma deriv_cornerLength_pos (t : ℝ) : 0 < deriv cornerLength t := by
  have hS := hasDerivAt_roundSign one_pos t
  have hG := (hasDerivAt_roundSign one_half_pos (roundSign 1 t)).comp t hS
  have hR := ((contDiff_roundAbs 1).differentiable (by simp) t).hasDerivAt
  have e : cornerLength = fun t => roundAbs 1 t * roundSign (1 / 2) (roundSign 1 t) :=
    funext fun t => by rw [cornerLength, neg_turn]
  rw [e]
  erw [(hR.fun_mul hG).deriv]
  have n1 : ∀ x : ℝ, 0 ≤ deriv Real.smoothTransition x := fun x =>
    Real.smoothTransition.monotone.deriv_nonneg
  have h0 := roundAbs_pos one_pos t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 := deriv_roundAbs_pos one_pos (neg_pos.2 ht)
    have h2 := roundSign_pos one_half_pos (roundSign_pos one_pos (neg_pos.2 ht))
    rw [deriv_roundAbs_neg] at h1
    simp only [roundSign_neg] at h2
    simp only [comp_apply]
    refine add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) ?_
    exact mul_nonneg h0.le (mul_nonneg (div_nonneg (n1 _) (by norm_num))
      (div_nonneg (n1 _) one_pos.le))
  · simp only [comp_apply, roundSign_zero, mul_zero, zero_add, zero_div]
    rw [smoothTransition_hasDerivAt_half.deriv]
    positivity
  · have h1 := deriv_roundAbs_pos one_pos ht
    have h2 := roundSign_pos one_half_pos (roundSign_pos one_pos ht)
    refine add_pos_of_pos_of_nonneg (mul_pos h1 h2) ?_
    exact mul_nonneg h0.le (mul_nonneg (div_nonneg (n1 _) (by norm_num))
      (div_nonneg (n1 _) one_pos.le))

/-- A profile and a step for corners of size `2 * κ` that lie in the band of size `κ`: where the
lengths along the branches add up to `x = κ R(t) G(t)`, the profile is `(x - κ R(t)) / 2` and the
step is half of one more than the rounded sign. -/
theorem exists_bandProfile {κ : ℝ} (hκ : 0 < κ) :
    ∃ A ρ : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ ρ ∧ A 0 < 0 ∧
      (∀ x, A x ≤ 0 ∧ A x ≤ x ∧ (|x| ≤ 2 * κ → -(2 * κ) ≤ A x ∧ x - 2 * κ ≤ A x)) ∧
      (∀ x, x ≤ -(2 * κ) → A x = x ∧ ρ x = 0) ∧ (∀ x, 2 * κ ≤ x → A x = 0 ∧ ρ x = 1) ∧
      (∀ t, A (κ * roundAbs 1 t * -turn (roundSign 1 t)) =
          (κ * roundAbs 1 t * -turn (roundSign 1 t) - κ * roundAbs 1 t) / 2 ∧
        ρ (κ * roundAbs 1 t * -turn (roundSign 1 t)) = (1 + roundSign 1 t) / 2) ∧
      (fun t => κ * roundAbs 1 t * -turn (roundSign 1 t)) '' Icc (-2) 2 =
        Icc (-(2 * κ)) (2 * κ) := by
  have hd : ∀ x, 0 < deriv cornerLength x := deriv_cornerLength_pos
  have hsmooth : ContDiff ℝ ∞ cornerLength :=
    (contDiff_roundAbs 1).mul (contDiff_turn.comp (contDiff_roundSign 1)).neg
  obtain ⟨T, hT, hTl, hTr⟩ := PlaneCurves.exists_smooth_inverse hsmooth hd
    (tendsto_id.congr' (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [cornerLength_of_ge (ht.trans (le_abs_self t)), id]))
    (tendsto_id.congr' (by
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
      rw [cornerLength_of_ge (le_abs.2 (.inr (by linarith))), id]))
  have hmono : StrictMono cornerLength := strictMono_of_deriv_pos hd
  have hlen : ∀ t, κ * roundAbs 1 t * -turn (roundSign 1 t) = κ * cornerLength t := fun t =>
    mul_assoc _ _ _
  have hTx : ∀ t, T (κ * cornerLength t / κ) = t := fun t => by
    rw [mul_div_cancel_left₀ _ hκ.ne', hTl]
  set R : ℝ → ℝ := fun x => κ * roundAbs 1 (T (x / κ))
  have hTbig : ∀ x, 2 * κ ≤ |x| → T (x / κ) = x / κ := fun x hx => hmono.injective (by
    rw [hTr, cornerLength_of_ge]
    rw [abs_div, abs_of_pos hκ, le_div_iff₀ hκ]
    linarith)
  have habs : ∀ x, |x| ≤ R x := fun x => by
    have h := congrArg abs (hTr (x / κ))
    rw [cornerLength, abs_mul, abs_div, abs_of_pos hκ, abs_neg,
      abs_of_pos (roundAbs_pos one_pos _)] at h
    have h' := (le_of_eq h.symm).trans (mul_le_of_le_one_right (roundAbs_pos one_pos _).le
      (abs_turn_le _))
    rw [div_le_iff₀ hκ] at h'
    simp only [R]
    linarith
  have hfar : ∀ x, 2 * κ ≤ |x| → R x = |x| := fun x hx => by
    simp only [R, hTbig x hx]
    rw [roundAbs_of_le one_pos (by rw [abs_div, abs_of_pos hκ, le_div_iff₀ hκ]; linarith),
      abs_div, abs_of_pos hκ, mul_div_cancel₀ _ hκ.ne']
  have hnear : ∀ x, |x| ≤ 2 * κ → R x ≤ 2 * κ := fun x hx => by
    have h2 : |x / κ| ≤ 2 := by rwa [abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
    have hT2 : |T (x / κ)| ≤ 2 := by
      rw [abs_le] at h2 ⊢
      constructor <;> rw [← hmono.le_iff_le, hTr, cornerLength_of_ge (by norm_num)]
      exacts [h2.1, h2.2]
    simp only [R]
    nlinarith [roundAbs_le one_pos (show (1 : ℝ) ≤ 2 by norm_num) hT2]
  refine ⟨fun x => (x - R x) / 2, fun x => (1 + roundSign 1 (T (x / κ))) / 2, ?_, ?_, ?_,
    fun x => ⟨by linarith [(abs_le.1 (habs x)).2], by linarith [(abs_le.1 (habs x)).1],
      fun hx => ?_⟩, fun x hx => ?_, fun x hx => ?_, fun t => ?_, ?_⟩
  · exact (contDiff_id.sub (contDiff_const.mul ((contDiff_roundAbs 1).comp
      (hT.comp (contDiff_id.div_const κ))))).div_const 2
  · exact (contDiff_const.add ((contDiff_roundSign 1).comp
      (hT.comp (contDiff_id.div_const κ)))).div_const 2
  · show (0 - κ * roundAbs 1 (T (0 / κ))) / 2 < 0
    have := mul_pos hκ (roundAbs_pos one_pos (T (0 / κ)))
    linarith
  · obtain ⟨a, b⟩ := abs_le.1 hx
    have := hnear x hx
    constructor <;> dsimp only <;> linarith
  · have hb : 2 * κ ≤ |x| := by rw [abs_of_nonpos (by linarith)]; linarith
    refine ⟨by dsimp only; rw [hfar x hb, abs_of_nonpos (by linarith)]; ring, ?_⟩
    dsimp only
    rw [hTbig x hb, ← neg_neg (x / κ), roundSign_neg, roundSign_of_le one_pos]
    · norm_num
    · rw [← neg_div, le_div_iff₀ hκ]; linarith
  · have hb : 2 * κ ≤ |x| := hx.trans (le_abs_self x)
    refine ⟨by dsimp only; rw [hfar x hb, abs_of_nonneg (by linarith)]; ring, ?_⟩
    dsimp only
    rw [hTbig x hb, roundSign_of_le one_pos (by rw [le_div_iff₀ hκ]; linarith)]
    norm_num
  · simp only [hlen, R, hTx, and_self]
  · simp only [hlen]
    rw [← image_image (κ * ·) cornerLength]
    rw [show cornerLength '' Icc (-2) 2 = Icc (-2) 2 from ?_, image_mul_left_Icc hκ.le
      (by norm_num)]
    · congr 1 <;> ring
    · refine Subset.antisymm ?_ fun y hy => ⟨T y, ?_, hTr y⟩
      · rintro _ ⟨t, ⟨a, b⟩, rfl⟩
        exact ⟨(cornerLength_of_ge (t := -2) (by norm_num)).ge.trans (hmono.monotone a),
          (hmono.monotone b).trans (cornerLength_of_ge (t := 2) (by norm_num)).le⟩
      · exact ⟨hmono.le_iff_le.1 (by rw [hTr, cornerLength_of_ge (by norm_num)]; exact hy.1),
          hmono.le_iff_le.1 (by rw [hTr, cornerLength_of_ge (by norm_num)]; exact hy.2)⟩

end Canon.BandAxes

end
