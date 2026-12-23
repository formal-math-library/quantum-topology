/-
The framing number of the blackboard framing of the unknot with one curl.
-/
import Canon.Lemmas.Geometry.RoundCircle
import Canon.Models.KinkedUnknotBand
import Canon.Models.LinkingNumber.FramingNumber

/-!
# The blackboard framing of a curl

The curve `t ↦ (sin t cos t, sin t, c cos t)` projects to a figure eight, a diagram of the unknot
with one crossing.  The blackboard framing of this diagram has the framing number `1` for `c < 0`
and `-1` for `0 < c`, the sign of the crossing.

## Main results

* `KinkedUnknotModel.isFramingNumber_posKinkBand`, `KinkedUnknotModel.isFramingNumber_negKinkBand`.
-/

open Set Function Metric Real unitInterval ParametrizedKnot
open scoped ContDiff

noncomputable section

namespace KinkedUnknotModel

/-- The distance of the level `u` of the band from its core. -/
def kinkWidth (u : ℝ) : ℝ := (2 * u - 1) / 400

/-- The map of the band that lies in the plane about the figure eight. -/
def kinkMap (c : ℝ) (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p.1 : ℂ).re * ((p.1 : ℂ).im - kinkWidth p.2),
    (p.1 : ℂ).im + kinkWidth p.2 * ((p.1 : ℂ).re ^ 2 - (p.1 : ℂ).im ^ 2), c * (p.1 : ℂ).re]

theorem kinkMap_eq_ribbonMap {c : ℝ} (hc : c ≠ 0) (z : Circle) (u : I) :
    (kinkMap c (z, u) 0, kinkMap c (z, u) 1, kinkMap c (z, u) 2) =
      (kinkBand c hc).ribbonMap ((), z, u) := by
  have h : (((FramedLink.band u : I) : ℝ) - 1 / 2) / 100 = kinkWidth u := by
    show ((1 + 2 * (u : ℝ)) / 4 - 1 / 2) / 100 = (2 * (u : ℝ) - 1) / 400
    ring
  show ((z : ℂ).re * ((z : ℂ).im - kinkWidth u),
    (z : ℂ).im + kinkWidth u * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2), c * (z : ℂ).re) = _
  simp only [FramedLink.ribbonMap, kinkBand, ContinuousMap.coe_mk, h, sub_self, mul_zero,
    zero_div, add_zero]

theorem kinkMap_exp (c t u : ℝ) : kinkMap c (Circle.exp t, u) =
    !₂[cos t * (sin t - kinkWidth u), sin t + kinkWidth u * (cos t ^ 2 - sin t ^ 2),
      c * cos t] := by
  simp only [kinkMap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem hasDerivAt_kinkMap_left (c t u : ℝ) :
    HasDerivAt (fun t => kinkMap c (Circle.exp t, u))
      !₂[-sin t * (sin t - kinkWidth u) + cos t * cos t,
        cos t + kinkWidth u * (2 * cos t * -sin t - 2 * sin t * cos t), c * -sin t] t := by
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  have h2 : HasDerivAt (fun t => cos t ^ 2 - sin t ^ 2)
      (2 * cos t * -sin t - 2 * sin t * cos t) t :=
    ((hc.pow 2).sub (hs.pow 2)).congr_deriv (by norm_num)
  simp only [kinkMap_exp]
  exact EuclideanSurface.hasDerivAt_vec3 (hc.mul (hs.sub_const (kinkWidth u)))
    (hs.add (h2.const_mul (kinkWidth u))) (hc.const_mul c)

theorem hasDerivAt_kinkMap_right (c t u : ℝ) :
    HasDerivAt (fun u => kinkMap c (Circle.exp t, u))
      !₂[cos t * -(1 / 200), 1 / 200 * (cos t ^ 2 - sin t ^ 2), 0] u := by
  have hw : HasDerivAt kinkWidth (1 / 200) u :=
    ((((hasDerivAt_id' u).const_mul 2).sub_const 1).div_const 400).congr_deriv (by norm_num)
  simp only [kinkMap_exp]
  exact EuclideanSurface.hasDerivAt_vec3 ((hw.const_sub (sin t)).const_mul (cos t))
    ((hw.mul_const (cos t ^ 2 - sin t ^ 2)).const_add (sin t)) (hasDerivAt_const u (c * cos t))

/-- The band that lies in the plane about the figure eight. -/
def kinkKnottedBand (c : ℝ) (hc : c ≠ 0) : KnottedBand where
  toFun := kinkMap c
  contDiff' := by
    simp only [kinkMap_exp, kinkWidth]
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  injOn' := by
    rintro ⟨z, u⟩ ⟨-, hu⟩ ⟨z', u'⟩ ⟨-, hu'⟩ h
    have h1 := kinkMap_eq_ribbonMap hc z ⟨u, hu⟩
    have h2 := kinkMap_eq_ribbonMap hc z' ⟨u', hu'⟩
    have h3 := congrArg (fun v => (v 0, v 1, v 2)) h
    simp only at h3
    rw [h1, h2] at h3
    have h4 := (kinkBand c hc).injective (a₁ := ((), z, FramedLink.band ⟨u, hu⟩, _))
      (a₂ := ((), z', FramedLink.band ⟨u', hu'⟩, _)) h3
    have h5 := congrArg (fun q => ((q.2.2.1 : I) : ℝ)) h4
    simp only [FramedLink.band] at h5
    exact Prod.ext (congrArg (fun q => q.2.1) h4) (by linarith)
  linearIndependent' t u _ := by
    rw [(hasDerivAt_kinkMap_left c t u).deriv, (hasDerivAt_kinkMap_right c t u).deriv,
      LinearIndependent.pair_iff]
    intro a b hab
    have E0 := congrArg (· 0) hab; have E1 := congrArg (· 1) hab; have E2 := congrArg (· 2) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at E0 E1 E2
    simp only [Matrix.cons_val] at E0 E1 E2
    have hsc := sin_sq_add_cos_sq t
    have h : a * sin t = 0 := by
      have : a * sin t * c = 0 := by linear_combination -E2
      exact (mul_eq_zero.1 this).resolve_right hc
    rcases mul_eq_zero.1 h with rfl | h
    · refine ⟨rfl, ?_⟩
      have h0 : b * cos t = 0 := by linear_combination -200 * E0
      have h1 : b * (cos t ^ 2 - sin t ^ 2) = 0 := by linear_combination 200 * E1
      linear_combination 2 * cos t * h0 - h1 - b * hsc
    · rw [h] at E0 E1 hsc
      have h0 : a = b * cos t / 200 := by linear_combination E0 - a * hsc
      have h1 : b = 0 := by
        rw [h0] at E1
        linear_combination 100 * E1 - b * hsc
      exact ⟨by rw [h0, h1]; ring, h1⟩

variable {c : ℝ} (hc : c ≠ 0)

/-- An embedded disc spanning the core of the band. -/
def kinkDiskMap (c : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (w.re * (w.im + (1 - w.re ^ 2 - w.im ^ 2))) • !₂[1, 0, 0] + w.im • !₂[0, 1, 0] +
    (c * w.re) • !₂[0, 0, 1]

theorem kinkDiskMap_apply (c : ℝ) (w : ℂ) : kinkDiskMap c w =
    !₂[w.re * (w.im + (1 - w.re ^ 2 - w.im ^ 2)), w.im, c * w.re] := by
  ext i
  fin_cases i <;> simp [kinkDiskMap]

theorem hasFDerivAt_kinkDiskMap (c : ℝ) (w : ℂ) : HasFDerivAt (kinkDiskMap c)
    (((w.im + (1 - w.re ^ 2 - w.im ^ 2) - 2 * w.re ^ 2) • Complex.reCLM +
        (w.re * (1 - 2 * w.im)) • Complex.imCLM).smulRight
          (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      Complex.imCLM.smulRight (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        (c • Complex.reCLM).smulRight (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) w := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have h1 := hr.mul (hi.add (((hr.pow 2).const_sub 1).sub (hi.pow 2)))
  have h2 := ((h1.smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))).add
    (hi.smul_const (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))).add
      ((hr.const_mul c).smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
  refine HasFDerivAt.congr_fderiv h2 ?_
  ext v i
  fin_cases i <;> simp
  ring

/-- The disc as a disc spanned by the core of the band. -/
def kinkDisk : (kinkKnottedBand c hc).core.SpanningDisk where
  toFun := kinkDiskMap c
  contDiff' := by
    have hr : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
    exact (((hr.mul (hi.add ((contDiff_const.sub (hr.pow 2)).sub (hi.pow 2)))).smul
      contDiff_const).add (hi.smul contDiff_const)).add ((contDiff_const.mul hr).smul contDiff_const)
  injective_fderiv' w _ v v' h := by
    rw [(hasFDerivAt_kinkDiskMap c w).fderiv] at h
    have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
    simp [hc] at h1 h2
    exact Complex.ext h2 h1
  boundary' z := by
    have h : 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 := by
      linear_combination -KnottedBand.circle_re_sq_add_im_sq z
    show kinkDiskMap c z = kinkMap c (z, 1 / 2)
    simp [kinkDiskMap_apply, kinkMap, kinkWidth, h]

/-- The edge of the band meets the disc only where it passes over the point `i (1 - 1 / 400)`. -/
theorem eq_of_mem_kinkDisk {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {z : Circle}
    (h : (kinkDisk hc).toFun w = (kinkKnottedBand c hc).pushoff z) :
    (z : ℂ).re = 0 ∧ (z : ℂ).im = 1 ∧ w = ⟨0, 1 - 1 / 400⟩ := by
  have h' : kinkDiskMap c w = kinkMap c (z, 1) := h
  rw [kinkDiskMap_apply] at h'
  have h0 := congrArg (· 0) h'; have h1 := congrArg (· 1) h'; have h2 := congrArg (· 2) h'
  simp [kinkMap, kinkWidth, hc] at h0 h1 h2
  have hz := KnottedBand.circle_re_sq_add_im_sq z
  have hK : 0 ≤ 1 - w.re ^ 2 - w.im ^ 2 := by
    have h3 : ‖w‖ ^ 2 ≤ 1 := by
      have h4 : ‖w‖ ≤ 1 := by simpa using hw
      nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at h3
    linarith
  have h3 : (z : ℂ).re * (1 / 200 * (z : ℂ).re ^ 2 + (1 - w.re ^ 2 - w.im ^ 2)) = 0 := by
    linear_combination h0 - (w.im + (1 - w.re ^ 2 - w.im ^ 2)) * h2 - (z : ℂ).re * h1 +
      1 / 400 * (z : ℂ).re * hz
  have hC : (z : ℂ).re = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (z : ℂ).re])
  rw [hC] at h1 h2 hz
  have hS : (z : ℂ).im = 1 := by
    have h4 : ((z : ℂ).im - 1) * ((z : ℂ).im + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exfalso
      have h6 : (z : ℂ).im = -1 := by linarith
      rw [h6] at h1
      rw [h1, h2] at hK
      norm_num at hK
  refine ⟨hC, hS, Complex.ext h2 ?_⟩
  rw [h1, hS]
  norm_num

theorem kinkDisk_eq_pushoff : (kinkDisk hc).toFun ⟨0, 1 - 1 / 400⟩ =
    (kinkKnottedBand c hc).pushoff (Circle.exp (π / 2)) := by
  show kinkDiskMap c _ = kinkMap c (Circle.exp (π / 2), 1)
  rw [kinkDiskMap_apply, kinkMap_exp, cos_pi_div_two, sin_pi_div_two]
  norm_num [kinkWidth]

theorem mem_closedBall_kink : (⟨0, 1 - 1 / 400⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have h : (⟨0, 1 - 1 / 400⟩ : ℂ) = ((1 - 1 / 400 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_le]
  constructor <;> norm_num

theorem intersections_kink : (kinkDisk hc).intersections (kinkKnottedBand c hc).pushoff =
    {⟨0, 1 - 1 / 400⟩} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨mem_closedBall_kink, Circle.exp (π / 2), (kinkDisk_eq_pushoff hc).symm⟩, ?_⟩
  rintro w ⟨hw, z, hz⟩
  exact (eq_of_mem_kinkDisk hc hw hz.symm).2.2

/-- Where the edge of the band meets the disc, the frame has the sign of `-c`. -/
theorem frameDet_kink {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {t : ℝ}
    (h : (kinkDisk hc).toFun w = (kinkKnottedBand c hc).pushoff (Circle.exp t)) :
    (kinkDisk hc).frameDet (kinkKnottedBand c hc).pushoff w t =
      -c * (1 - (1 - 1 / 400) ^ 2) := by
  obtain ⟨h1, h2, rfl⟩ := eq_of_mem_kinkDisk hc hw h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h2
  have hv : (kinkKnottedBand c hc).pushoff.velocity t =
      deriv (fun t => kinkMap c (Circle.exp t, 1)) t := rfl
  have hD : (kinkDisk hc).toFun = kinkDiskMap c := rfl
  rw [SpanningDisk.frameDet, hv, (hasDerivAt_kinkMap_left c t 1).deriv, hD,
    (hasFDerivAt_kinkDiskMap c _).fderiv, h1, h2]
  simp [Matrix.det_fin_three, kinkWidth]
  ring

theorem isTransverse_kink : (kinkDisk hc).IsTransverse (kinkKnottedBand c hc).pushoff := by
  refine ⟨by rw [intersections_kink]; exact finite_singleton _, fun w hw t ht => ?_⟩
  rw [frameDet_kink hc hw.1 ht]
  exact mul_ne_zero (neg_ne_zero.2 hc) (by norm_num)

theorem disjoint_kink : Disjoint (range (kinkKnottedBand c hc).core)
    (range (kinkKnottedBand c hc).pushoff) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  have h := congrArg Prod.snd ((kinkKnottedBand c hc).injOn' (x₁ := (w, 1)) (x₂ := (z, 1 / 2))
    ⟨mem_univ _, zero_le_one, le_rfl⟩ ⟨mem_univ _, by norm_num, by norm_num⟩ hw)
  norm_num at h

/-- For `c < 0` the band has the self-linking number `1`. -/
theorem isSelfLinkingNumber_kink_of_neg (h : c < 0) :
    (kinkKnottedBand c hc).IsSelfLinkingNumber 1 := by
  refine ⟨disjoint_kink hc, kinkDisk hc, isTransverse_kink hc, ?_⟩
  have hp : ∃ t, (kinkDisk hc).toFun ⟨0, 1 - 1 / 400⟩ =
      (kinkKnottedBand c hc).pushoff (Circle.exp t) ∧
      0 < (kinkDisk hc).frameDet (kinkKnottedBand c hc).pushoff ⟨0, 1 - 1 / 400⟩ t :=
    ⟨π / 2, kinkDisk_eq_pushoff hc, by
      rw [frameDet_kink hc mem_closedBall_kink (kinkDisk_eq_pushoff hc)]
      exact mul_pos (neg_pos.2 h) (by norm_num)⟩
  rw [SpanningDisk.intersectionNumber, intersections_kink, finsum_mem_singleton,
    SpanningDisk.localSign, if_pos hp]

/-- For `0 < c` the band has the self-linking number `-1`. -/
theorem isSelfLinkingNumber_kink_of_pos (h : 0 < c) :
    (kinkKnottedBand c hc).IsSelfLinkingNumber (-1) := by
  refine ⟨disjoint_kink hc, kinkDisk hc, isTransverse_kink hc, ?_⟩
  have hk : (0 : ℝ) < 1 - (1 - 1 / 400) ^ 2 := by norm_num
  have hn : ¬ ∃ t, (kinkDisk hc).toFun ⟨0, 1 - 1 / 400⟩ =
      (kinkKnottedBand c hc).pushoff (Circle.exp t) ∧
      0 < (kinkDisk hc).frameDet (kinkKnottedBand c hc).pushoff ⟨0, 1 - 1 / 400⟩ t := by
    rintro ⟨t, ht, hp⟩
    rw [frameDet_kink hc mem_closedBall_kink ht] at hp
    nlinarith
  have hp : ∃ t, (kinkDisk hc).toFun ⟨0, 1 - 1 / 400⟩ =
      (kinkKnottedBand c hc).pushoff (Circle.exp t) ∧
      (kinkDisk hc).frameDet (kinkKnottedBand c hc).pushoff ⟨0, 1 - 1 / 400⟩ t < 0 :=
    ⟨π / 2, kinkDisk_eq_pushoff hc, by
      rw [frameDet_kink hc mem_closedBall_kink (kinkDisk_eq_pushoff hc)]
      nlinarith⟩
  rw [SpanningDisk.intersectionNumber, intersections_kink, finsum_mem_singleton,
    SpanningDisk.localSign, if_neg hn, if_pos hp]

theorem isFramingNumber_kinkBand {n : ℤ} (h : (kinkKnottedBand c hc).IsSelfLinkingNumber n) :
    (kinkBand c hc).IsFramingNumber () n := by
  refine ⟨kinkKnottedBand c hc, h, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩
    exact ⟨(z, ⟨u, hu⟩), (kinkMap_eq_ribbonMap hc z ⟨u, hu⟩).symm⟩
  · rintro ⟨⟨z, u⟩, rfl⟩
    exact ⟨(z, (u : ℝ)), ⟨mem_univ _, u.2⟩, kinkMap_eq_ribbonMap hc z u⟩

/-- The blackboard framing of the unknot with one positive curl has the framing number `1`. -/
theorem isFramingNumber_posKinkBand : posKinkBand.IsFramingNumber () 1 :=
  isFramingNumber_kinkBand _ (isSelfLinkingNumber_kink_of_neg _ (by norm_num))

/-- The blackboard framing of the unknot with one negative curl has the framing number `-1`. -/
theorem isFramingNumber_negKinkBand : negKinkBand.IsFramingNumber () (-1) :=
  isFramingNumber_kinkBand _ (isSelfLinkingNumber_kink_of_pos _ one_pos)

end KinkedUnknotModel
