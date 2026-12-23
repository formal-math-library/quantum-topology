import Canon.Topology.Knot.LinkingNumber
import Canon.Models.LinkingNumber.Disk

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e₁" => (!₂[1, 0, 0] : ℝ³)
local notation "e₂" => (!₂[0, 1, 0] : ℝ³)
local notation "e₃" => (!₂[0, 0, 1] : ℝ³)

noncomputable section

namespace MeridianCurves

open Function Set Metric Real ParametrizedKnot
open scoped ContDiff

/-- The squares of the coordinates of a point of the unit circle add up to `1`. -/
lemma circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

/-- A point of the closed unit disc has real part in `[-1, 1]`. -/
lemma re_le_of_disk {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : -1 ≤ w.re ∧ w.re ≤ 1 :=
  abs_le.1 ((Complex.abs_re_le_norm w).trans (by simpa using hw))

/-- A real number whose square is `1` and which is not positive is `-1`. -/
lemma eq_neg_one_of_sq {x : ℝ} (h : x ^ 2 = 1) (h' : x ≤ 0) : x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · linarith

/-- The plane map `w ↦ (re w, im w, 0)`. -/
noncomputable def planeMap : ℂ →L[ℝ] ℝ³ :=
  Complex.reCLM.smulRight e₁ + Complex.imCLM.smulRight e₂

/-- The plane map in coordinates. -/
lemma planeMap_apply (w : ℂ) : planeMap w = w.re • e₁ + w.im • e₂ := by simp [planeMap]

/-- The derivative of `t ↦ cos t • e + sin t • f`. -/
lemma hasDerivAt_circ (e f : ℝ³) (t : ℝ) :
    HasDerivAt (fun t => cos t • e + sin t • f) (-sin t • e + cos t • f) t :=
  ((hasDerivAt_cos t).smul_const e).add ((hasDerivAt_sin t).smul_const f)

/-- The unit circle `z ↦ (re z, im z, 0)`, oriented counterclockwise. -/
noncomputable def unitCircle : ParametrizedKnot where
  toFun z := (z : ℂ).re • e₁ + (z : ℂ).im • e₂
  injective' z w hzw := by
    have h0 := congrArg (· 0) hzw; have h1 := congrArg (· 1) hzw
    simp at h0 h1
    exact Circle.ext (Complex.ext h0 h1)
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [(hasDerivAt_circ e₁ e₂ t).deriv]
    intro h0
    have hp0 := congrArg (· 0) h0; have hp1 := congrArg (· 1) h0
    simp at hp0 hp1
    have := sin_sq_add_cos_sq t
    rw [hp0, hp1] at this
    norm_num at this

/-- The unit circle in coordinates. -/
lemma unitCircle_apply (z : Circle) : unitCircle z = (z : ℂ).re • e₁ + (z : ℂ).im • e₂ := rfl

/-- The flat unit disc `w ↦ (re w, im w, 0)` spanning the unit circle. -/
noncomputable def flatDisk : unitCircle.SpanningDisk where
  toFun := ⇑planeMap
  contDiff' := planeMap.contDiff
  injective_fderiv' w _ a b hab := by
    rw [ContinuousLinearMap.fderiv] at hab
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    simp [planeMap_apply] at h0 h1
    exact Complex.ext h0 h1
  boundary' z := by rw [unitCircle_apply, planeMap_apply]

/-- The frame determinant of the flat disc is the `z`-component of the velocity of `B`. -/
lemma frameDet_flatDisk (B : ParametrizedKnot) (w : ℂ) (t : ℝ) :
    flatDisk.frameDet B w t = B.velocity t 2 := by
  simp only [SpanningDisk.frameDet, flatDisk, ContinuousLinearMap.fderiv]
  simp [Matrix.det_fin_three, planeMap_apply, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]

/-- The derivative of `t ↦ e^{2 cos t} • e₁ + (s sin t) • e₃`. -/
lemma hasDerivAt_merid (s t : ℝ) :
    HasDerivAt (fun t => Real.exp (2 * cos t) • e₁ + (s * sin t) • e₃)
      ((Real.exp (2 * cos t) * (2 * -sin t)) • e₁ + (s * cos t) • e₃) t :=
  ((((hasDerivAt_cos t).const_mul 2).exp).smul_const e₁).add
    (((hasDerivAt_sin t).const_mul s).smul_const e₃)

/-- The curve `w ↦ (e^{2 re w}, 0, s im w)` of the `(x, z)`-plane, a smooth knot for `s ≠ 0`:
the meridian of the standard tube for `s = -2`, of the mirrored tube for `s = 2`. -/
noncomputable def meridianKnot (s : ℝ) (hs : s ≠ 0) : ParametrizedKnot where
  toFun w := Real.exp (2 * (w : ℂ).re) • e₁ + (s * (w : ℂ).im) • e₃
  injective' z w hzw := by
    have h0 := congrArg (· 0) hzw; have h2 := congrArg (· 2) hzw
    simp [hs] at h0 h2
    exact Circle.ext (Complex.ext h0 h2)
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [(hasDerivAt_merid s t).deriv]
    intro h0
    have hp0 := congrArg (· 0) h0; have hp2 := congrArg (· 2) h0
    simp [hs, (Real.exp_pos _).ne'] at hp0 hp2
    have := sin_sq_add_cos_sq t
    rw [hp0, hp2] at this
    norm_num at this

/-- The meridian curve in coordinates. -/
lemma meridianKnot_apply (s : ℝ) (hs : s ≠ 0) (w : Circle) :
    meridianKnot s hs w = Real.exp (2 * (w : ℂ).re) • e₁ + (s * (w : ℂ).im) • e₃ := rfl

/-- The meridian curve at the parameter `e^{it}`. -/
lemma meridianKnot_exp (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    meridianKnot s hs (Circle.exp t) = Real.exp (2 * cos t) • e₁ + (s * sin t) • e₃ := by
  simp only [meridianKnot_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The `z`-component of the velocity of the meridian curve is `s cos t`. -/
lemma meridianKnot_velocity (s : ℝ) (hs : s ≠ 0) (t : ℝ) :
    (meridianKnot s hs).velocity t 2 = s * cos t := by
  have hv : (meridianKnot s hs).velocity t =
      (Real.exp (2 * cos t) * (2 * -sin t)) • e₁ + (s * cos t) • e₃ := by
    simp only [ParametrizedKnot.velocity, meridianKnot_exp]
    exact (hasDerivAt_merid s t).deriv
  rw [hv]
  simp

/-- Where the flat disc meets the meridian curve at the parameter `e^{it}`, `cos t = -1`. -/
lemma merid_cos (s : ℝ) (hs : s ≠ 0) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) (t : ℝ)
    (ht : flatDisk.toFun w = meridianKnot s hs (Circle.exp t)) : cos t = -1 := by
  have ht' : planeMap w = Real.exp (2 * cos t) • e₁ + (s * sin t) • e₃ := by
    rw [← meridianKnot_exp s hs]; exact ht
  have h0 := congrArg (· 0) ht'; have h2 := congrArg (· 2) ht'
  simp [planeMap_apply, hs] at h0 h2
  have hw1 := (re_le_of_disk hw).2
  have hc : cos t ^ 2 = 1 := by simpa [h2] using sin_sq_add_cos_sq t
  refine eq_neg_one_of_sq hc ?_
  by_contra hpos
  have : (1 : ℝ) < Real.exp (2 * cos t) := Real.one_lt_exp_iff.2 (by linarith)
  linarith

/-- The flat disc meets the meridian curve at the single point `w = e^{-2}`. -/
lemma merid_intersections (s : ℝ) (hs : s ≠ 0) :
    flatDisk.intersections (meridianKnot s hs) = {((Real.exp (-2) : ℝ) : ℂ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, Circle.exp π, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by norm_num)
  · show _ = planeMap _
    rw [meridianKnot_exp, cos_pi, sin_pi, planeMap_apply, Complex.ofReal_re, Complex.ofReal_im]
    simp
  · rintro w ⟨hw, z, hz⟩
    have hz' : planeMap w = Real.exp (2 * (z : ℂ).re) • e₁ + (s * (z : ℂ).im) • e₃ := hz.symm
    have h0 := congrArg (· 0) hz'; have h1 := congrArg (· 1) hz'
    have h2 := congrArg (· 2) hz'
    simp [planeMap_apply, hs] at h0 h1 h2
    have hw1 := (re_le_of_disk hw).2
    have hc : (z : ℂ).re ^ 2 = 1 := by simpa [h2] using circle_sq z
    have hre : (z : ℂ).re = -1 := by
      refine eq_neg_one_of_sq hc ?_
      by_contra hpos
      have : (1 : ℝ) < Real.exp (2 * (z : ℂ).re) := Real.one_lt_exp_iff.2 (by linarith)
      linarith
    apply Complex.ext
    · rw [Complex.ofReal_re, h0, hre]
      norm_num
    · rw [Complex.ofReal_im, h1]

/-- The flat disc is transverse to the meridian curve. -/
lemma merid_isTransverse (s : ℝ) (hs : s ≠ 0) :
    flatDisk.IsTransverse (meridianKnot s hs) := by
  refine ⟨by rw [merid_intersections]; exact finite_singleton _, fun w hw t ht => ?_⟩
  rw [frameDet_flatDisk, meridianKnot_velocity, merid_cos s hs hw.1 t ht]
  simpa using hs

/-- The point `e^{-2}` of the disc is `meridianKnot s (e^{iπ})`, with frame determinant `-s`. -/
lemma merid_at_pi (s : ℝ) (hs : s ≠ 0) :
    flatDisk.toFun ((Real.exp (-2) : ℝ) : ℂ) = meridianKnot s hs (Circle.exp π) ∧
      flatDisk.frameDet (meridianKnot s hs) ((Real.exp (-2) : ℝ) : ℂ) π = -s := by
  refine ⟨?_, ?_⟩
  · show planeMap _ = _
    rw [meridianKnot_exp, cos_pi, sin_pi, planeMap_apply, Complex.ofReal_re, Complex.ofReal_im]
    simp
  · rw [frameDet_flatDisk, meridianKnot_velocity, cos_pi]
    ring

/-- The sign of the intersection point is `+1` when `s < 0`. -/
lemma merid_localSign_of_neg (s : ℝ) (hs : s ≠ 0) (hneg : s < 0) :
    flatDisk.localSign (meridianKnot s hs) ((Real.exp (-2) : ℝ) : ℂ) = 1 := by
  have hpos : ∃ t, flatDisk.toFun ((Real.exp (-2) : ℝ) : ℂ) = meridianKnot s hs (Circle.exp t) ∧
      0 < flatDisk.frameDet (meridianKnot s hs) ((Real.exp (-2) : ℝ) : ℂ) t :=
    ⟨π, (merid_at_pi s hs).1, by rw [(merid_at_pi s hs).2]; linarith⟩
  rw [SpanningDisk.localSign, if_pos hpos]

/-- The sign of the intersection point is `-1` when `0 < s`. -/
lemma merid_localSign_of_pos (s : ℝ) (hs : s ≠ 0) (hpos' : 0 < s) :
    flatDisk.localSign (meridianKnot s hs) ((Real.exp (-2) : ℝ) : ℂ) = -1 := by
  have hm : (((Real.exp (-2) : ℝ) : ℂ)) ∈ closedBall (0 : ℂ) 1 :=
    (merid_intersections s hs ▸ mem_singleton _ : _ ∈ flatDisk.intersections _).1
  have hnot : ¬ ∃ t, flatDisk.toFun ((Real.exp (-2) : ℝ) : ℂ) =
      meridianKnot s hs (Circle.exp t) ∧
      0 < flatDisk.frameDet (meridianKnot s hs) ((Real.exp (-2) : ℝ) : ℂ) t := by
    rintro ⟨t, ht, hp⟩
    rw [frameDet_flatDisk, meridianKnot_velocity, merid_cos s hs hm t ht] at hp
    linarith
  have hn : ∃ t, flatDisk.toFun ((Real.exp (-2) : ℝ) : ℂ) = meridianKnot s hs (Circle.exp t) ∧
      flatDisk.frameDet (meridianKnot s hs) ((Real.exp (-2) : ℝ) : ℂ) t < 0 :=
    ⟨π, (merid_at_pi s hs).1, by rw [(merid_at_pi s hs).2]; linarith⟩
  rw [SpanningDisk.localSign, if_neg hnot, if_pos hn]

/-- The unit circle and the meridian curve are disjoint. -/
lemma merid_disjoint (s : ℝ) (hs : s ≠ 0) :
    Disjoint (range unitCircle) (range (meridianKnot s hs)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  rw [unitCircle_apply, meridianKnot_apply] at hw
  have h0 := congrArg (· 0) hw; have h1 := congrArg (· 1) hw; have h2 := congrArg (· 2) hw
  simp [hs] at h0 h1 h2
  have hz := circle_sq z
  have hw' := circle_sq w
  rw [← h1] at hz
  rw [h2] at hw'
  have hre : (z : ℂ).re = 1 := by
    have hz1 : (z : ℂ).re ^ 2 = 1 := by simpa using hz
    have hp : 0 < (z : ℂ).re := h0 ▸ Real.exp_pos _
    nlinarith
  rw [hre] at h0
  have : 2 * (w : ℂ).re = 0 := by
    exact Real.exp_eq_one_iff (2 * (w : ℂ).re) |>.1 h0
  have hw0 : (w : ℂ).re = 0 := by linarith
  rw [hw0] at hw'
  norm_num at hw'

/-- The linking number of the unit circle with the meridian curve is `+1` for `s < 0`. -/
theorem isLinkingNumber_merid_of_neg (s : ℝ) (hs : s ≠ 0) (hneg : s < 0) :
    unitCircle.IsLinkingNumber (meridianKnot s hs) 1 := by
  refine ⟨merid_disjoint s hs, flatDisk, merid_isTransverse s hs, ?_⟩
  rw [SpanningDisk.intersectionNumber, merid_intersections, finsum_mem_singleton,
    merid_localSign_of_neg s hs hneg]

/-- The linking number of the unit circle with the meridian curve is `-1` for `0 < s`. -/
theorem isLinkingNumber_merid_of_pos (s : ℝ) (hs : s ≠ 0) (hpos : 0 < s) :
    unitCircle.IsLinkingNumber (meridianKnot s hs) (-1) := by
  refine ⟨merid_disjoint s hs, flatDisk, merid_isTransverse s hs, ?_⟩
  rw [SpanningDisk.intersectionNumber, merid_intersections, finsum_mem_singleton,
    merid_localSign_of_pos s hs hpos]

/-- `IsLinkingNumber A B` has at most one value: every transverse spanning disc counts the
passage-count `lkCount` (`Linking.Disk.lkCount_eq_sum`). -/
theorem isLinkingNumber_unique (A B : ParametrizedKnot) (n m : ℤ) (hn : A.IsLinkingNumber B n)
    (hm : A.IsLinkingNumber B m) : n = m := by
  obtain ⟨hAB, D, hT, rfl⟩ := hn
  obtain ⟨-, D', hT', rfl⟩ := hm
  exact (Linking.Disk.lkCount_eq_sum A B hAB D.toFun D.contDiff' D.boundary' hT).symm.trans
    (Linking.Disk.lkCount_eq_sum A B hAB D'.toFun D'.contDiff' D'.boundary' hT')

/-- The velocity of the unit circle. -/
lemma unitCircle_velocity (t : ℝ) : unitCircle.velocity t = -sin t • e₁ + cos t • e₂ := by
  have h : (fun t => unitCircle (Circle.exp t)) = fun t => cos t • e₁ + sin t • e₂ := by
    funext t
    simp only [unitCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  simp only [ParametrizedKnot.velocity, h]
  exact (hasDerivAt_circ e₁ e₂ t).deriv

/-- The map `w ↦ (e^{2 re w}, 0, s im w)` of the plane, a disc spanning the meridian curve. -/
noncomputable def merDiskMap (s : ℝ) (w : ℂ) : ℝ³ :=
  Real.exp (2 * w.re) • e₁ + (s * w.im) • e₃

/-- The derivative of `merDiskMap s` at `w`. -/
lemma hasFDerivAt_merDiskMap (s : ℝ) (w : ℂ) : HasFDerivAt (merDiskMap s)
    ((Real.exp (2 * w.re) • ((2 : ℝ) • Complex.reCLM)).smulRight e₁ +
      (s • Complex.imCLM).smulRight e₃) w :=
  (((Complex.reCLM.hasFDerivAt).const_mul 2).exp.smul_const e₁).add
    ((Complex.imCLM.hasFDerivAt.const_mul s).smul_const e₃)

/-- The derivative of `merDiskMap s` at `w` in the direction `1`. -/
lemma fderiv_merDiskMap_one (s : ℝ) (w : ℂ) :
    fderiv ℝ (merDiskMap s) w 1 = (Real.exp (2 * w.re) * 2) • e₁ := by
  rw [(hasFDerivAt_merDiskMap s w).fderiv]
  simp

/-- The derivative of `merDiskMap s` at `w` in the direction `i`. -/
lemma fderiv_merDiskMap_I (s : ℝ) (w : ℂ) :
    fderiv ℝ (merDiskMap s) w Complex.I = s • e₃ := by
  rw [(hasFDerivAt_merDiskMap s w).fderiv]
  simp

/-- The disc `merDiskMap s` spanning the meridian curve `meridianKnot s`. -/
noncomputable def merDisk (s : ℝ) (hs : s ≠ 0) : (meridianKnot s hs).SpanningDisk where
  toFun := merDiskMap s
  contDiff' :=
    ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).smul contDiff_const).add
      ((contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const)
  injective_fderiv' w _ a b hab := by
    have hd := (hasFDerivAt_merDiskMap s w).fderiv
    rw [hd] at hab
    have h0 := congrArg (· 0) hab; have h2 := congrArg (· 2) hab
    simp [hs, (Real.exp_pos _).ne'] at h0 h2
    exact Complex.ext h0 h2
  boundary' z := rfl

/-- The frame determinant of `merDisk s` against the unit circle. -/
lemma frameDet_merDisk (s : ℝ) (hs : s ≠ 0) (w : ℂ) (t : ℝ) :
    (merDisk s hs).frameDet unitCircle w t = -(2 * s * Real.exp (2 * w.re) * cos t) := by
  simp only [SpanningDisk.frameDet, merDisk, fderiv_merDiskMap_one, fderiv_merDiskMap_I,
    unitCircle_velocity]
  simp [Matrix.det_fin_three, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

/-- Where `merDisk s` meets the unit circle at the parameter `e^{it}`: `w = 0` and `cos t = 1`. -/
lemma merDisk_hit (s : ℝ) (hs : s ≠ 0) {w : ℂ} (t : ℝ)
    (ht : (merDisk s hs).toFun w = unitCircle (Circle.exp t)) : w = 0 ∧ cos t = 1 := by
  have ht' : Real.exp (2 * w.re) • e₁ + (s * w.im) • e₃ = cos t • e₁ + sin t • e₂ := by
    have h := ht
    simp only [unitCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at h
    exact h
  have h0 := congrArg (· 0) ht'; have h1 := congrArg (· 1) ht'
  have h2 := congrArg (· 2) ht'
  simp [hs] at h0 h1 h2
  have hc : cos t ^ 2 = 1 := by simpa [← h1] using sin_sq_add_cos_sq t
  have hcpos : 0 < cos t := h0 ▸ Real.exp_pos _
  have hc1 : cos t = 1 := by nlinarith
  rw [hc1] at h0
  have hre : w.re = 0 := by linarith [Real.exp_eq_one_iff (2 * w.re) |>.1 h0]
  exact ⟨Complex.ext hre h2, hc1⟩

/-- `merDisk s` meets the unit circle only at its centre. -/
lemma merDisk_intersections (s : ℝ) (hs : s ≠ 0) :
    (merDisk s hs).intersections unitCircle = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp, Circle.exp 0, ?_⟩, ?_⟩
  · show unitCircle _ = merDiskMap s 0
    rw [unitCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, merDiskMap]
    simp
  · rintro w ⟨-, z, hz⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact (merDisk_hit s hs t hz.symm).1

/-- `merDisk s` is transverse to the unit circle. -/
lemma merDisk_isTransverse (s : ℝ) (hs : s ≠ 0) :
    (merDisk s hs).IsTransverse unitCircle := by
  refine ⟨by rw [merDisk_intersections]; exact finite_singleton _, fun w _ t ht => ?_⟩
  obtain ⟨rfl, hc⟩ := merDisk_hit s hs t ht
  rw [frameDet_merDisk, hc]
  simpa using hs

/-- The centre of `merDisk s` lies on the unit circle at `t = 0`, with frame determinant `-2s`. -/
lemma merDisk_at_zero (s : ℝ) (hs : s ≠ 0) :
    (merDisk s hs).toFun 0 = unitCircle (Circle.exp 0) ∧
      (merDisk s hs).frameDet unitCircle 0 0 = -(2 * s) := by
  refine ⟨?_, ?_⟩
  · show merDiskMap s 0 = unitCircle _
    rw [unitCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, merDiskMap]
    simp
  · rw [frameDet_merDisk]
    simp

/-- The linking number of the meridian curve with the unit circle is `+1` for `s < 0`. -/
theorem isLinkingNumber_merid_circle_of_neg (s : ℝ) (hs : s ≠ 0) (hneg : s < 0) :
    (meridianKnot s hs).IsLinkingNumber unitCircle 1 := by
  refine ⟨(merid_disjoint s hs).symm, merDisk s hs, merDisk_isTransverse s hs, ?_⟩
  have hpos : ∃ t, (merDisk s hs).toFun 0 = unitCircle (Circle.exp t) ∧
      0 < (merDisk s hs).frameDet unitCircle 0 t :=
    ⟨0, (merDisk_at_zero s hs).1, by rw [(merDisk_at_zero s hs).2]; linarith⟩
  rw [SpanningDisk.intersectionNumber, merDisk_intersections, finsum_mem_singleton,
    SpanningDisk.localSign, if_pos hpos]

/-- The linking number of the meridian curve with the unit circle is `-1` for `0 < s`. -/
theorem isLinkingNumber_merid_circle_of_pos (s : ℝ) (hs : s ≠ 0) (hpos' : 0 < s) :
    (meridianKnot s hs).IsLinkingNumber unitCircle (-1) := by
  refine ⟨(merid_disjoint s hs).symm, merDisk s hs, merDisk_isTransverse s hs, ?_⟩
  have hnot : ¬ ∃ t, (merDisk s hs).toFun 0 = unitCircle (Circle.exp t) ∧
      0 < (merDisk s hs).frameDet unitCircle 0 t := by
    rintro ⟨t, ht, hp⟩
    rw [frameDet_merDisk, (merDisk_hit s hs t ht).2] at hp
    simp at hp
    linarith
  have hn : ∃ t, (merDisk s hs).toFun 0 = unitCircle (Circle.exp t) ∧
      (merDisk s hs).frameDet unitCircle 0 t < 0 :=
    ⟨0, (merDisk_at_zero s hs).1, by rw [(merDisk_at_zero s hs).2]; linarith⟩
  rw [SpanningDisk.intersectionNumber, merDisk_intersections, finsum_mem_singleton,
    SpanningDisk.localSign, if_neg hnot, if_pos hn]

end MeridianCurves
