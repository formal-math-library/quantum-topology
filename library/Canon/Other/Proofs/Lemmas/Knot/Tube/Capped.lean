import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The tube of a capped knot

A knot that follows the round circle on an arc and is in `x < 0` off it has, for every small
radius, a Seifert-framed smooth tube which is the standard tube over most of that arc and keeps
to one side of the plane `x = 0` elsewhere.

## Main results

* `Canon.Knot.exists_cappedTube`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The plane shrunk into the disc of radius `η`. -/
def discShrink (η : ℝ) (w : ℂ) : ℂ :=
  ((η / √(1 + Complex.normSq w) : ℝ) : ℂ) * w

/-- Space shrunk into the tube of radius `η` about the first axis. -/
def axisShrink (η : ℝ) (u : E) : E :=
  !₂[u 0, (discShrink η ⟨u 1, u 2⟩).re, (discShrink η ⟨u 1, u 2⟩).im]

lemma circlePlane_axisShrink (η : ℝ) (u : E) :
    circlePlane (axisShrink η u) = (Circle.exp (u 0), discShrink η (circlePlane u).2) := by
  simp [circlePlane_apply, axisShrink]

lemma norm_discShrink_lt {η : ℝ} (hη : 0 < η) (w : ℂ) : ‖discShrink η w‖ < η := by
  have h1 : 0 < 1 + Complex.normSq w := one_add_normSq_pos w
  rw [discShrink, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_lt_iff₀ (sqrt_pos.2 h1)]
  refine mul_lt_mul_of_pos_left (lt_sqrt_of_sq_lt ?_) hη
  rw [Complex.sq_norm]
  linarith

lemma normSq_discShrink (η : ℝ) (w : ℂ) :
    Complex.normSq (discShrink η w) = η ^ 2 / (1 + Complex.normSq w) * Complex.normSq w := by
  rw [discShrink, map_mul, Complex.normSq_ofReal, ← sq, div_pow, sq_sqrt (one_add_normSq_pos w).le]

lemma discShrink_injective {η : ℝ} (hη : 0 < η) :
    Function.Injective (discShrink η) := fun w w' e => by
  have h0 : ∀ x : ℂ, 0 < η / √(1 + Complex.normSq x) :=
    fun x => div_pos hη (sqrt_pos.2 (one_add_normSq_pos x))
  have hn : Complex.normSq (discShrink η w) = Complex.normSq (discShrink η w') := by rw [e]
  simp only [normSq_discShrink] at hn
  have hww : Complex.normSq w = Complex.normSq w' := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc,
      mul_right_inj' (by positivity), div_eq_div_iff (one_add_normSq_pos _).ne'
        (one_add_normSq_pos _).ne'] at hn
    linarith
  simp only [discShrink, hww] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h0 w').ne') e

lemma contDiff_axisShrink (η : ℝ) : ContDiff ℝ ∞ (axisShrink η) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : E => u i := fun i => contDiff_piLp_apply (p := 2)
  have hr : ContDiff ℝ ∞ fun u : E => η / √(1 + (u 1 * u 1 + u 2 * u 2)) :=
    contDiff_const.div ((contDiff_const.add (((h 1).mul (h 1)).add ((h 2).mul (h 2)))).sqrt
      fun u => (by nlinarith : (0 : ℝ) < _).ne') fun u => (sqrt_pos.2 (by nlinarith)).ne'
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact h 0
  · simpa [axisShrink, discShrink, Complex.normSq_mk] using hr.mul (h 1)
  · simpa [axisShrink, discShrink, Complex.normSq_mk] using hr.mul (h 2)

lemma fderiv_axisShrink_injective {η : ℝ} (hη : 0 < η) (u : E) :
    Function.Injective (fderiv ℝ (axisShrink η) u) := by
  let back : E → E := fun b =>
    !₂[b 0, b 1 / √(η ^ 2 - (b 1 * b 1 + b 2 * b 2)), b 2 / √(η ^ 2 - (b 1 * b 1 + b 2 * b 2))]
  have hlt : ∀ x : E, 0 < η ^ 2 - (axisShrink η x 1 * axisShrink η x 1 +
      axisShrink η x 2 * axisShrink η x 2) := fun x => by
    have := pow_lt_pow_left₀ (norm_discShrink_lt hη ⟨x 1, x 2⟩) (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [axisShrink] using this
  have hb : DifferentiableAt ℝ back (axisShrink η u) := by
    have h : ∀ i : Fin 3, DifferentiableAt ℝ (fun b : E => b i) (axisShrink η u) :=
      fun i => (contDiff_piLp_apply (p := 2) (n := 1)).differentiable one_ne_zero _
    have hs : DifferentiableAt ℝ (fun b : E => √(η ^ 2 - (b 1 * b 1 + b 2 * b 2)))
        (axisShrink η u) :=
      ((((h 1).mul (h 1)).add ((h 2).mul (h 2))).const_sub (η ^ 2)).sqrt (hlt u).ne'
    refine differentiableAt_euclidean.2 fun j => ?_
    fin_cases j
    · exact h 0
    · exact (h 1).fun_mul (hs.fun_inv (sqrt_pos.2 (hlt u)).ne')
    · exact (h 2).fun_mul (hs.fun_inv (sqrt_pos.2 (hlt u)).ne')
  have hid : back ∘ axisShrink η = id := funext fun x => by
    have hx : (0 : ℝ) < 1 + Complex.normSq ⟨x 1, x 2⟩ := one_add_normSq_pos _
    have e : √(η ^ 2 - (axisShrink η x 1 * axisShrink η x 1 + axisShrink η x 2 * axisShrink η x 2))
        = η / √(1 + Complex.normSq ⟨x 1, x 2⟩) := by
      rw [← sqrt_sq (by positivity : (0 : ℝ) ≤ η / √(1 + Complex.normSq ⟨x 1, x 2⟩))]
      congr 1
      rw [show axisShrink η x 1 * axisShrink η x 1 + axisShrink η x 2 * axisShrink η x 2 =
        Complex.normSq (discShrink η ⟨x 1, x 2⟩) by simp [axisShrink, Complex.normSq_apply],
        normSq_discShrink, div_pow, sq_sqrt hx.le]
      field_simp
      ring
    ext j
    fin_cases j
    · rfl
    all_goals
      simp only [Function.comp_apply, back, id, PiLp.toLp_apply]
      rw [e]
      simp only [axisShrink, discShrink, PiLp.toLp_apply, Matrix.cons_val,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact mul_div_cancel_left₀ _ (by positivity)
  intro a b e
  have h := fderiv_comp u hb ((contDiff_axisShrink η).differentiable (by simp) u)
  rw [hid, fderiv_id] at h
  exact (congrArg (fun T => T a) h).trans ((congrArg _ e).trans (congrArg (fun T => T b) h).symm)

lemma hasFDerivAt_axisShrink_zero (η : ℝ) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (axisShrink η) L 0 ∧ L.det = η ^ 2 := by
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0, η * u 1, η * u 2]
      map_add' := fun u v => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun c u => by ext j; fin_cases j <;> simp [mul_left_comm] }
  refine ⟨L, ?_, ?_⟩
  · let p : Fin 3 → E →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
    have hp : ∀ i, HasFDerivAt (fun v : E => v i) (p i) 0 := fun i => (p i).hasFDerivAt
    have hR : HasFDerivAt (fun v : E => 1 + (v 1 * v 1 + v 2 * v 2)) (0 : E →L[ℝ] ℝ) 0 := by
      refine ((((hp 1).mul (hp 1)).add ((hp 2).mul (hp 2))).const_add 1).congr_fderiv ?_
      ext v
      simp
    have hd : HasFDerivAt (fun v : E => η * (√(1 + (v 1 * v 1 + v 2 * v 2)))⁻¹)
        (0 : E →L[ℝ] ℝ) 0 := by
      refine (((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : E)
        (hR.sqrt (by simp))).const_mul η).congr_fderiv ?_
      ext v
      simp
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i <;>
      simp only [axisShrink, discShrink, Complex.normSq_mk, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, div_eq_mul_inv]
    · exact (hp 0).congr_fderiv (by ext v; simp [p, L])
    · exact (hd.mul (hp 1)).congr_fderiv (by ext v; simp [p, L])
    · exact (hd.mul (hp 2)).congr_fderiv (by ext v; simp [p, L])
  · rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L, sq]

namespace Knot

/-- The weight of the standard coordinates: `1` where `cos (2π t) ≥ -1/4` and `0` where
`cos (2π t) ≤ -1/2`. -/
def capWeight (t : ℝ) : ℝ := smoothTransition ((cos (2 * π * t) + 1 / 2) * 4)

/-- The framed coordinates of a point of the standard tube about the round circle. -/
def standardCoordinate (b : ℂ) : ℂ :=
  ⟨b.re / (√(1 + Complex.normSq b) - b.im),
    ((√(1 + Complex.normSq b) - b.im)⁻¹ - 1) / (2 * π)⟩

lemma im_lt_sqrt (b : ℂ) : 0 < √(1 + Complex.normSq b) - b.im := by
  have : b.im ^ 2 < 1 + Complex.normSq b := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg b.re]
  linarith [lt_sqrt_of_sq_lt this]

lemma contDiff_standardCoordinate : ContDiff ℝ ∞ standardCoordinate := by
  have hn : ContDiff ℝ ∞ fun b : ℂ => √(1 + Complex.normSq b) := by
    refine (contDiff_const.add ?_).sqrt fun b => (one_add_normSq_pos b).ne'
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff) :
        ContDiff ℝ ∞ fun b : ℂ => b.re * b.re + b.im * b.im)
  have hd : ContDiff ℝ ∞ fun b : ℂ => (√(1 + Complex.normSq b) - b.im)⁻¹ :=
    (hn.sub Complex.imCLM.contDiff).inv fun b => (im_lt_sqrt b).ne'
  have : ContDiff ℝ ∞ fun b : ℂ => ((b.re * (√(1 + Complex.normSq b) - b.im)⁻¹ : ℝ) : ℂ) +
      ((((√(1 + Complex.normSq b) - b.im)⁻¹ - 1) / (2 * π) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.mul hd)).add
      ((Complex.ofRealCLM.contDiff.comp ((hd.sub contDiff_const).div_const _)).mul contDiff_const)
  convert this using 1
  funext b
  rw [← Complex.re_add_im (standardCoordinate b)]
  simp only [standardCoordinate, div_eq_mul_inv]

/-- The linear part of `standardCoordinate` at the origin. -/
def standardLinear : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + Complex.imCLM.smulRight ((1 / (2 * π) : ℝ) * Complex.I)

lemma hasFDerivAt_standardCoordinate : HasFDerivAt standardCoordinate standardLinear 0 := by
  have hn : HasFDerivAt (fun b : ℂ => √(1 + Complex.normSq b)) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun b : ℂ => 1 + (b.re * b.re + b.im * b.im)) (0 : ℂ →L[ℝ] ℝ) 0 := by
      refine (((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
        (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)).const_add 1).congr_fderiv ?_
      ext v
      simp
    simpa [Complex.normSq_apply] using (h1.sqrt (by simp))
  have hd : HasFDerivAt (fun b : ℂ => (√(1 + Complex.normSq b) - b.im)⁻¹) Complex.imCLM 0 := by
    refine ((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : ℂ)
      (hn.sub Complex.imCLM.hasFDerivAt)).congr_fderiv ?_
    ext v
    simp
  have hr : HasFDerivAt (fun b : ℂ => b.re * (√(1 + Complex.normSq b) - b.im)⁻¹)
      Complex.reCLM 0 := by
    refine (Complex.reCLM.hasFDerivAt.mul hd).congr_fderiv ?_
    ext v
    simp
  have h := ((Complex.ofRealCLM.hasFDerivAt).comp (0 : ℂ) hr).add
    (((Complex.ofRealCLM.hasFDerivAt).comp (0 : ℂ)
      ((hd.sub_const 1).mul_const (1 / (2 * π)))).mul_const Complex.I)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun b => ?_)
  · ext v; simp [standardLinear, mul_comm]; ring
  · rw [← Complex.re_add_im (standardCoordinate b)]
    simp only [standardCoordinate, div_eq_mul_inv, one_mul, Pi.add_apply, Function.comp_apply,
      Complex.ofRealCLM_apply]

/-- The frame coordinate over the parameter `t`: standard over the arc, linear away from it. -/
def capCoordinate (p : ℝ × ℂ) : ℂ :=
  standardLinear p.2 + (capWeight p.1 : ℂ) * (standardCoordinate p.2 - standardLinear p.2)

lemma contDiff_capWeight : ContDiff ℝ ∞ capWeight :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma contDiff_capCoordinate : ContDiff ℝ ∞ capCoordinate :=
  (standardLinear.contDiff.comp contDiff_snd).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_capWeight.comp contDiff_fst)).mul
      ((contDiff_standardCoordinate.comp contDiff_snd).sub
        (standardLinear.contDiff.comp contDiff_snd)))

/-- On a small disc the frame coordinate is injective and small, uniformly in `t`. -/
lemma exists_radius_capCoordinate {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ δ ≤ ε ∧
    ∀ t, ∀ b ∈ Metric.ball (0 : ℂ) δ, ‖capCoordinate (t, b)‖ < ε ∧
      Function.Injective (fderiv ℝ (fun b => capCoordinate (t, b)) b) ∧
      ∀ b' ∈ Metric.ball (0 : ℂ) δ, capCoordinate (t, b) = capCoordinate (t, b') → b = b' := by
  set R : ℂ → ℂ := fun b => standardCoordinate b - standardLinear b
  have hR : ContDiff ℝ ∞ R := contDiff_standardCoordinate.sub standardLinear.contDiff
  have hR0 : fderiv ℝ R 0 = 0 := by
    show fderiv ℝ (fun b => standardCoordinate b - standardLinear b) 0 = 0
    rw [(hasFDerivAt_standardCoordinate.fun_sub standardLinear.hasFDerivAt).fderiv, sub_self]
  have hπ := Real.pi_gt_three
  have hev : ∀ᶠ b in 𝓝 (0 : ℂ), ‖fderiv ℝ R b‖ < 1 / (8 * π) :=
    (hR.continuous_fderiv (by simp)).norm.continuousAt.eventually_lt_const
      (by simp only; rw [hR0, norm_zero]; positivity)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hev
  have hlow : ∀ x : ℂ, ‖x‖ ≤ 2 * π * ‖standardLinear x‖ := fun x => by
    rw [← abs_of_nonneg (norm_nonneg x), ← abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 2 * π * ‖standardLinear x‖), ← sq_le_sq, mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp [standardLinear, Complex.normSq_apply]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x.re) (show (0 : ℝ) ≤ 4 * π ^ 2 - 1 by nlinarith)]
  have hup : ∀ x : ℂ, ‖standardLinear x‖ ≤ ‖x‖ := fun x => by
    rw [← abs_of_nonneg (norm_nonneg x), ← abs_of_nonneg (norm_nonneg (standardLinear x)),
      ← sq_le_sq, Complex.sq_norm, Complex.sq_norm]
    simp [standardLinear, Complex.normSq_apply]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg x.im) (show (0 : ℝ) ≤ 4 * π ^ 2 - 1 by nlinarith)]
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (by linarith), (min_le_right _ _).trans (by linarith),
    fun t b hb => ?_⟩
  have hbd : ∀ x ∈ Metric.ball (0 : ℂ) (min δ₁ (ε / 2)), ‖fderiv ℝ R x‖ ≤ 1 / (8 * π) := fun x hx =>
    (hb₁ (lt_of_lt_of_le hx (min_le_left _ _))).le
  have hlip : ∀ x ∈ Metric.ball (0 : ℂ) (min δ₁ (ε / 2)), ∀ y ∈ Metric.ball (0 : ℂ) (min δ₁ (ε / 2)),
      ‖R x - R y‖ ≤ 1 / (8 * π) * ‖x - y‖ := fun x hx y hy =>
    (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hR.differentiable (by simp) z) hbd hy hx
  obtain ⟨hw0, hw1⟩ : 0 ≤ capWeight t ∧ capWeight t ≤ 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hval : ∀ x, capCoordinate (t, x) = standardLinear x + capWeight t • R x := fun x => by
    simp [capCoordinate, R]
  refine ⟨?_, ?_, fun b' hb' e => ?_⟩
  · have h := hlip b hb 0 (Metric.mem_ball_self (lt_min hδ₁ (by linarith)))
    rw [show R 0 = 0 by simp [R, standardCoordinate, Complex.ext_iff], sub_zero, sub_zero] at h
    have hb2 : ‖b‖ < ε / 2 := lt_of_lt_of_le (mem_ball_zero_iff.1 hb) (min_le_right _ _)
    have h8 : 1 / (8 * π) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    rw [hval]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hw0]
    nlinarith [hup b, norm_nonneg b, norm_nonneg (R b)]
  · have hd : HasFDerivAt (fun b => capCoordinate (t, b))
        (standardLinear + capWeight t • fderiv ℝ R b) b := by
      rw [show (fun b => capCoordinate (t, b)) = fun b => standardLinear b + capWeight t • R b from
        funext hval]
      exact standardLinear.hasFDerivAt.add
        ((hR.differentiable (by simp) b).hasFDerivAt.const_smul (capWeight t))
    rw [hd.fderiv, injective_iff_map_eq_zero]
    intro x hx
    have h1 : ‖standardLinear x‖ ≤ 1 / (8 * π) * ‖x‖ := by
      rw [show standardLinear x = -(capWeight t • fderiv ℝ R b x) from
        eq_neg_of_add_eq_zero_left hx, norm_neg, norm_smul, Real.norm_of_nonneg hw0]
      calc capWeight t * ‖fderiv ℝ R b x‖ ≤ 1 * (1 / (8 * π) * ‖x‖) :=
            mul_le_mul hw1 (((fderiv ℝ R b).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hbd b hb) (norm_nonneg _))) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 := (hlow x).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [← mul_assoc, show 2 * π * (1 / (8 * π)) = 1 / 4 by field_simp; norm_num] at h2
    exact norm_eq_zero.1 (by linarith [norm_nonneg x])
  · rw [hval, hval, ← sub_eq_zero] at e
    have h1 : ‖standardLinear (b - b')‖ ≤ 1 / (8 * π) * ‖b - b'‖ := by
      rw [map_sub, show standardLinear b - standardLinear b' = -(capWeight t • (R b - R b')) by
        rw [smul_sub, eq_neg_iff_add_eq_zero, ← e]; abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hw0]
      calc capWeight t * ‖R b - R b'‖ ≤ 1 * (1 / (8 * π) * ‖b - b'‖) :=
            mul_le_mul hw1 (hlip b hb b' hb') (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 := (hlow _).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [← mul_assoc, show 2 * π * (1 / (8 * π)) = 1 / 4 by field_simp; norm_num] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (b - b')]))

lemma circle_cos_le_of_one_third_le {t : ℝ} (h : 1 / 3 ≤ ‖(t : UnitAddCircle)‖) :
    cos (2 * π * t) ≤ -(1 / 2) := by
  have h1 : ‖(t : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (t : UnitAddCircle))
  have h2 := cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ 2 * π / 3)
    (by nlinarith [pi_pos] : 2 * π * ‖(t : UnitAddCircle)‖ ≤ π) (by nlinarith [pi_pos])
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three, ← circle_curve_zero,
    unknot_curve] at h2
  simpa using h2

lemma capWeight_eq_one {t : ℝ} (h : -(1 / 4) ≤ cos (2 * π * t)) : capWeight t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

lemma capWeight_eq_zero {t : ℝ} (h : cos (2 * π * t) ≤ -(1 / 2)) : capWeight t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma capWeight_periodic : Function.Periodic capWeight 1 := fun t => by
  simp [capWeight, mul_add, cos_add_two_pi]

lemma capCoordinate_zero (t : ℝ) : capCoordinate (t, 0) = 0 := by
  simp [capCoordinate, standardCoordinate, Complex.ext_iff]

variable {A : Knot}
  (hA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 3 → A.curve t = unknot.curve t)
include hA

/-- Over the arc the knot is the circle. -/
lemma eventuallyEq_unknot {t : ℝ} (ht : -(1 / 2) < cos (2 * π * t)) :
    A.curve =ᶠ[𝓝 t] unknot.curve := by
  filter_upwards [(show Continuous fun s : ℝ => cos (2 * π * s) by fun_prop).continuousAt
    |>.eventually_const_lt ht] with s hs
  exact hA s (le_of_lt (lt_of_not_ge fun h => hs.not_ge (circle_cos_le_of_one_third_le h)))

/-- Over the arc the velocity is that of the circle. -/
lemma deriv_curve_arc {t : ℝ} (ht : -(1 / 2) < cos (2 * π * t)) :
    deriv A.curve t = !₂[-(2 * π * sin (2 * π * t)), 2 * π * cos (2 * π * t), 0] := by
  rw [(eventuallyEq_unknot hA ht).deriv_eq]
  have hp : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  ext j
  rw [← (unknot.hasDerivAt_curve_apply t j).deriv]
  simp only [unknot_curve]
  fin_cases j <;> simp [(hp.cos).deriv, (hp.sin).deriv] <;> ring

/-- There is a periodic frame field that is vertical where the weight is `1`. -/
lemma exists_capField : ∃ v : ℝ → E, ContDiff ℝ ∞ v ∧ Function.Periodic v 1 ∧
    (∀ t c : ℝ, v t ≠ c • deriv A.curve t) ∧ ∀ t, capWeight t = 1 → v t = !₂[0, 0, 1] := by
  obtain ⟨v₀, hv₀⟩ := exists_forall_ne_smul_deriv A.contDiff_curve
  obtain ⟨u₀, hu₀, hu2⟩ : ∃ u : E, (∀ t c : ℝ, u ≠ c • deriv A.curve t) ∧ 0 ≤ u 2 := by
    rcases le_total 0 (v₀ 2) with h | h
    · exact ⟨v₀, hv₀, h⟩
    · refine ⟨-v₀, fun t c e => hv₀ t (-c) ?_, by simpa using h⟩
      rw [neg_smul, ← e, neg_neg]
  let v : ℝ → E := fun t => capWeight t • !₂[0, 0, 1] + (1 - capWeight t) • u₀
  have hvs : ContDiff ℝ ∞ v := (contDiff_capWeight.smul contDiff_const).add
    ((contDiff_const.sub contDiff_capWeight).smul contDiff_const)
  have hvp : Function.Periodic v 1 := fun t => by simp only [v, capWeight_periodic t]
  have hvn : ∀ t c : ℝ, v t ≠ c • deriv A.curve t := fun t c e => by
    rcases le_or_gt (cos (2 * π * t)) (-(1 / 2)) with h | h
    · simp only [v, capWeight_eq_zero h, zero_smul, sub_zero, one_smul, zero_add] at e
      exact hu₀ t c e
    · have h2 := congrArg (· 2) e
      simp [v, deriv_curve_arc hA h] at h2
      have hpos : 0 < capWeight t := smoothTransition.pos_of_pos (by linarith)
      have hle : capWeight t ≤ 1 := smoothTransition.le_one _
      nlinarith [mul_nonneg (sub_nonneg.2 hle) hu2]
  exact ⟨v, hvs, hvp, hvn, fun t ht => by simp [v, ht]⟩

omit hA in
/-- Small framed coordinates are injective up to the period and have injective differential. -/
lemma exists_radius_tubeCoordinates {v : ℝ → E} (hvs : ContDiff ℝ ∞ v)
    (hvp : Function.Periodic v 1) (hvn : ∀ t c : ℝ, v t ≠ c • deriv A.curve t) :
    ∃ δ > 0, (∀ t t' x x', ‖x‖ < δ → ‖x'‖ < δ →
      tubeCoordinates A.curve v (t, x) = tubeCoordinates A.curve v (t', x') →
      Circle.exp (2 * π * t) = Circle.exp (2 * π * t') ∧ x = x') ∧
      ∀ t x, ‖x‖ < δ → Function.Injective (fderiv ℝ (tubeCoordinates A.curve v) (t, x)) := by
  classical
  have : Subsingleton (Fin A.1.numComponents) := Fin.subsingleton_iff_le_one.2 A.2.le
  let i : Fin A.1.numComponents := ⟨0, Nat.one_pos.trans_eq A.2.symm⟩
  obtain ⟨δ₁, f, hδ₁, -, hf, hfq, -, hg⟩ := A.1.exists_tubeMaps_along (v := fun _ => v)
    (fun _ => hvs) (fun _ => hvp) (fun j t c => by rw [A.curve_apply j]; exact hvn t c) one_pos
  simp only [A.curve_apply] at hfq
  set T := tubeCoordinates A.curve v
  have hTs : ContDiff ℝ ∞ T := contDiff_tubeCoordinates A.contDiff_curve hvs
  set B := OpenPartialHomeomorph.univBall (0 : ℂ) δ₁
  have hB : ∀ x, ‖x‖ < δ₁ → ∃ w, B w = x := fun x hx => ⟨B.symm x, B.right_inv (by
    rw [OpenPartialHomeomorph.univBall_target _ hδ₁]; exact mem_ball_zero_iff.2 hx)⟩
  -- small framed coordinates are injective and immersed
  have hTinj : ∀ t t' x x', ‖x‖ < δ₁ → ‖x'‖ < δ₁ → T (t, x) = T (t', x') →
      Circle.exp (2 * π * t) = Circle.exp (2 * π * t') ∧ x = x' := by
    intro t t' x x' hx hx' e
    obtain ⟨w, rfl⟩ := hB x hx
    obtain ⟨w', rfl⟩ := hB x' hx'
    have h := hf.injective (a₁ := (i, Circle.exp (2 * π * t), w))
      (a₂ := (i, Circle.exp (2 * π * t'), w'))
      (((hfq i (t, w)).trans e).trans (hfq i (t', w')).symm)
    simp only [Prod.mk.injEq] at h
    exact ⟨h.2.1, by rw [h.2.2]⟩
  have hTd : ∀ t x, ‖x‖ < δ₁ → Function.Injective (fderiv ℝ T (t, x)) := by
    intro t x hx
    obtain ⟨w, rfl⟩ := hB x hx
    obtain ⟨g, -, hgq, hgd⟩ := hg i
    have hge : g = T ∘ fun a : ℝ × ℂ => (a.1, B a.2) :=
      funext fun a => (hgq a).symm.trans (hfq i a)
    have hBd : DifferentiableAt ℝ (fun a : ℝ × ℂ => (a.1, B a.2)) (t, w) :=
      differentiableAt_fst.prodMk
        ((((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero) w).comp
          (t, w) differentiableAt_snd)
    have hs := (hgd (t, w)).2
    rw [hge, fderiv_comp (t, w) (hTs.differentiable (by simp) _) hBd] at hs
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ T (t, B w) : ℝ × ℂ →ₗ[ℝ] E)) (by simp [Complex.finrank_real_complex])).2
      (Function.Surjective.of_comp hs)
  exact ⟨δ₁, hδ₁, hTinj, hTd⟩

omit hA in
/-- The lift of the tube of radius `η` with the frame field `v`. -/
def capLift (A : Knot) (v : ℝ → E) (η : ℝ) (u : E) : E :=
  tubeCoordinates A.curve v
    (u 0 / (2 * π), capCoordinate (u 0 / (2 * π), discShrink η ⟨u 1, u 2⟩))

omit hA in
lemma contDiff_capLift {v : ℝ → E} (hv : ContDiff ℝ ∞ v) (η : ℝ) :
    ContDiff ℝ ∞ (capLift A v η) := by
  let P : E →L[ℝ] ℝ := (1 / (2 * π)) • EuclideanSpace.proj (0 : Fin 3)
  let Z : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3)) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3))
  have h := ((contDiff_tubeCoordinates A.contDiff_curve hv).comp
    (P.contDiff.prodMk (contDiff_capCoordinate.comp (P.contDiff.prodMk Z.contDiff)))).comp
      (contDiff_axisShrink η)
  convert h using 1
  funext u
  have h0 : P (axisShrink η u) = u 0 / (2 * π) := by simp [P, axisShrink, div_eq_inv_mul]
  have hZ : Z (axisShrink η u) = discShrink η ⟨u 1, u 2⟩ := by
    simp [Z, axisShrink, Complex.ext_iff]
  simp [capLift, h0, hZ]

omit hA in
lemma fderiv_capLift_injective {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {η δ₁ : ℝ} (hη : 0 < η)
    (hTd : ∀ t x, ‖x‖ < δ₁ → Function.Injective (fderiv ℝ (tubeCoordinates A.curve v) (t, x)))
    {δ : ℝ} (hlt : η ≤ δ) (hδc : ∀ t, ∀ b ∈ Metric.ball (0 : ℂ) δ, ‖capCoordinate (t, b)‖ < δ₁ ∧
      Function.Injective (fderiv ℝ (fun b => capCoordinate (t, b)) b)) (u : E) :
    Function.Injective (fderiv ℝ (capLift A v η) u) := by
  let P : E →L[ℝ] ℝ := (1 / (2 * π)) • EuclideanSpace.proj (0 : Fin 3)
  let Z : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3)) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3))
  let Θ : E → ℝ × ℂ := fun u => (P u, capCoordinate (P u, Z u))
  have he : capLift A v η = tubeCoordinates A.curve v ∘ Θ ∘ axisShrink η := funext fun u => by
    have h0 : P (axisShrink η u) = u 0 / (2 * π) := by simp [P, axisShrink, div_eq_inv_mul]
    have hZ : Z (axisShrink η u) = discShrink η ⟨u 1, u 2⟩ := by
      simp [Z, axisShrink, Complex.ext_iff]
    simp [capLift, Θ, h0, hZ]
  have hΘ : ContDiff ℝ ∞ Θ :=
    P.contDiff.prodMk (contDiff_capCoordinate.comp (P.contDiff.prodMk Z.contDiff))
  have hT := contDiff_tubeCoordinates A.contDiff_curve hv
  rw [he, ← Function.comp_assoc, fderiv_comp u ((hT.comp hΘ).differentiable (by simp) _)
    ((contDiff_axisShrink η).differentiable (by simp) u), ContinuousLinearMap.coe_comp]
  refine Function.Injective.comp ?_ (fderiv_axisShrink_injective hη u)
  set x := axisShrink η u
  set t := P x
  set b := Z x
  have hb : ‖b‖ < δ := by
    have : b = discShrink η ⟨u 1, u 2⟩ := by simp [b, x, Z, axisShrink, Complex.ext_iff]
    rw [this]
    exact (norm_discShrink_lt hη _).trans_le hlt
  obtain ⟨hsmall, hbinj⟩ := hδc t b (mem_ball_zero_iff.2 hb)
  rw [fderiv_comp x (hT.differentiable (by simp) _) (hΘ.differentiable (by simp) x),
    ContinuousLinearMap.coe_comp]
  refine Function.Injective.comp (hTd t _ hsmall) ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  have hC := ((contDiff_capCoordinate.differentiable (by simp)) (t, b)).hasFDerivAt
  have hΘd : HasFDerivAt Θ (P.prod ((fderiv ℝ capCoordinate (t, b)).comp (P.prod Z))) x :=
    P.hasFDerivAt.prodMk (HasFDerivAt.comp x (f := fun u : E => (P u, Z u)) hC
      (P.hasFDerivAt.prodMk Z.hasFDerivAt))
  rw [hΘd.fderiv] at ha
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero,
    ContinuousLinearMap.comp_apply] at ha
  obtain ⟨ha0, ha1⟩ := ha
  have ha0' : a 0 = 0 := by simpa [P] using ha0
  have hfib : fderiv ℝ (fun b => capCoordinate (t, b)) b (Z a) = 0 := by
    rw [show (fun b => capCoordinate (t, b)) = capCoordinate ∘ fun b => (t, b) from rfl,
      (hC.comp b (hasFDerivAt_prodMk_right t b)).fderiv]
    rw [ha0] at ha1
    simpa using ha1
  have hZ : Z a = 0 := hbinj (hfib.trans (map_zero _).symm)
  simp [Z, Complex.ext_iff] at hZ
  ext j
  fin_cases j
  exacts [ha0', hZ.1, hZ.2]

/-- Over the arc the lift is the standard tube in its coordinates. -/
lemma capLift_eq_standard {v : ℝ → E} (hv : ∀ t, capWeight t = 1 → v t = !₂[0, 0, 1]) (η : ℝ)
    {u : E} (hu : -(1 / 4) ≤ cos (u 0)) :
    capLift A v η u = standardTubeChart (axisShrink η u) := by
  set t := u 0 / (2 * π) with htdef
  have hcos : cos (2 * π * t) = cos (u 0) := by rw [htdef, mul_div_cancel₀ _ two_pi_pos.ne']
  have hsin : sin (2 * π * t) = sin (u 0) := by rw [htdef, mul_div_cancel₀ _ two_pi_pos.ne']
  have hw : capWeight t = 1 := capWeight_eq_one (hcos ▸ hu)
  have hγt : A.curve t = !₂[cos (u 0), sin (u 0), 0] := by
    rw [(eventuallyEq_unknot hA (t := t) (by linarith [hcos])).eq_of_nhds, unknot_curve, hcos, hsin]
  have hdt := deriv_curve_arc hA (t := t) (by linarith [hcos])
  rw [hcos, hsin] at hdt
  rw [capLift, standardTubeChart_eq, ← htdef]
  have hvt := hv t hw
  set b := discShrink η ⟨u 1, u 2⟩ with hbdef
  have hb1 : axisShrink η u 1 = b.re := by simp [axisShrink, b]
  have hb2 : axisShrink η u 2 = b.im := by simp [axisShrink, b]
  have hd := (im_lt_sqrt b).ne'
  have hn : √(1 + axisShrink η u 1 ^ 2 + axisShrink η u 2 ^ 2) = √(1 + Complex.normSq b) := by
    rw [hb1, hb2, Complex.normSq_apply]; ring_nf
  rw [hn, hb1, hb2, show axisShrink η u 0 = u 0 by simp [axisShrink]]
  have hpi := pi_ne_zero
  ext j
  fin_cases j <;>
    simp [tubeCoordinates, capCoordinate, hw, standardCoordinate, standardLinear, hγt, hdt, hvt,
      normalVector, cross_apply] <;> field_simp <;> ring

/-- Off the arc the framed coordinates of small radius are uniformly in `x < 0`. -/
lemma exists_side (hA' : ∀ t : ℝ, 1 / 3 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0) {v : ℝ → E}
    (hv : ContDiff ℝ ∞ v) :
    ∃ δ > 0, ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, cos (2 * π * t) ≤ -(1 / 4) → ∀ b : ℂ, ‖b‖ < δ →
      (toSphereThree (tubeCoordinates A.curve v (t, capCoordinate (t, b)))).1 0 ≤ -c := by
  set T := tubeCoordinates A.curve v with hTdef
  have hTs : ContDiff ℝ ∞ T := contDiff_tubeCoordinates A.contDiff_curve hv
  have hT0 : ∀ t, T (t, 0) = A.curve t := fun t => by simp [hTdef, tubeCoordinates]
  clear_value T
  let Φ : ℝ × ℂ → ℝ := fun p => (toSphereThree (T (p.1, capCoordinate p))).1 0
  have hS : Continuous fun q : SphereThree => q.1 0 := by fun_prop
  have hΦ : Continuous Φ := hS.comp (continuous_toSphereThree.comp (hTs.continuous.comp
    (continuous_fst.prodMk contDiff_capCoordinate.continuous)))
  let I : Set ℝ := Icc 0 1 ∩ {t | cos (2 * π * t) ≤ -(1 / 4)}
  have hI : IsCompact I := isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hIne : I.Nonempty := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
    show cos _ ≤ _
    rw [show 2 * π * (1 / 2) = π by ring, cos_pi]; norm_num⟩
  have hneg : ∀ t ∈ I, Φ (t, 0) < 0 := fun t ht => by
    have hx : A.curve t 0 < 0 := by
      rcases le_or_gt ‖(t : UnitAddCircle)‖ (1 / 3) with h | h
      · show A.curve t 0 < 0
        rw [hA t h, unknot_curve]
        simpa using lt_of_le_of_lt ht.2 (by norm_num)
      · exact hA' t h
    simp only [Φ, capCoordinate_zero, hT0, toSphereThree, SphereThree.mk', PiLp.toLp_apply,
      Matrix.cons_val_zero]
    exact div_neg_of_neg_of_pos (by linarith) (sqLength_add_one_pos _)
  obtain ⟨m, hm, hmax⟩ := hI.exists_isMaxOn hIne
    (hΦ.comp (continuous_id.prodMk continuous_const)).continuousOn
  set c := -Φ (m, 0) / 2 with hcdef
  have hc : 0 < c := by linarith [hneg m hm]
  obtain ⟨δ₂, hδ₂, hside⟩ := Metric.eventually_nhds_iff.1 <|
    hI.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ)) (P := fun b t => Φ (t, b) ≤ -c)
      fun t ht => ((((hΦ.comp continuous_swap).tendsto ((0 : ℂ), t)).eventually_lt_const
        (show Φ (t, 0) < -c by
          have h : Φ (t, 0) ≤ Φ (m, 0) := hmax ht
          linarith)).mono fun p hp => hp.le)
  exact ⟨δ₂, hδ₂, c, hc, fun t ht hcos b hb =>
    hside (by simpa [dist_zero_right] using hb) t ⟨ht, hcos⟩⟩

omit hA in
/-- The lift has positive Jacobian once it does at the origin and is everywhere an immersion. -/
lemma det_capLift_pos {v : ℝ → E} (hvs : ContDiff ℝ ∞ v) {η : ℝ} (hη : 0 < η)
    (hinj : ∀ u, Function.Injective (fderiv ℝ (capLift A v η) u))
    (hcap : ∀ u, -(1 / 4) ≤ cos (u 0) → capLift A v η u = standardTubeChart (axisShrink η u))
    (u : E) : 0 < (fderiv ℝ (capLift A v η) u).det := by
  set ψ₁ := capLift A v η
  have hψs : ContDiff ℝ ∞ ψ₁ := contDiff_capLift hvs η
  have hne : ∀ u, (fderiv ℝ ψ₁ u).det ≠ 0 := fun u e =>
    (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ ψ₁ u : E →ₗ[ℝ] E)) e).ne'
      (LinearMap.ker_eq_bot.2 (hinj u))
  have h0 : 0 < (fderiv ℝ ψ₁ 0).det := by
    have he : ψ₁ =ᶠ[𝓝 0] standardTubeChart ∘ axisShrink η := by
      have hc : Continuous fun u : E => cos (u 0) := by fun_prop
      have h14 : -(1 / 4 : ℝ) < cos ((0 : E) 0) := by simp; norm_num
      filter_upwards [(hc.tendsto (0 : E)).eventually_const_lt h14] with u hu
      exact hcap u hu.le
    obtain ⟨L, hL, hLd⟩ := hasFDerivAt_axisShrink_zero η
    have h00 : axisShrink η (0 : E) = 0 := by ext j; fin_cases j <;> simp [axisShrink, discShrink]
    rw [he.fderiv_eq, ((h00.symm ▸ hasFDerivAt_standardTubeChart :
      HasFDerivAt standardTubeChart _ (axisShrink η 0)).comp 0 hL).fderiv]
    show 0 < LinearMap.det ((axesCycle : E →L[ℝ] E).toLinearMap ∘ₗ L.toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (by rw [← ContinuousLinearMap.det, det_axesCycle]; exact one_pos)
      (by rw [← ContinuousLinearMap.det, hLd]; positivity)
  by_contra hu
  push Not at hu
  obtain ⟨x, hx⟩ := intermediate_value_univ u 0
    (ContinuousLinearMap.continuous_det.comp
      (hψs.continuous_fderiv (by simp))) ⟨hu, h0.le⟩
  exact hne x hx

omit hA in
/-- The lift is periodic, and injective up to the period when the small coordinates are. -/
lemma capLift_eq_iff {v : ℝ → E} (hvp : Function.Periodic v 1) {η δ δ₁ : ℝ} (hη : 0 < η)
    (hle : η ≤ δ)
    (hTinj : ∀ t t' x x', ‖x‖ < δ₁ → ‖x'‖ < δ₁ →
      tubeCoordinates A.curve v (t, x) = tubeCoordinates A.curve v (t', x') →
      Circle.exp (2 * π * t) = Circle.exp (2 * π * t') ∧ x = x')
    (hδc : ∀ t, ∀ b ∈ Metric.ball (0 : ℂ) δ, ‖capCoordinate (t, b)‖ < δ₁ ∧
      Function.Injective (fderiv ℝ (fun b => capCoordinate (t, b)) b) ∧
      ∀ b' ∈ Metric.ball (0 : ℂ) δ, capCoordinate (t, b) = capCoordinate (t, b') → b = b')
    (u u' : E) : capLift A v η u = capLift A v η u' ↔ circlePlane u = circlePlane u' := by
  have hlt : ∀ u : E, ‖discShrink η ⟨u 1, u 2⟩‖ < δ := fun u =>
    (norm_discShrink_lt hη _).trans_le hle
  have hdp : Function.Periodic (deriv A.curve) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext A.periodic_curve)
  have hshift : ∀ (t : ℝ) (n : ℤ) b,
      tubeCoordinates A.curve v (t + n, capCoordinate (t + n, b)) =
        tubeCoordinates A.curve v (t, capCoordinate (t, b)) := fun t n b => by
    have e1 : A.curve (t + n) = A.curve t := by simpa using A.periodic_curve.int_mul n t
    have e2 : deriv A.curve (t + n) = deriv A.curve t := by simpa using hdp.int_mul n t
    have e3 : v (t + n) = v t := by simpa using hvp.int_mul n t
    have e4 : capWeight (t + n) = capWeight t := by simpa using capWeight_periodic.int_mul n t
    simp [tubeCoordinates, capCoordinate, e1, e2, e3, e4]
  constructor <;> intro e
  · rw [capLift, capLift] at e
    obtain ⟨h1, -, h3⟩ := hδc (u 0 / (2 * π)) (discShrink η ⟨u 1, u 2⟩)
      (mem_ball_zero_iff.2 (hlt u))
    obtain ⟨ht, hx⟩ := hTinj _ _ _ _ h1 (hδc _ _
      (mem_ball_zero_iff.2 (hlt u'))).1 e
    rw [mul_div_cancel₀ _ two_pi_pos.ne', mul_div_cancel₀ _ two_pi_pos.ne'] at ht
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ht
    have hc' : u 0 / (2 * π) = u' 0 / (2 * π) + n := by rw [hn]; field_simp
    have hper : capWeight (u' 0 / (2 * π) + n) = capWeight (u' 0 / (2 * π)) := by
      simpa using capWeight_periodic.int_mul n (u' 0 / (2 * π))
    refine Prod.ext ht (discShrink_injective hη ?_)
    refine h3 _ (mem_ball_zero_iff.2 (hlt u')) ?_
    rw [hx, hc']
    simp [capCoordinate, hper, circlePlane_apply]
  · simp only [circlePlane_apply, Prod.ext_iff, Complex.mk.injEq] at e
    obtain ⟨e0, e1, e2⟩ := e
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e0
    rw [capLift, capLift, e1, e2, show u 0 / (2 * π) = u' 0 / (2 * π) + n by rw [hn]; field_simp, hshift]

/-- A knot that follows the circle for `‖t‖ ≤ 1/3` and is in `x < 0` beyond has, for every small
radius, a lifted tube that is standard where `cos ≥ -1/4` and uniformly in `x < 0` elsewhere. -/
theorem exists_capLift (hA' : ∀ t : ℝ, 1 / 3 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0) :
    ∃ η₀ > 0, ∃ c > 0, ∀ η, 0 < η → η ≤ η₀ → ∃ ψ₁ : E → E, IsTubeLift ψ₁ ∧
      (∀ t, ψ₁ !₂[t, 0, 0] = A.curve (t / (2 * π))) ∧
      (∀ u, -(1 / 4) ≤ cos (u 0) → ψ₁ u = standardTubeChart (axisShrink η u)) ∧
      ∀ u, cos (u 0) < -(1 / 4) → (toSphereThree (ψ₁ u)).1 0 ≤ -c := by
  obtain ⟨v, hvs, hvp, hvn, hv1⟩ := exists_capField hA
  obtain ⟨δ₁, hδ₁, hTinj, hTd⟩ := exists_radius_tubeCoordinates hvs hvp hvn
  obtain ⟨δ, hδ, -, hδc⟩ := exists_radius_capCoordinate hδ₁
  obtain ⟨δ₂, hδ₂, c, hc, hside⟩ := exists_side hA hA' hvs
  refine ⟨min δ δ₂, lt_min hδ hδ₂, c, hc, fun η hη hηle => ?_⟩
  have hle : η ≤ δ := hηle.trans (min_le_left _ _)
  have hψcap := fun u hu => capLift_eq_standard hA hv1 η (u := u) hu
  refine ⟨capLift A v η, ⟨contDiff_capLift hvs η, capLift_eq_iff hvp hη hle hTinj hδc,
    det_capLift_pos hvs hη (fderiv_capLift_injective hvs hη hTd hle
      fun t b hb => ⟨(hδc t b hb).1, (hδc t b hb).2.1⟩) hψcap⟩, fun t => ?_, hψcap, fun u hu => ?_⟩
  · simp [capLift, discShrink, tubeCoordinates, show (⟨0, 0⟩ : ℂ) = 0 from rfl, capCoordinate_zero]
  · have hΦ := hside (Int.fract (u 0 / (2 * π)))
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (by
        rw [Int.fract, mul_sub, mul_comm (2 * π) ((⌊u 0 / (2 * π)⌋ : ℤ) : ℝ),
          cos_periodic.sub_int_mul_eq, mul_div_cancel₀ _ two_pi_pos.ne']
        exact hu.le)
      (discShrink η ⟨u 1, u 2⟩)
      ((norm_discShrink_lt hη _).trans_le (hηle.trans (min_le_right _ _)))
    have h : capLift A v η u =
        capLift A v η !₂[2 * π * Int.fract (u 0 / (2 * π)), u 1, u 2] := by
      refine (capLift_eq_iff hvp hη hle hTinj hδc _ _).2 (Prod.ext ?_ (by simp [circlePlane_apply]))
      refine Circle.exp_eq_exp.2 ⟨⌊u 0 / (2 * π)⌋, ?_⟩
      simp only [Matrix.cons_val_zero]
      rw [← Int.self_sub_floor]
      field_simp
      ring
    rw [h]
    simpa [capLift] using hΦ

/-- A knot that follows the circle for `‖t‖ ≤ 1/3` and is in `x < 0` beyond has, for every small
radius, a Seifert-framed tube that is the standard one where `cos ≥ -1/4` and is in `x < 0`,
uniformly, elsewhere. -/
theorem exists_cappedTube (hA' : ∀ t : ℝ, 1 / 3 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0) :
    ∃ η₀ > 0, ∃ c > 0, ∀ η, 0 < η → η ≤ η₀ → ∃ ψ : E → E, IsTubeLift ψ ∧
      IsSeifertFramed (fun p : SolidTorus => tubeMap ψ (p.1, p.2)) ∧
      (tubeCore fun p : SolidTorus => tubeMap ψ (p.1, p.2)) = A.1.sphereImage ∧
      (∀ (z : Circle) w, -(1 / 4) ≤ (z : ℂ).re →
        tubeMap ψ (z, w) = standardTubeMap (z, discShrink η w)) ∧
      ∀ (z : Circle) w, (z : ℂ).re < -(1 / 4) → (tubeMap ψ (z, w)).1 0 ≤ -c := by
  obtain ⟨η₀, hη₀, c, hc, h⟩ := exists_capLift hA hA'
  refine ⟨η₀, hη₀, c, hc, fun η hη hηle => ?_⟩
  obtain ⟨ψ₁, hlift, haxis, hψcap, hside⟩ := h η hη hηle
  obtain ⟨k, hk, hS⟩ := hlift.exists_seifertTwist
  set φ : ℝ → ℝ := fun θ => k * (2 * π) * CapMoves.stair (θ / (2 * π))
  refine ⟨ψ₁ ∘ axisTurn φ, hk, hS, ?_, fun z w hz => ?_, fun z w hz => ?_⟩
  · rw [hk.tubeCore_eq, Link.sphereImage, A.image_eq_range]
    refine congrArg _ ?_
    have e : (fun t : ℝ => (ψ₁ ∘ axisTurn φ) !₂[t, 0, 0]) = A.curve ∘ fun t => t / (2 * π) :=
      funext fun t => by rw [Function.comp_apply, axisTurn_axis, haxis, Function.comp_apply]
    rw [e, Function.Surjective.range_comp fun y => ⟨y * (2 * π), by field_simp⟩]
  · set θ := Complex.arg (z : ℂ)
    have hθ : cos θ = (z : ℂ).re := by
      rw [Complex.cos_arg (Circle.coe_ne_zero z), Circle.norm_coe, div_one]
    have hturn : axisTurn φ !₂[θ, w.re, w.im] = !₂[θ, w.re, w.im] := by
      set t := θ / (2 * π) with htdef
      have hn : |t - round t| < 2 / 5 := by
        have : ‖(t : UnitAddCircle)‖ < 1 / 3 := lt_of_not_ge fun h => by
          have := circle_cos_le_of_one_third_le h
          rw [htdef, mul_div_cancel₀ _ two_pi_pos.ne'] at this
          linarith
        rw [UnitAddCircle.norm_eq] at this
        linarith
      obtain ⟨h1, h2⟩ := abs_lt.1 hn
      have hst : φ θ = ((k * round t : ℤ) : ℝ) * (2 * π) := by
        show (k : ℝ) * (2 * π) * CapMoves.stair (θ / (2 * π)) = _
        rw [← htdef, CapMoves.stair_eq (n := round t) ⟨by linarith, by linarith⟩,
          smoothTransition.zero_of_nonpos (by linarith)]
        push_cast; ring
      have hs : sin (φ θ) = 0 := by
        rw [hst, show ((k * round t : ℤ) : ℝ) * (2 * π) = ((2 * (k * round t) : ℤ) : ℝ) * π by
          push_cast; ring, sin_int_mul_pi]
      ext j
      fin_cases j <;> simp [axisTurn, hs] <;>
        (rw [hst, cos_int_mul_two_pi]; simp)
    show toSphereThree ((ψ₁ ∘ axisTurn φ) _) = _
    rw [Function.comp_apply, hturn, hψcap _ (by simpa [hθ] using hz), standardTubeChart,
      toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)]
    refine congrArg _ (Eq.trans (circlePlane_axisShrink η !₂[θ, w.re, w.im]) ?_)
    simp [circlePlane_apply, θ, Circle.exp_arg]
  · set θ := Complex.arg (z : ℂ)
    have hθ : cos θ = (z : ℂ).re := by
      rw [Complex.cos_arg (Circle.coe_ne_zero z), Circle.norm_coe, div_one]
    show (toSphereThree ((ψ₁ ∘ axisTurn φ) !₂[θ, w.re, w.im])).1 0 ≤ -c
    set u := axisTurn φ !₂[θ, w.re, w.im]
    have hu0 : u 0 = θ := by simp [u, axisTurn]
    exact hside u (by rw [hu0, hθ]; exact hz)

end Knot

end Canon
