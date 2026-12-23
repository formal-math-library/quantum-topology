/-
The piece of a disc with a tangency in its chart.
-/
import Canon.Lemmas.SkeinCount.DiscMaps
import Canon.Lemmas.SkeinCount.Tangency.Chart
import Canon.Lemmas.SkeinCount.Tangency.Transverse
import Canon.Lemmas.SkeinCount.Walls.BoundaryArc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The piece in the chart

The part of a disc in the region of the chart lies near the point `1`; the contraction of the upper
half-plane followed by the inverse of the second coordinate parametrises it, and in the chart it
is the versal tangency.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc EuclideanHalfSpace
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Tangency

/-- The first and third coordinates of the model at `z`. -/
def model (z : ℂ) : Fin 3 → ℂ :=
  ![z ^ 2, 0, z]

/-- The size of a point of the plane. -/
def weight (z : ℂ) : ℝ :=
  scaleN * ((z.re ^ 2 + z.im ^ 2) ^ 2 + z.im ^ 4)

theorem tube_model (z : ℂ) : tube (model z) = weight z := by
  simp [tube, model, weight, pow_two]
  left; ring

theorem weight_nonneg (z : ℂ) : 0 ≤ weight z :=
  tube_model z ▸ tube_nonneg _

/-- The contraction of the plane. -/
def squash (z : ℂ) : ℂ :=
  shrink (model z) • z

theorem weight_smul (c : ℝ) (z : ℂ) : weight (c • z) = c ^ 4 * weight z := by
  simp [weight]
  ring

theorem one_sub_weight_squash (z : ℂ) : 1 - weight (squash z) = shrink (model z) ^ 2 := by
  rw [squash, weight_smul, ← tube_model]
  exact (shrink_aux (model z)).2

theorem weight_squash_lt (z : ℂ) : weight (squash z) < 1 := by
  nlinarith [one_sub_weight_squash z, sq_pos_of_pos (shrink_aux (model z)).1]

theorem squash_im_nonneg {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (squash z).im := by
  simp only [squash, Complex.smul_im, smul_eq_mul]
  exact mul_nonneg (shrink_aux (model z)).1.le h

theorem contDiff_model : ContDiff ℝ ∞ model := by
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact contDiff_id.pow 2
  · exact contDiff_const
  · exact contDiff_id

theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h : 0 < 1 + 4 * tube (model z) := by linarith [tube_nonneg (model z)]
  have hr : ContDiffAt ℝ ∞ shrink (model z) :=
    (contDiffAt_const.div (contDiffAt_const.add
      (((contDiffAt_const.add (contDiffAt_const.mul contDiff_tube.contDiffAt)).sqrt h.ne')))
      (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne').sqrt
        (div_pos two_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))).ne'
  exact (hr.comp z contDiff_model.contDiffAt).smul contDiffAt_id

theorem det_comp (A B : ℂ →L[ℝ] ℂ) : LinearMap.det ((A.comp B : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) :=
  LinearMap.det_comp _ _

/-- The contraction has positive determinant. -/
theorem det_fderiv_squash_pos (z : ℂ) : 0 < (fderiv ℝ squash z).det := by
  have hcont : Continuous fun w => (fderiv ℝ squash w).det :=
    ContinuousLinearMap.continuous_det.comp (contDiff_squash.continuous_fderiv (by norm_num))
  have hne : ∀ w, (fderiv ℝ squash w).det ≠ 0 := fun w => by
    let back : ℂ → ℂ := fun v => (Real.sqrt (1 - weight v))⁻¹ • v
    have hb : ∀ y, back (squash y) = y := fun y => by
      have hp := (shrink_aux (model y)).1
      simp only [back]
      rw [one_sub_weight_squash, Real.sqrt_sq hp.le, squash, smul_smul,
        inv_mul_cancel₀ hp.ne', one_smul]
    have hw : 0 < 1 - weight (squash w) := sub_pos.2 (weight_squash_lt w)
    have hwt : ContDiff ℝ ∞ weight :=
      contDiff_const.mul
        ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).pow 2).add
          (Complex.imCLM.contDiff.pow 4))
    have hbd : ContDiffAt ℝ ∞ back (squash w) :=
      (((contDiffAt_const.sub hwt.contDiffAt).sqrt hw.ne').inv (Real.sqrt_pos.2 hw).ne').smul
        contDiffAt_id
    have h := (hbd.differentiableAt (by norm_num)).hasFDerivAt.comp w
      ((contDiff_squash.differentiable (by norm_num)) w).hasFDerivAt
    rw [show back ∘ squash = id from funext hb] at h
    have key := h.unique (hasFDerivAt_id w)
    intro h0
    have hd := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) key
    simp only [det_comp] at hd
    rw [show LinearMap.det (fderiv ℝ squash w : ℂ →ₗ[ℝ] ℂ) = 0 from h0, mul_zero] at hd
    simp at hd
  have h1 : (fderiv ℝ squash 0).det = 1 := by
    have h0 : model 0 = 0 := by
      funext k
      fin_cases k <;> simp [model]
    have hs : DifferentiableAt ℝ (fun w => shrink (model w)) 0 := by
      have h : 0 < 1 + 4 * tube (model 0) := by linarith [tube_nonneg (model (0 : ℂ))]
      have hr : ContDiffAt ℝ ∞ shrink (model 0) :=
        (contDiffAt_const.div (contDiffAt_const.add
          (((contDiffAt_const.add (contDiffAt_const.mul contDiff_tube.contDiffAt)).sqrt h.ne')))
          (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne').sqrt
            (div_pos two_pos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))).ne'
      exact (hr.comp (0 : ℂ) contDiff_model.contDiffAt).differentiableAt (by norm_num)
    have hd : HasFDerivAt squash (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hs.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv (by
        ext1 v
        simp [h0, shrink, tube_zero, one_add_one_eq_two])
    rw [hd.fderiv]
    exact LinearMap.det_id
  by_contra hz
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ 0)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hz, h1 ▸ zero_le_one⟩)
  exact hne w hw

/-! ### The part of a disc in the region -/

/-- A point of the disc in the region has first coordinate beyond `7/8`. -/
theorem lt_cosine_of_mem_region (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) (h : formula s w ∈ region) :
    7 / 8 < (cosine w).re := by
  have h' : tube (formula s w) < 1 := h
  set R := (formula s w 0).re with hR
  set y := height w * w.re with hy
  have hN : scaleN = 1048576 := rfl
  simp only [tube, hN] at h'
  have h4 : (formula s w 2).im = y := by simp [formula, hy]
  rw [h4] at h'
  have hR1 : R < 1 / 1024 := by nlinarith [sq_nonneg ((formula s w 0).im), pow_two_nonneg (y ^ 2)]
  have hy1 : y ^ 2 < 1 / 1024 := by nlinarith [sq_nonneg ((formula s w 0).im), sq_nonneg R]
  have hRe : R = ((1 + height w) * w.im) ^ 2 - y ^ 2 + cut (cosine w).re := by
    simp [hR, hy, formula, extend, pow_two]
  have hh := height_nonneg hw
  have hc0 := cut_nonneg (cosine w).re
  have hX : 1 / 2 < (cosine w).re := by
    by_contra hc
    have hle : cut (1 / 2) ≤ cut (cosine w).re :=
      strictAntiOn_cut.antitoneOn (show (cosine w).re ∈ Iic (7 / 8 : ℝ) by
        simp only [mem_Iic]; linarith [not_lt.1 hc])
        (show (1 / 2 : ℝ) ∈ Iic (7 / 8 : ℝ) by norm_num) (not_lt.1 hc)
    have hlow : 1 ≤ cut (1 / 2) := by
      have hexp : Real.exp (8 / 3) ≤ 27 := by
        refine (Real.exp_le_exp.2 (by norm_num : (8 : ℝ) / 3 ≤ 1 + 1 + 1)).trans ?_
        rw [Real.exp_add, Real.exp_add]
        have h3 := Real.exp_one_lt_three
        have hp := Real.exp_pos (1 : ℝ)
        nlinarith [mul_le_mul h3.le h3.le hp.le (by norm_num : (0 : ℝ) ≤ 3)]
      simp only [cut, expNegInvGlue]
      rw [if_neg (by norm_num), Real.exp_neg, show ((7 : ℝ) / 8 - 1 / 2)⁻¹ = 8 / 3 by norm_num,
        ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    nlinarith [sq_nonneg ((1 + height w) * w.im)]
  by_contra hc
  have hc' := not_lt.1 hc
  rw [cosine_re] at hX hc'
  have hh2 := height_le_half w
  have ha : 1 / 3 < w.re := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have ha8 : w.re ≤ 7 / 8 := by nlinarith [mul_nonneg hh (le_of_lt (lt_trans (by norm_num) ha))]
  have hb : w.im ^ 2 < 1 / 512 := by
    have : w.im ^ 2 ≤ ((1 + height w) * w.im) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
    linarith
  have hlow : 1 / 10 < height w := by
    simp only [height]
    nlinarith
  have : 1 / 30 < y := by
    rw [hy]
    nlinarith [mul_lt_mul'' hlow ha (by norm_num) (by norm_num)]
  nlinarith

/-- Near `1` the disc is the model, corrected by the factor. -/
theorem formula_of_large (s : ℝ) {w : ℂ} (h : 7 / 8 ≤ (cosine w).re) :
    formula s w = ![sine w ^ 2, sine w ^ 3 + (s : ℂ) * (sine w * factor (sine w)), sine w] := by
  have h1 : extend cut (cosine w) = 0 := by
    apply Complex.ext <;>
      simp only [extend, mk_re, mk_im, cut_eq_zero h, deriv_cut_eq_zero h, zero_mul,
        Complex.zero_re, Complex.zero_im]
  have h2 : extend farCut (cosine w) = 0 := by
    have h0 : 0 < (cosine w).re := by linarith
    have hd : deriv farCut (cosine w).re = 0 := by
      have he : farCut =ᶠ[𝓝 (cosine w).re] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h0] with x hx
        exact farCut_eq_zero (le_of_lt hx)
      rw [he.deriv_eq, deriv_const]
    apply Complex.ext <;>
      simp only [extend, mk_re, mk_im, farCut_eq_zero h0.le, hd, zero_mul, Complex.zero_re,
        Complex.zero_im]
  simp only [formula, h1, h2, cut_eq_zero h]
  simp

theorem tube_formula_of_large (s : ℝ) {w : ℂ} (h : 7 / 8 ≤ (cosine w).re) :
    tube (formula s w) = weight (sine w) := by
  rw [formula_of_large s h, ← tube_model]
  simp [tube, model]

/-- A small number of the half-plane is the second coordinate of a point near `1`. -/
theorem exists_sine_eq {v : ℂ} (hv : 0 ≤ v.im) (hlt : weight v < 1) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ 7 / 8 < (cosine w).re ∧ sine w = v := by
  have hN : scaleN = 1048576 := rfl
  simp only [weight, hN] at hlt
  have hxy : v.re ^ 2 + v.im ^ 2 < 1 / 1024 := by
    nlinarith [pow_two_nonneg (v.im ^ 2), sq_nonneg v.re, sq_nonneg v.im]
  have mkpoint : ∀ h a b : ℝ, 0 ≤ h → a ^ 2 + b ^ 2 = 1 - 2 * h → h * a = v.im →
      (1 + h) * b = v.re → 7 / 8 < a →
      ∃ w : ℂ, ‖w‖ ≤ 1 ∧ 7 / 8 < (cosine w).re ∧ sine w = v := by
    intro h a b hh he hy hx ha
    have hht : height (mk a b) = h := by
      simp [height]
      linarith
    refine ⟨mk a b, ?_, ?_, Complex.ext ?_ ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [mk_re, mk_im]
      nlinarith
    · simp only [cosine_re, hht, mk_re]
      nlinarith
    · simpa [hht] using hx
    · simpa [hht] using hy
  rcases hv.eq_or_lt with h0 | h0
  · refine mkpoint 0 (Real.sqrt (1 - v.re ^ 2)) v.re le_rfl ?_ (by rw [zero_mul, ← h0])
      (by ring) ?_
    · rw [Real.sq_sqrt (by nlinarith)]
      ring
    · rw [Real.lt_sqrt (by norm_num)]
      nlinarith
  · let φ : ℝ → ℝ := fun h => (v.im / h) ^ 2 + (v.re / (1 + h)) ^ 2 + 2 * h - 1
    have hle : v.im ≤ 11 / 10 * v.im := by linarith
    have hy1 : v.im < 1 / 30 := by nlinarith [sq_nonneg v.re]
    have hc : ContinuousOn φ (Icc v.im (11 / 10 * v.im)) := by
      refine (((ContinuousOn.div continuousOn_const continuousOn_id fun h hh => ?_).pow 2).add
        ((ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
          fun h hh => ?_).pow 2)).add (continuousOn_const.mul continuousOn_id) |>.sub
            continuousOn_const
      · exact (h0.trans_le hh.1).ne'
      · exact ne_of_gt (show 0 < 1 + id h by simp only [id]; linarith [hh.1])
    have hup : 0 ≤ φ v.im := by
      simp only [φ, div_self h0.ne']
      nlinarith [sq_nonneg (v.re / (1 + v.im))]
    have hdown : φ (11 / 10 * v.im) ≤ 0 := by
      have e : v.im / (11 / 10 * v.im) = 10 / 11 := by field_simp
      have e2 : (v.re / (1 + 11 / 10 * v.im)) ^ 2 ≤ v.re ^ 2 := by
        rw [div_pow]
        exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith))
      simp only [φ, e]
      nlinarith [sq_nonneg v.im]
    obtain ⟨h, hh, hφ⟩ := intermediate_value_Icc' hle hc ⟨hdown, hup⟩
    have hpos := h0.trans_le hh.1
    refine mkpoint h (v.im / h) (v.re / (1 + h)) hpos.le (by simp only [φ] at hφ; linarith)
      (mul_div_cancel₀ _ hpos.ne') (mul_div_cancel₀ _ (by linarith : (1 + h) ≠ 0)) ?_
    rw [lt_div_iff₀ hpos]
    linarith [hh.2]

open Classical in
/-- The parametrisation of the part of a disc in the region. -/
def param (z : ℂ) : Surface :=
  if h : 0 ≤ z.im then
    ⟨(exists_sine_eq (squash_im_nonneg h) (weight_squash_lt z)).choose,
      mem_closedBall_zero_iff.2
        (exists_sine_eq (squash_im_nonneg h) (weight_squash_lt z)).choose_spec.1⟩
  else point

theorem param_spec {z : ℂ} (h : 0 ≤ z.im) :
    7 / 8 < (cosine (val (param z))).re ∧ sine (val (param z)) = squash z := by
  have hs := (exists_sine_eq (squash_im_nonneg h) (weight_squash_lt z)).choose_spec.2
  have hp : val (param z) =
      (exists_sine_eq (squash_im_nonneg h) (weight_squash_lt z)).choose := by
    unfold param
    exact congrArg val (dif_pos h)
  rw [hp]
  exact hs

/-- In the chart the piece is the tangency. -/
theorem chart_formula_param (s : ℝ) {z : ℂ} (h : 0 ≤ z.im) :
    chart s (formula s (val (param z))) = tangencyCurve 1 s z := by
  obtain ⟨hX, hs⟩ := param_spec h
  obtain ⟨hr, haux⟩ := shrink_aux (model z)
  rw [chart, tube_formula_of_large s hX.le, hs, one_sub_weight_squash, Real.sqrt_sq hr.le,
    formula_of_large s hX.le, hs]
  set v := squash z with hv
  have hsh : shear s ![v ^ 2, v ^ 3 + (s : ℂ) * (v * factor v), v] =
      ![v ^ 2, v ^ 3 + ((s * (1 - weight v) : ℝ) : ℂ) * v, v] := by
    funext k
    fin_cases k <;> simp [shear, factor, mk, weight, pow_two, Complex.real_smul]
    ring
  rw [hsh, hv, one_sub_weight_squash, squash]
  set r := shrink (model z)
  have hC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  funext k
  fin_cases k <;> simp [stretchBy, tangencyCurve, Complex.real_smul] <;> field_simp

/-- The piece is the part of the disc in the region. -/
theorem image_param (s : ℝ) :
    param '' upperPlane = (fun p : Surface => formula s (val p)) ⁻¹' region := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hX, hs⟩ := param_spec (show 0 ≤ z.im from hz)
    show tube (formula s (val (param z))) < 1
    rw [tube_formula_of_large s hX.le, hs]
    exact weight_squash_lt z
  · intro hp
    have hp' : formula s (val p) ∈ region := hp
    have hX := lt_cosine_of_mem_region s (norm_val_le p) hp'
    have hlt : weight (sine (val p)) < 1 := tube_formula_of_large s hX.le ▸ hp'
    set v := sine (val p) with hv
    have hm : 0 < 1 - weight v := sub_pos.2 hlt
    set z := (Real.sqrt (1 - weight v))⁻¹ • v with hzdef
    have hz : 0 ≤ z.im := by
      have ha : 0 ≤ (val p).re := by linarith [(re_large (norm_val_le p) hX.le).1]
      simp only [hzdef, hv, Complex.smul_im, smul_eq_mul, sine_im]
      exact mul_nonneg (by positivity) (mul_nonneg (height_nonneg (norm_val_le p)) ha)
    have hreg : model v ∈ region := by
      show tube (model v) < 1
      rwa [tube_model]
    have hmodel : model z = chart 0 (model v) := by
      rw [chart, shear_zero, tube_model]
      funext k
      fin_cases k <;> simp [hzdef, model, stretchBy, Complex.real_smul, mul_pow]
    have hsq : squash z = v := by
      rw [squash, hmodel, shrink_chart 0 hreg, tube_model, hzdef, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hm).ne', one_smul]
    obtain ⟨hXz, hsz⟩ := param_spec hz
    exact ⟨z, hz, val_injective (eq_of_sine_of_large (norm_val_le _) (norm_val_le p) hXz.le hX.le
      (hsz.trans hsq))⟩

/-- Near a point of the half-plane the parametrisation is a local inverse of the second
coordinate after the contraction. -/
theorem exists_local_inverse {z : ℂ} (hz : 0 ≤ z.im) :
    ∃ G : ℂ → ℂ, ContDiffAt ℝ ∞ G (squash z) ∧ G (squash z) = val (param z) ∧
      0 < LinearMap.det ((fderiv ℝ G (squash z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∧
      ∀ᶠ y in 𝓝[upperPlane] z, val (param y) = G (squash y) := by
  obtain ⟨hX, hs⟩ := param_spec hz
  set w := val (param z) with hw
  obtain ⟨ha, hlt, hb⟩ := re_large (norm_val_le (param z)) hX.le
  have hdet := det_sine_pos hlt (by linarith [height_nonneg (norm_val_le (param z))])
  let L : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv
  have hd : HasFDerivAt sine (L : ℂ →L[ℝ] ℂ) w := by
    refine ((contDiff_sine.differentiable (by norm_num)) w).hasFDerivAt.congr_fderiv ?_
    ext1 δ
    rfl
  have hc : ContDiffAt ℝ ∞ sine w := contDiff_sine.contDiffAt
  set G := hc.localInverse hd (by norm_num) with hG
  have hGs : ContDiffAt ℝ ∞ G (sine w) := hc.to_localInverse hd (by norm_num)
  have hG0 : G (sine w) = w := hc.localInverse_apply_image hd (by norm_num)
  have hright : ∀ᶠ v in 𝓝 (sine w), sine (G v) = v :=
    (hc.hasStrictFDerivAt' hd (by norm_num)).eventually_right_inverse
  rw [← hs]
  refine ⟨G, hGs, hG0, ?_, ?_⟩
  · have he : (sine ∘ G) =ᶠ[𝓝 (sine w)] id := hright
    have hd' : HasFDerivAt sine (fderiv ℝ sine w) (G (sine w)) := by
      rw [hG0]
      exact ((contDiff_sine.differentiable (by norm_num)) w).hasFDerivAt
    have key := (he.hasFDerivAt_iff.1
      (hd'.comp (sine w) (hGs.differentiableAt (by norm_num)).hasFDerivAt)).unique
        (hasFDerivAt_id (sine w))
    have hk := congrArg (fun A : ℂ →L[ℝ] ℂ => LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) key
    simp only [det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at hk
    exact pos_of_mul_pos_right (hk ▸ one_pos) hdet.le
  · have hopen : IsOpen {u : ℂ | 7 / 8 < (cosine u).re ∧ 0 < u.re} :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp contDiff_cosine.continuous)).inter
        (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : ∀ᶠ v in 𝓝 (sine w), 7 / 8 < (cosine (G v)).re ∧ 0 < (G v).re :=
      hGs.continuousAt.preimage_mem_nhds (hopen.mem_nhds
        (hG0.symm ▸ ⟨hX, lt_of_lt_of_le (by norm_num) ha⟩))
    have hsq : Tendsto squash (𝓝[upperPlane] z) (𝓝 (sine w)) :=
      hs ▸ (contDiff_squash.continuous.tendsto z).mono_left nhdsWithin_le_nhds
    filter_upwards [hsq (hright.and hmem), self_mem_nhdsWithin] with y hy hyu
    obtain ⟨hGy, hXy, hre⟩ := hy
    have hnorm : ‖G (squash y)‖ ≤ 1 := by
      have hh : 0 ≤ height (G (squash y)) := by
        have him : 0 ≤ (sine (G (squash y))).im := by
          rw [hGy]
          exact squash_im_nonneg hyu
        rw [sine_im] at him
        exact nonneg_of_mul_nonneg_left him hre
      rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      have he := sq_add_sq_eq (G (squash y))
      nlinarith
    obtain ⟨hX1, hs1⟩ := param_spec (show 0 ≤ y.im from hyu)
    exact eq_of_sine_of_large (norm_val_le _) hnorm hX1.le hXy.le (hs1.trans hGy.symm)

/-- The parametrisation is smooth on the half-plane. -/
theorem contMDiffOn_param : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ param upperPlane := fun z hz => by
  obtain ⟨G, hG, hG0, -, hev⟩ := exists_local_inverse (show 0 ≤ z.im from hz)
  exact Disc.contMDiffWithinAt_of_val (hG.comp z contDiff_squash.contDiffAt) hev hG0.symm

/-- The parametrisation preserves orientation. -/
theorem det_param_pos {z : ℂ} (hz : 0 < z.im) :
    0 < LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (param z) ∘ param) z :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨G, hG, -, hdet, hev⟩ := exists_local_inverse hz.le
  have hu : upperPlane ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun y (hy : 0 < y.im) => le_of_lt hy
  rw [nhdsWithin_eq_nhds.2 hu] at hev
  refine Disc.det_chartAt_pos ((hG.differentiableAt (by simp)).hasFDerivAt.comp z
    ((contDiff_squash.differentiable (by simp)) z).hasFDerivAt) ?_ hev
  rw [det_comp]
  exact mul_pos hdet (det_fderiv_squash_pos z)

/-- The disc meets the region in the tangency. -/
theorem isModelPiece_disc (s : ℝ) :
    (disc s).IsModelPiece region (chart s) upperPlane (fun _ : Unit => tangencyCurve 1 s) := by
  refine ⟨fun _ => param, fun a ha b hb h => ?_, ?_, fun _ => ⟨contMDiffOn_param,
    fun z hz => chart_formula_param s hz, fun z hz => ?_⟩⟩
  · refine Prod.ext (Subsingleton.elim (α := Unit) _ _) ?_
    have h' := congrArg (fun p => chart s (formula s (val p))) h
    simp only [chart_formula_param s (show 0 ≤ a.2.im from ha),
      chart_formula_param s (show 0 ≤ b.2.im from hb)] at h'
    simpa [tangencyCurve] using congrFun h' 2
  · rw [iUnion_const]
    exact image_param s
  · refine det_param_pos ?_
    have hsub : interior upperPlane ⊆ {y : ℂ | 0 < y.im} := by
      rw [show upperPlane = {y : ℂ | 0 ≤ y.im} from rfl, Complex.interior_setOfPred_le_im]
    exact hsub hz

/-- In the region the boundary of the disc is the arc of the model. -/
theorem isModelPiece (s : ℝ) :
    ∃ δ : ℝ → (disc s).carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ ∧
      BijOn δ univ ((𝓡∂ 2).boundary (disc s).carrier ∩ (disc s).toFun ⁻¹' region) ∧
      ∀ x, 0 < BorderedRiemannSurface.boundarySpeed δ univ x ∧
        chart s ((disc s).toFun (δ x)) = tangencyCurve 1 s x :=
  (isModelPiece_disc s).exists_boundaryArc one_ne_zero isOpen_region (isAdaptedChart s 0).2.2.1

end SkeinsOnBranes.Tangency
