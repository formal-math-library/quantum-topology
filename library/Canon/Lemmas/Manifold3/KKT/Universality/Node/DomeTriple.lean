/-
The triple product of the three dome forms at a node.
-/
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Manifold3.KKT.Universality.Node.Dome
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The triple number of a node

The three dome forms of the slots of a node, with tops `4/5`, `13/20` and `1/2`, meet only above
one lens, where the first two depend on their radius and the height and the third on the height
alone.  The integral of their wedge product is therefore one, by the change of variables to the
two radii.

## Main results

* `Manifold3.KKT.Node.tripleDensity_eq_zero`: where the triple product is supported.
* `Manifold3.KKT.Node.integral_tripleDensity`: its integral is `1`.
-/

open Set Filter Topology Clasper MeasureTheory
open scoped ContDiff

noncomputable section

namespace Manifold3.KKT.Node

/-- The tops of the three domes of a node. -/
def top : Fin 3 → ℝ := ![4 / 5, 13 / 20, 1 / 2]

/-- The inverse rotation to a slot as a linear map. -/
def slotRotInvL (k : Fin 3) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((starRingEnd ℂ) (slotDir k) • ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The linear map is the inverse rotation. -/
theorem slotRotInvL_apply (k : Fin 3) (p : ℝ × ℂ) : slotRotInvL k p = slotRotInv k p := rfl

/-- The dome form of the slot `k` at a node. -/
def nodeForm (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ :=
  (domeForm (top k) (slotRotInv k p)).comp (slotRotInvL k)

/-- The value of the wedge product of the three dome forms on the standard basis. -/
def tripleDensity (p : ℝ × ℂ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 => nodeForm i p (Manifold3.realComplexBasis j))

/-- The distance to the centre of a slot is the radius in its coordinates. -/
theorem norm_slotRotInv_snd (k : Fin 3) (p : ℝ × ℂ) :
    ‖(slotRotInv k p).2 - 1‖ = ‖p.2 - slotDir k‖ := by
  have h1 : ‖slotDir k‖ = 1 := by
    unfold slotDir
    exact Complex.norm_exp_ofReal_mul_I _
  have h : (slotRotInv k p).2 - 1 = (starRingEnd ℂ) (slotDir k) * (p.2 - slotDir k) := by
    show (starRingEnd ℂ) (slotDir k) * p.2 - 1 = _
    rw [mul_sub, mul_comm _ (slotDir k), slotDir_mul_conj]
  rw [h, norm_mul, Complex.norm_conj, h1, one_mul]

/-- The squares of the three radii in Cartesian coordinates. -/
theorem sq_radii (z : ℂ) :
    ‖z - slotDir 0‖ ^ 2 = z.re ^ 2 + z.im ^ 2 - 2 * z.re + 1 ∧
      ‖z - slotDir 1‖ ^ 2 = z.re ^ 2 + z.im ^ 2 + z.re - Real.sqrt 3 * z.im + 1 ∧
      ‖z - slotDir 2‖ ^ 2 = z.re ^ 2 + z.im ^ 2 + z.re + Real.sqrt 3 * z.im + 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Complex.sq_norm, Complex.normSq_apply, slotDir_eq_cases] <;>
    simp <;> first | linear_combination (1 / 4 : ℝ) * hs | linear_combination (0 : ℝ) * hs

/-- The distance to the line through the first two centres, up to a factor. -/
def sideValue (z : ℂ) : ℝ := z.re + Real.sqrt 3 * z.im

/-- The radii and the side satisfy one quadratic equation. -/
theorem side_equation (z : ℂ) :
    (sideValue z - 1) ^ 2 = 2 * (‖z - slotDir 0‖ ^ 2 + ‖z - slotDir 1‖ ^ 2) - 3 -
      (‖z - slotDir 0‖ ^ 2 - ‖z - slotDir 1‖ ^ 2) ^ 2 / 3 := by
  obtain ⟨h0, h1, -⟩ := sq_radii z
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h0, h1, sideValue]
  linear_combination (4 / 3 : ℝ) * z.im ^ 2 * hs

/-- Two nearly maximal radii on the side of the lens put the third well inside its disc. -/
theorem third_radius_lt {z : ℂ} (a0 : 19 / 10 < ‖z - slotDir 0‖) (a0' : ‖z - slotDir 0‖ < 2)
    (a1 : 19 / 10 < ‖z - slotDir 1‖) (a1' : ‖z - slotDir 1‖ < 2) (hu : sideValue z < 1) :
    ‖z - slotDir 2‖ < 19 / 10 := by
  obtain ⟨h0, h1, h2⟩ := sq_radii z
  have he := side_equation z
  have hR : ‖z - slotDir 2‖ ^ 2 =
      (‖z - slotDir 0‖ ^ 2 + ‖z - slotDir 1‖ ^ 2) / 2 + 3 / 2 * sideValue z := by
    rw [h0, h1, h2, sideValue]
    ring
  have b0 := And.intro (pow_lt_pow_left₀ a0 (by norm_num) two_ne_zero)
    (pow_lt_pow_left₀ a0' (norm_nonneg _) two_ne_zero)
  have b1 := And.intro (pow_lt_pow_left₀ a1 (by norm_num) two_ne_zero)
    (pow_lt_pow_left₀ a1' (norm_nonneg _) two_ne_zero)
  norm_num at b0 b1
  have hd : (‖z - slotDir 0‖ ^ 2 - ‖z - slotDir 1‖ ^ 2) ^ 2 ≤ (2 / 5) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hlow : (33 / 10 : ℝ) ^ 2 < (1 - sideValue z) ^ 2 := by nlinarith
  have hside := lt_of_pow_lt_pow_left₀ 2 (by linarith) hlow
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by nlinarith)

/-- Two nearly maximal radii and a third inside its disc put the point on the side of the
lens. -/
theorem lens {z : ℂ} (a0 : 19 / 10 < ‖z - slotDir 0‖) (a0' : ‖z - slotDir 0‖ < 2)
    (a1 : 19 / 10 < ‖z - slotDir 1‖) (a1' : ‖z - slotDir 1‖ < 2)
    (a2 : ‖z - slotDir 2‖ < 2) : ‖z - slotDir 2‖ < 19 / 10 ∧ sideValue z < 1 := by
  obtain ⟨h0, h1, h2⟩ := sq_radii z
  have b0 := pow_lt_pow_left₀ a0 (by norm_num) two_ne_zero
  have b1 := pow_lt_pow_left₀ a1 (by norm_num) two_ne_zero
  have b2 := pow_lt_pow_left₀ a2 (norm_nonneg _) two_ne_zero
  norm_num at b0 b1 b2
  have hu : sideValue z < 1 := by
    rw [sideValue]
    linarith
  exact ⟨third_radius_lt a0 a0' a1 a1' hu, hu⟩

/-- The height step of the radial part of the dome with top `T`, as a function of the height and
the radius. -/
def radialStep (T : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((x.1 - (2 / 5 + (1 - ramp (19 / 10) (192 / 100) x.2) * (T - 2 / 5))) /
    (ramp (19 / 10) (194 / 100) x.2 * ((2 - x.2) / 8) +
      (1 - ramp (19 / 10) (194 / 100) x.2) * (1 / 100)) + 1) / 2)

/-- Up to the plateau the step is radial. -/
theorem domeStep_eq_radialStep {T : ℝ} {q : ℝ × ℂ} (h : ‖q.2 - 1‖ ≤ 192 / 100) :
    domeStep T q = radialStep T (q.1, ‖q.2 - 1‖) := by
  rw [domeStep, domeHeight_of_le_plateau h]
  rfl

/-- The radial step is smooth inside the rim. -/
theorem contDiffAt_radialStep (T : ℝ) {x : ℝ × ℝ} (hx : x.2 < 2) :
    ContDiffAt ℝ ∞ (radialStep T) x := by
  have hw : ramp (19 / 10) (194 / 100) x.2 * ((2 - x.2) / 8) +
      (1 - ramp (19 / 10) (194 / 100) x.2) * (1 / 100) ≠ 0 := by
    obtain ⟨h0, h1⟩ := ramp_mem (19 / 10) (194 / 100) x.2
    rcases h0.eq_or_lt with e | e
    · rw [← e]
      norm_num
    · exact (by nlinarith [mul_pos e (sub_pos.2 hx)] : (0 : ℝ) < _).ne'
  have hr : ∀ a b : ℝ, ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => ramp a b y.2) x := fun a b =>
    (contDiff_ramp a b).contDiffAt.comp x contDiffAt_snd
  exact Real.smoothTransition.contDiffAt.comp x (((((contDiffAt_fst.sub (contDiffAt_const.add
    ((contDiffAt_const.sub (hr _ _)).mul contDiffAt_const))).div
      (((hr _ _).mul ((contDiffAt_const.sub contDiffAt_snd).div_const _)).add
        ((contDiffAt_const.sub (hr _ _)).mul contDiffAt_const)) hw).add contDiffAt_const)).div_const
          2)

/-- The step of the lowest dome over its top. -/
def flatStep (t : ℝ) : ℝ := Real.smoothTransition (((t - 1 / 2) / (1 / 100) + 1) / 2)

/-- The step over the top is smooth. -/
theorem contDiff_flatStep {n : ℕ∞} : ContDiff ℝ n flatStep :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).div_const _).add contDiff_const).div_const _)

/-- The derivative of the radius about a point. -/
def radiusDeriv (d z : ℂ) : ℂ →L[ℝ] ℝ :=
  (‖z - d‖⁻¹ * (z - d).re) • Complex.reCLM + (‖z - d‖⁻¹ * (z - d).im) • Complex.imCLM

/-- The derivative of the radius. -/
theorem hasFDerivAt_radius {d z : ℂ} (h : z ≠ d) :
    HasFDerivAt (fun w : ℂ => ‖w - d‖) (radiusDeriv d z) z := by
  have hz : ‖z - d‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
  have h1 := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const d).norm_sq).sqrt (pow_ne_zero 2 hz)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun w => (Real.sqrt_sq (norm_nonneg (w - d))).symm)
  ext v
  simp [radiusDeriv, Complex.inner, Real.sqrt_sq (norm_nonneg _)]
  field_simp
  ring

/-- Where a dome is radial, its form is the differential of the radial step. -/
theorem nodeForm_radial {k : Fin 3} {p : ℝ × ℂ} (h : ‖p.2 - slotDir k‖ < 192 / 100)
    (h0 : p.2 ≠ slotDir k) (v : ℝ × ℂ) :
    nodeForm k p v = v.1 * fderiv ℝ (radialStep (top k)) (p.1, ‖p.2 - slotDir k‖) (1, 0) +
      radiusDeriv (slotDir k) p.2 v.2 *
        fderiv ℝ (radialStep (top k)) (p.1, ‖p.2 - slotDir k‖) (0, 1) := by
  have hd : ‖(slotRotInv k p).2 - 1‖ < 2 := by
    rw [norm_slotRotInv_snd]
    linarith
  have hev : (fun q : ℝ × ℂ => domeStep (top k) (slotRotInvL k q)) =ᶠ[𝓝 p]
      fun q => radialStep (top k) (q.1, ‖q.2 - slotDir k‖) := by
    filter_upwards [(continuousAt_snd.sub continuousAt_const).norm.eventually
      (gt_mem_nhds h)] with q hq
    have hq' : ‖(slotRotInvL k q).2 - 1‖ ≤ 192 / 100 := by
      rw [slotRotInvL_apply, norm_slotRotInv_snd]
      exact le_of_lt hq
    rw [domeStep_eq_radialStep hq', slotRotInvL_apply, norm_slotRotInv_snd]
    rfl
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => domeStep (top k) (slotRotInvL k q))
      ((fderiv ℝ (domeStep (top k)) (slotRotInv k p)).comp (slotRotInvL k)) p :=
    ((contDiffAt_domeStep (top k) hd).differentiableAt (by simp)).hasFDerivAt.comp p
      (slotRotInvL k).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => radialStep (top k) (q.1, ‖q.2 - slotDir k‖))
      ((fderiv ℝ (radialStep (top k)) (p.1, ‖p.2 - slotDir k‖)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((radiusDeriv (slotDir k) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) p :=
    (((contDiffAt_radialStep (top k) (x := (p.1, ‖p.2 - slotDir k‖))
      (by show ‖p.2 - slotDir k‖ < 2; linarith)).differentiableAt (by simp)).hasFDerivAt).comp
        (f := fun q : ℝ × ℂ => (q.1, ‖q.2 - slotDir k‖)) p
        (hasFDerivAt_fst.prodMk ((hasFDerivAt_radius h0).comp (f := Prod.snd) p hasFDerivAt_snd))
  have he := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) v
  rw [nodeForm, domeForm, if_pos hd]
  refine he.trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [show (v.1, radiusDeriv (slotDir k) p.2 v.2) = v.1 • ((1 : ℝ), (0 : ℝ)) +
      radiusDeriv (slotDir k) p.2 v.2 • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Over the top of the lowest dome its form is the differential of the height step. -/
theorem nodeForm_two {p : ℝ × ℂ} (h : ‖p.2 - slotDir 2‖ < 19 / 10) (v : ℝ × ℂ) :
    nodeForm 2 p v = v.1 * deriv flatStep p.1 := by
  have hd : ‖(slotRotInv 2 p).2 - 1‖ < 2 := by
    rw [norm_slotRotInv_snd]
    linarith
  have hev : (fun q : ℝ × ℂ => domeStep (top 2) (slotRotInvL 2 q)) =ᶠ[𝓝 p]
      fun q => flatStep q.1 := by
    filter_upwards [(continuousAt_snd.sub continuousAt_const).norm.eventually
      (gt_mem_nhds h)] with q hq
    have hq' : ‖(slotRotInv 2 q).2 - 1‖ ≤ 19 / 10 := by
      rw [norm_slotRotInv_snd]
      exact le_of_lt hq
    rw [slotRotInvL_apply, domeStep, domeHeight_of_le hq', domeWidth,
      ramp_of_le (by norm_num) hq', flatStep, top]
    norm_num
    rfl
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => domeStep (top 2) (slotRotInvL 2 q))
      ((fderiv ℝ (domeStep (top 2)) (slotRotInv 2 p)).comp (slotRotInvL 2)) p :=
    ((contDiffAt_domeStep (top 2) hd).differentiableAt (by simp)).hasFDerivAt.comp p
      (slotRotInvL 2).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => flatStep q.1)
      ((fderiv ℝ flatStep p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) p :=
    ((contDiff_flatStep (n := ⊤)).differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have he := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) v
  rw [nodeForm, domeForm, if_pos hd]
  refine he.trans ?_
  show fderiv ℝ flatStep p.1 v.1 = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul]

/-- The Jacobian of the first two radii. -/
def lensJacobian (z : ℂ) : ℝ :=
  radiusDeriv (slotDir 0) z 1 * radiusDeriv (slotDir 1) z Complex.I -
    radiusDeriv (slotDir 0) z Complex.I * radiusDeriv (slotDir 1) z 1

/-- The Jacobian of the radii is positive on the side of the lens. -/
theorem lensJacobian_pos {z : ℂ} (h0 : z ≠ slotDir 0) (h1 : z ≠ slotDir 1)
    (hu : sideValue z < 1) : 0 < lensJacobian z := by
  have a0 : 0 < ‖z - slotDir 0‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have a1 : 0 < ‖z - slotDir 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : lensJacobian z =
      Real.sqrt 3 / 2 * (1 - sideValue z) / (‖z - slotDir 0‖ * ‖z - slotDir 1‖) := by
    simp only [lensJacobian, radiusDeriv, add_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, sideValue]
    field_simp
    rw [slotDir_eq_cases 0, slotDir_eq_cases 1]
    simp
    linear_combination z.im * hs
  rw [e]
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  have : 0 < 1 - sideValue z := by linarith
  positivity

/-- The lens in the plane. -/
def lensSet : Set ℂ :=
  {z | sideValue z < 1 ∧ ‖z - slotDir 0‖ ∈ Ioo (19 / 10 : ℝ) (192 / 100) ∧
    ‖z - slotDir 1‖ ∈ Ioo (19 / 10 : ℝ) (192 / 100)}

/-- A point of the lens is not a centre and is well inside the third disc. -/
theorem lensSet_spec {z : ℂ} (hz : z ∈ lensSet) :
    z ≠ slotDir 0 ∧ z ≠ slotDir 1 ∧ ‖z - slotDir 2‖ < 19 / 10 := by
  obtain ⟨hu, h0, h1⟩ := hz
  exact ⟨fun e => by norm_num [e] at h0, fun e => by norm_num [e] at h1,
    third_radius_lt h0.1 (h0.2.trans (by norm_num)) h1.1 (h1.2.trans (by norm_num)) hu⟩

/-- **The support of the triple product**: the heights within `1/80` of the lowest top, over the
lens. -/
theorem mem_of_tripleDensity_ne_zero {p : ℝ × ℂ} (h : tripleDensity p ≠ 0) :
    p.1 ∈ Icc (39 / 80 : ℝ) (41 / 80) ∧ p.2 ∈ lensSet := by
  have hnz : ∀ k, domeForm (top k) (slotRotInv k p) ≠ 0 := fun k hk => h <|
    Matrix.det_eq_zero_of_row_eq_zero k fun j => by simp [nodeForm, hk]
  have hb : ∀ k, ‖p.2 - slotDir k‖ < 2 ∧
      |p.1 - domeHeight (top k) (slotRotInv k p).2| ≤ 1 / 80 := fun k => by
    obtain ⟨a, b⟩ := near_dome_of_domeForm_ne_zero (hnz k)
    rw [norm_slotRotInv_snd] at a
    exact ⟨a, b⟩
  obtain ⟨a0, b0⟩ := hb 0
  obtain ⟨a1, b1⟩ := hb 1
  obtain ⟨a2, b2⟩ := hb 2
  rw [abs_le] at b0 b1 b2
  have hT : top 0 = 4 / 5 ∧ top 1 = 13 / 20 ∧ top 2 = 1 / 2 := ⟨rfl, rfl, rfl⟩
  obtain ⟨T0, T1, T2⟩ := hT
  rw [T0] at b0
  rw [T1] at b1
  rw [T2] at b2
  have up2 := (domeHeight_mem (show (2 : ℝ) / 5 ≤ 1 / 2 by norm_num) (slotRotInv 2 p).2).2
  have r0 : 19 / 10 < ‖p.2 - slotDir 0‖ := by
    by_contra! hle
    rw [domeHeight_of_le (by rwa [norm_slotRotInv_snd])] at b0
    linarith
  have r1 : 19 / 10 < ‖p.2 - slotDir 1‖ := by
    by_contra! hle
    rw [domeHeight_of_le (by rwa [norm_slotRotInv_snd])] at b1
    linarith
  obtain ⟨r2, hu⟩ := lens r0 a0 r1 a1 a2
  rw [domeHeight_of_le (by rw [norm_slotRotInv_snd]; exact r2.le)] at b2
  refine ⟨⟨by linarith, by linarith⟩, hu, ⟨r0, ?_⟩, r1, ?_⟩
  · by_contra! hle
    have := domeHeight_le_plateau (T := 4 / 5) (ζ := (slotRotInv 0 p).2)
      (by rwa [norm_slotRotInv_snd])
    linarith
  · by_contra! hle
    have := domeHeight_le_plateau (T := 13 / 20) (ζ := (slotRotInv 1 p).2)
      (by rwa [norm_slotRotInv_snd])
    linarith

/-- The triple product vanishes outside the lens. -/
theorem tripleDensity_eq_zero {p : ℝ × ℂ} (h : p ∉ Icc (39 / 80 : ℝ) (41 / 80) ×ˢ lensSet) :
    tripleDensity p = 0 :=
  by_contra fun hne => h (mem_of_tripleDensity_ne_zero hne)

/-- The product of the three derivatives over the lens. -/
def lensDensity (p : ℝ × ℂ) : ℝ :=
  deriv flatStep p.1 * (lensJacobian p.2 *
    (fderiv ℝ (radialStep (top 0)) (p.1, ‖p.2 - slotDir 0‖) (0, 1) *
      fderiv ℝ (radialStep (top 1)) (p.1, ‖p.2 - slotDir 1‖) (0, 1)))

/-- Over the lens the triple product is the product of the three derivatives. -/
theorem tripleDensity_eq_lensDensity {p : ℝ × ℂ} (hp : p.2 ∈ lensSet) :
    tripleDensity p = lensDensity p := by
  obtain ⟨n0, n1, r2⟩ := lensSet_spec hp
  rw [tripleDensity, Matrix.det_fin_three]
  simp only [Matrix.of_apply, nodeForm_radial hp.2.1.2 n0, nodeForm_radial hp.2.2.2 n1,
    nodeForm_two r2, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, map_zero, lensDensity, lensJacobian]
  ring

/-- The radial step climbs from zero to one across the ring, at the heights of the lowest
top. -/
theorem integral_fderiv_radialStep {T t : ℝ} (hT : 13 / 20 ≤ T)
    (ht : t ∈ Icc (39 / 80 : ℝ) (41 / 80)) :
    ∫ r in Ioo (19 / 10 : ℝ) (192 / 100), fderiv ℝ (radialStep T) (t, r) (0, 1) = 1 := by
  have hmem : ∀ r ∈ uIcc (19 / 10 : ℝ) (192 / 100), r < 2 := fun r hr => by
    rw [uIcc_of_le (by norm_num)] at hr
    linarith [hr.2]
  have hd : ∀ r ∈ uIcc (19 / 10 : ℝ) (192 / 100),
      HasDerivAt (fun s => radialStep T (t, s)) (fderiv ℝ (radialStep T) (t, r) (0, 1)) r :=
    fun r hr => ((contDiffAt_radialStep T (x := (t, r)) (hmem r hr)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
  have hc : ContinuousOn (fun r => fderiv ℝ (radialStep T) (t, r) (0, 1))
      (uIcc (19 / 10 : ℝ) (192 / 100)) := fun r hr =>
    (((contDiffAt_radialStep T (x := (t, r)) (hmem r hr)).fderiv_right (m := 0)
      (by simp)).continuousAt.comp (f := fun s => (t, s))
        (continuousAt_const.prodMk continuousAt_id) |>.clm_apply
          continuousAt_const).continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hI
  rw [hI]
  have e1 : radialStep T (t, 192 / 100) = 1 := by
    obtain ⟨h0, h1⟩ := ramp_mem (19 / 10) (194 / 100) (192 / 100)
    rw [radialStep]
    refine Real.smoothTransition.one_of_one_le ?_
    dsimp only
    rw [ramp_of_ge (a := 19 / 10) (b := 192 / 100) (by norm_num) le_rfl, le_div_iff₀ two_pos,
      ← sub_le_iff_le_add, le_div_iff₀ (by nlinarith)]
    nlinarith [ht.1]
  have e0 : radialStep T (t, 19 / 10) = 0 := by
    rw [radialStep]
    refine Real.smoothTransition.zero_of_nonpos ?_
    dsimp only
    rw [ramp_of_le (a := 19 / 10) (b := 192 / 100) (by norm_num) le_rfl,
      ramp_of_le (a := 19 / 10) (b := 194 / 100) (by norm_num) le_rfl]
    refine div_nonpos_of_nonpos_of_nonneg ?_ two_pos.le
    ring_nf
    linarith [ht.2]
  rw [e1, e0, sub_zero]

/-- The derivative of the map to the two radii. -/
def radiiDeriv (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (radiusDeriv (slotDir 0) z).smulRight (1 : ℂ) + (radiusDeriv (slotDir 1) z).smulRight Complex.I

/-- Its determinant is the Jacobian of the radii. -/
theorem det_radiiDeriv (z : ℂ) : (radiiDeriv z).det = lensJacobian z := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [radiiDeriv, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    lensJacobian]

/-- The lens is open. -/
theorem isOpen_lensSet : IsOpen lensSet := by
  have h : ∀ k, Continuous fun z : ℂ => ‖z - slotDir k‖ := fun k =>
    (continuous_id.sub continuous_const).norm
  have hu : Continuous sideValue := by unfold sideValue; fun_prop
  exact (isOpen_lt hu continuous_const).inter
    ((isOpen_Ioo.preimage (h 0)).inter (isOpen_Ioo.preimage (h 1)))

/-- **The two radii are coordinates of the lens.** -/
theorem integral_lens (G : ℝ → ℝ) (G' : ℝ → ℝ) :
    ∫ z in lensSet, lensJacobian z * (G ‖z - slotDir 0‖ * G' ‖z - slotDir 1‖) =
      (∫ r in Ioo (19 / 10 : ℝ) (192 / 100), G r) *
        ∫ r in Ioo (19 / 10 : ℝ) (192 / 100), G' r := by
  let Ψ : ℂ → ℂ := fun z => ‖z - slotDir 0‖ • (1 : ℂ) + ‖z - slotDir 1‖ • Complex.I
  have hre : ∀ z, (Ψ z).re = ‖z - slotDir 0‖ := fun z => by simp [Ψ]
  have him : ∀ z, (Ψ z).im = ‖z - slotDir 1‖ := fun z => by simp [Ψ]
  have hΨ : ∀ z ∈ lensSet, HasFDerivWithinAt Ψ (radiiDeriv z) lensSet z := fun z hz =>
    (((hasFDerivAt_radius (lensSet_spec hz).1).smul_const (1 : ℂ)).add
      ((hasFDerivAt_radius (lensSet_spec hz).2.1).smul_const Complex.I)).hasFDerivWithinAt
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hinj : InjOn Ψ lensSet := by
    intro z hz w hw e
    have e0 : ‖z - slotDir 0‖ = ‖w - slotDir 0‖ := by rw [← hre, ← hre, e]
    have e1 : ‖z - slotDir 1‖ = ‖w - slotDir 1‖ := by rw [← him, ← him, e]
    obtain ⟨a0, a1, -⟩ := sq_radii z
    obtain ⟨b0, b1, -⟩ := sq_radii w
    have hu : sideValue z = sideValue w := by
      have h := side_equation z
      rw [e0, e1, ← side_equation w] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · linarith
      · linarith [hz.1, hw.1]
    rw [e0, b0] at a0
    rw [e1, b1] at a1
    rw [sideValue, sideValue] at hu
    have hx : z.re = w.re := by linarith
    refine Complex.ext hx ?_
    exact mul_left_cancel₀ hs0.ne' (by linarith)
  have himage : Ψ '' lensSet =
      Ioo (19 / 10 : ℝ) (192 / 100) ×ℂ Ioo (19 / 10 : ℝ) (192 / 100) := by
    refine Set.Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨by rw [mem_preimage, hre]; exact hz.2.1, by rw [mem_preimage, him]; exact hz.2.2⟩
    · obtain ⟨hw0, hw1⟩ := hw
      rw [mem_preimage] at hw0 hw1
      have hq : 0 < 2 * (w.re ^ 2 + w.im ^ 2) - 3 - (w.re ^ 2 - w.im ^ 2) ^ 2 / 3 := by
        have b0 : 361 / 100 < w.re ^ 2 ∧ w.re ^ 2 < 4 :=
          ⟨by nlinarith [hw0.1], by nlinarith [hw0.1, hw0.2]⟩
        have b1 : 361 / 100 < w.im ^ 2 ∧ w.im ^ 2 < 4 :=
          ⟨by nlinarith [hw1.1], by nlinarith [hw1.1, hw1.2]⟩
        nlinarith
      set q := Real.sqrt (2 * (w.re ^ 2 + w.im ^ 2) - 3 - (w.re ^ 2 - w.im ^ 2) ^ 2 / 3) with hqd
      have hq0 : 0 < q := Real.sqrt_pos.2 hq
      have hq2 : q ^ 2 = 2 * (w.re ^ 2 + w.im ^ 2) - 3 - (w.re ^ 2 - w.im ^ 2) ^ 2 / 3 :=
        Real.sq_sqrt hq.le
      set d := w.re ^ 2 - w.im ^ 2 with hd
      let z : ℂ := ⟨(1 - q - d) / 4, (3 * (1 - q) + d) / (4 * Real.sqrt 3)⟩
      have hsy : Real.sqrt 3 * z.im = (3 * (1 - q) + d) / 4 := by
        show Real.sqrt 3 * ((3 * (1 - q) + d) / (4 * Real.sqrt 3)) = _
        field_simp
      have hy2 : z.im ^ 2 = ((3 * (1 - q) + d) / 4) ^ 2 / 3 := by
        rw [← hsy, mul_pow, hs3]
        ring
      obtain ⟨a0, a1, -⟩ := sq_radii z
      have hx : z.re = (1 - q - d) / 4 := rfl
      have h0 : ‖z - slotDir 0‖ = w.re := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by linarith [hw0.1])).1 ?_
        rw [a0, hy2, hx]
        linear_combination (1 / 4 : ℝ) * hq2 + (1 / 2 : ℝ) * hd
      have h1 : ‖z - slotDir 1‖ = w.im := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by linarith [hw1.1])).1 ?_
        rw [a1, hy2, hx, hsy]
        linear_combination (1 / 4 : ℝ) * hq2 - (1 / 2 : ℝ) * hd
      refine ⟨z, ⟨?_, ?_, ?_⟩, Complex.ext (by rw [hre, h0]) (by rw [him, h1])⟩
      · show z.re + Real.sqrt 3 * z.im < 1
        rw [hsy, hx]
        linarith
      · rw [h0]; exact hw0
      · rw [h1]; exact hw1
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    isOpen_lensSet.measurableSet hΨ hinj fun w => G w.re * G' w.im
  rw [himage] at h
  calc _ = ∫ z in lensSet, |(radiiDeriv z).det| • (G (Ψ z).re * G' (Ψ z).im) := by
        refine setIntegral_congr_fun isOpen_lensSet.measurableSet fun z hz => ?_
        obtain ⟨n0, n1, -⟩ := lensSet_spec hz
        rw [det_radiiDeriv, abs_of_pos (lensJacobian_pos n0 n1 hz.1), hre, him, smul_eq_mul]
    _ = _ := by
        rw [← h, ← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.symm.measurableEmbedding, ← setIntegral_prod_mul]
        rfl

/-- The product of the derivatives is integrable over the slab of the lens. -/
theorem integrableOn_lensDensity :
    IntegrableOn lensDensity (Icc (39 / 80 : ℝ) (41 / 80) ×ˢ lensSet) := by
  let K : Set ℂ := {z | ‖z - slotDir 0‖ ∈ Icc (19 / 10 : ℝ) (192 / 100) ∧
    ‖z - slotDir 1‖ ∈ Icc (19 / 10 : ℝ) (192 / 100)}
  have hn : ∀ k, Continuous fun z : ℂ => ‖z - slotDir k‖ := fun k =>
    (continuous_id.sub continuous_const).norm
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
      ((isClosed_Icc.preimage (hn 0)).inter (isClosed_Icc.preimage (hn 1))) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have h := norm_add_le (z - slotDir 0) (slotDir 0)
    have h1 : ‖slotDir 0‖ = 1 := by simp [slotDir]
    rw [sub_add_cancel, h1] at h
    linarith [hz.1.2]
  refine IntegrableOn.mono_set ?_ (prod_mono subset_rfl (show lensSet ⊆ K from fun z hz =>
    ⟨Ioo_subset_Icc_self hz.2.1, Ioo_subset_Icc_self hz.2.2⟩))
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hK) ?_
  rintro ⟨t, z⟩ ⟨-, hz⟩
  have hne : ∀ k, 19 / 10 ≤ ‖z - slotDir k‖ → z ≠ slotDir k := fun k hk e => by
    norm_num [e] at hk
  have hL : ∀ k, 19 / 10 ≤ ‖z - slotDir k‖ → ∀ v, ContinuousAt
      (fun q : ℝ × ℂ => radiusDeriv (slotDir k) q.2 v) (t, z) := fun k hk v => by
    have h0 : ‖z - slotDir k‖ ≠ 0 := by linarith
    have hc : ContinuousAt (fun q : ℝ × ℂ => q.2 - slotDir k) (t, z) :=
      continuousAt_snd.sub continuousAt_const
    exact ((((hc.norm.inv₀ h0).mul (Complex.continuous_re.continuousAt.comp hc)).mul
      continuousAt_const).add (((hc.norm.inv₀ h0).mul (Complex.continuous_im.continuousAt.comp
        hc)).mul continuousAt_const))
  have hR : ∀ k, ‖z - slotDir k‖ ≤ 192 / 100 → ∀ T, ContinuousAt
      (fun q : ℝ × ℂ => fderiv ℝ (radialStep T) (q.1, ‖q.2 - slotDir k‖) (0, 1)) (t, z) :=
    fun k hk T => ((((contDiffAt_radialStep T (x := (t, ‖z - slotDir k‖))
      (by show ‖z - slotDir k‖ < 2; linarith)).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (f := fun q : ℝ × ℂ => (q.1, ‖q.2 - slotDir k‖))
        (continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const).norm)).clm_apply
          continuousAt_const)
  refine ContinuousAt.continuousWithinAt ?_
  exact ((((contDiff_flatStep (n := ⊤)).continuous_deriv (by simp)).continuousAt.comp
    continuousAt_fst)).mul ((((hL 0 hz.1.1 _).mul (hL 1 hz.2.1 _)).sub
      ((hL 0 hz.1.1 _).mul (hL 1 hz.2.1 _))).mul ((hR 0 hz.1.2 _).mul (hR 1 hz.2.2 _)))

/-- **The triple number of a node is one.** -/
theorem integral_tripleDensity : ∫ p, tripleDensity p = 1 := by
  have hs : MeasurableSet (Icc (39 / 80 : ℝ) (41 / 80) ×ˢ lensSet) :=
    measurableSet_Icc.prod isOpen_lensSet.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (39 / 80 : ℝ) (41 / 80) ×ˢ lensSet) fun p hp => tripleDensity_eq_zero hp,
    setIntegral_congr_fun hs fun p hp => tripleDensity_eq_lensDensity hp.2]
  have hint : IntegrableOn lensDensity (Icc (39 / 80 : ℝ) (41 / 80) ×ˢ lensSet)
      ((volume : Measure ℝ).prod (volume : Measure ℂ)) := by
    rw [← Measure.volume_eq_prod]
    exact integrableOn_lensDensity
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  have inner : ∀ t ∈ Icc (39 / 80 : ℝ) (41 / 80),
      ∫ z in lensSet, lensDensity (t, z) = deriv flatStep t := fun t ht => by
    simp only [lensDensity]
    rw [integral_const_mul, integral_lens (fun r => fderiv ℝ (radialStep (top 0)) (t, r) (0, 1))
      fun r => fderiv ℝ (radialStep (top 1)) (t, r) (0, 1),
      integral_fderiv_radialStep (by norm_num [top]) ht,
      integral_fderiv_radialStep (by norm_num [top]) ht, mul_one, mul_one]
  rw [setIntegral_congr_fun measurableSet_Icc inner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := flatStep)
      (fun t _ => (((contDiff_flatStep (n := ⊤)).differentiable (by simp)) t).hasDerivAt)
      (((contDiff_flatStep (n := ⊤)).continuous_deriv (by simp)).intervalIntegrable _ _)]
  rw [flatStep, flatStep, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]

end Manifold3.KKT.Node
