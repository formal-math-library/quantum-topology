/-
A solid cylinder of space cut along its disc, with the rims rounded.
-/
import Canon.Lemmas.Manifold3.LevelSurface
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The rounded cylinder

An example for the tests of compressions: the half-thickness of a neighbourhood of the middle
disc of the solid cylinder whose two caps continue the wall smoothly.

* `StandardForms.CassonGordon.RoundedCylinder.rimProfile`: the half-thickness.
* `StandardForms.CassonGordon.RoundedCylinder.rimEquation`: the equation of caps and wall.
-/

namespace StandardForms.CassonGordon.RoundedCylinder

open Set Metric Topology Manifold3.WeakReducibilityTest
open scoped Manifold ContDiff

/-- Space as the product of the horizontal plane and the vertical line, as a tube. -/
noncomputable def spaceTube : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) E3 ∞ where
  toFun p := !₂[p.1.re, p.1.im, p.2]
  invFun q := (shadow 0 q, q 2)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' p _ := by simp [shadow, Complex.re_add_im]
  right_inv' q _ := by
    ext i
    fin_cases i <;> simp [shadow]
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ))
    · exact Complex.imCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ))
    · simpa using contDiff_snd
  contMDiffOn_invFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    refine ContDiff.prodMk ?_ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    unfold shadow
    exact ((Complex.ofRealCLM.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 3)).contDiff).sub contDiff_const))).add ((Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).mul contDiff_const)

/-- The logarithm of the rim depth is below minus one. -/
theorem log_depth_lt {a : ℝ} (ha : 0 < a) (ha' : a ≤ (2 * Real.exp 1)⁻¹) : Real.log a < -1 := by
  have h : (2 * Real.exp 1)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg, mul_inv]
    linarith [inv_pos.2 (Real.exp_pos 1)]
  calc Real.log a < Real.log (Real.exp (-1)) := Real.log_lt_log ha (ha'.trans_lt h)
    _ = -1 := Real.log_exp _

/-- The half-thickness of a rounded neighbourhood of the disc. -/
noncomputable def rimProfile (z : ℂ) : ℝ :=
  Real.sqrt (1 + (Real.log ((1 - ‖z‖ ^ 2) / (2 * Real.exp 1)))⁻¹)

/-- The equation of the compressed cylinder. -/
noncomputable def rimEquation (q : E3) : ℝ :=
  1 - q 0 ^ 2 - q 1 ^ 2 - 2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2)

/-- The values of the profile and its equation at the points over the disc. -/
theorem rimProfile_spec {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < rimProfile z ∧ rimProfile z ≤ 1 ∧ (‖z‖ = 1 → rimProfile z = 1) ∧
      (‖z‖ < 1 → ∀ t : ℝ, 1 - ‖z‖ ^ 2 = 2 * Real.exp 1 * expNegInvGlue (1 - t ^ 2) ↔
        |t| = rimProfile z) := by
  rcases hz.lt_or_eq with hlt | heq
  swap
  · have : rimProfile z = 1 := by simp [rimProfile, heq]
    exact ⟨this ▸ one_pos, this.le, fun _ => this, fun h => absurd heq h.ne⟩
  set a := (1 - ‖z‖ ^ 2) / (2 * Real.exp 1) with ha_def
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have hlog := log_depth_lt ha (by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖z‖]) (by positivity))
  have hl0 : Real.log a < 0 := by linarith
  have hneg : (Real.log a)⁻¹ < 0 := inv_lt_zero.2 hl0
  have hgt : -1 < (Real.log a)⁻¹ := by
    nlinarith [mul_inv_cancel₀ hl0.ne]
  have hσ : rimProfile z = Real.sqrt (1 + (Real.log a)⁻¹) := rfl
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_, fun h => absurd h hlt.ne, fun _ t => ?_⟩
  · rw [hσ, Real.sqrt_le_one]
    linarith
  have key : (1 - ‖z‖ ^ 2 = 2 * Real.exp 1 * expNegInvGlue (1 - t ^ 2)) ↔
      expNegInvGlue (1 - t ^ 2) = a := by
    rw [ha_def, eq_div_iff (by positivity : (2 * Real.exp 1) ≠ 0), mul_comm, eq_comm]
  rw [key, hσ]
  constructor
  · intro h
    have hu : ¬ 1 - t ^ 2 ≤ 0 := fun hu => ha.ne' (h ▸ expNegInvGlue.zero_of_nonpos hu)
    rw [expNegInvGlue, if_neg hu] at h
    rw [← h, Real.log_exp, inv_neg, inv_inv, ← Real.sqrt_sq_eq_abs]
    congr 1
    ring
  · intro h
    have ht : t ^ 2 = 1 + (Real.log a)⁻¹ := by
      rw [← sq_abs, h, Real.sq_sqrt (by linarith)]
    rw [ht, expNegInvGlue, if_neg (by linarith),
      show -(1 - (1 + (Real.log a)⁻¹))⁻¹ = Real.log a by
        rw [sub_add_cancel_left, inv_neg, inv_inv, neg_neg], Real.exp_log ha]

/-- The profile is continuous on the closed disc. -/
theorem continuousOn_rimProfile : ContinuousOn rimProfile (closedBall 0 1) := by
  have hφ : ContinuousOn (fun a : ℝ => (Real.log a)⁻¹) (Icc 0 (2 * Real.exp 1)⁻¹) := by
    intro a ha
    rcases ha.1.eq_or_lt with rfl | hpos
    · refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_punctured_nhds]
      simpa [Pi.inv_def] using (Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot)
    · exact ((Real.continuousAt_log hpos.ne').inv₀
        (by linarith [log_depth_lt hpos ha.2])).continuousWithinAt
  refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add
    (hφ.comp ((continuous_const.sub (continuous_norm.pow 2)).div_const _).continuousOn ?_))
  intro z hz
  have hz1 := mem_closedBall_zero_iff.1 hz
  refine ⟨div_nonneg (by nlinarith [norm_nonneg z]) (by positivity), ?_⟩
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖z‖]) (by positivity)

/-- The equation is smooth and regular on its zeros. -/
theorem rimEquation_regular :
    ContDiff ℝ ∞ rimEquation ∧ ∀ q, rimEquation q = 0 → fderiv ℝ rimEquation q ≠ 0 := by
  have hF : ContDiff ℝ ∞ rimEquation := by
    have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    exact ((contDiff_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)).sub
      (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub ((h 2).pow 2))))
  refine ⟨hF, fun q hq hzero => ?_⟩
  have along : ∀ (k : Fin 3) (d : ℝ),
      HasDerivAt (fun s : ℝ => rimEquation (q + s • EuclideanSpace.single k (1 : ℝ))) d 0 →
      d = 0 := fun k d hd => by
    have hl : HasDerivAt (fun s : ℝ => q + s • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add q
    have hc := (hF.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    rw [hd.unique hc, hzero]
    rfl
  have hlin : ∀ x : ℝ, HasDerivAt (fun s : ℝ => (x + s) ^ 2) (2 * x) 0 := fun x => by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add x).fun_pow 2)
  have h0 := along 0 (-(2 * q 0)) (by
    refine ((((hlin (q 0)).const_sub 1).sub_const (q 1 ^ 2)).sub_const
      (2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [rimEquation])
  have h1 := along 1 (-(2 * q 1)) (by
    refine (((hlin (q 1)).const_sub (1 - q 0 ^ 2)).sub_const
      (2 * Real.exp 1 * expNegInvGlue (1 - q 2 ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [rimEquation])
  have hq0 : q 0 = 0 := by linarith
  have hq1 : q 1 = 0 := by linarith
  have hu : 0 < 1 - q 2 ^ 2 := not_le.1 fun hu => by
    simp [rimEquation, hq0, hq1, expNegInvGlue.zero_of_nonpos hu] at hq
  have hg : HasDerivAt expNegInvGlue
      (Real.exp (-(1 - q 2 ^ 2)⁻¹) * ((1 - q 2 ^ 2) ^ 2)⁻¹) (1 - q 2 ^ 2) := by
    refine (HasDerivAt.congr_of_eventuallyEq (by
      simpa [neg_neg] using ((hasDerivAt_inv hu.ne').neg.exp))
      ((eventually_gt_nhds hu).mono fun x hx => by simp [expNegInvGlue, not_le.2 hx]))
  have h2 := along 2 _ (by
    refine (((hg.comp_of_eq (0 : ℝ) ((hlin (q 2)).const_sub 1) (by simp)).const_mul
      (2 * Real.exp 1)).const_sub (1 - q 0 ^ 2 - q 1 ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [rimEquation])
  have hne : q 2 ≠ 0 := fun h => by
    simp [rimEquation, hq0, hq1, h, expNegInvGlue, mul_assoc, ← Real.exp_add] at hq
    norm_num at hq
  have : 0 < Real.exp (-(1 - q 2 ^ 2)⁻¹) * ((1 - q 2 ^ 2) ^ 2)⁻¹ := by positivity
  simp [Real.exp_ne_zero, this.ne', hne] at h2

/-- Over the disc the equation is nonnegative exactly off the neighbourhood. -/
theorem rimProfile_le_iff {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℝ) :
    2 * Real.exp 1 * expNegInvGlue (1 - t ^ 2) ≤ 1 - ‖z‖ ^ 2 ↔ rimProfile z ≤ |t| := by
  rcases hz.lt_or_eq with hlt | heq
  swap
  · rw [(rimProfile_spec hz).2.2.1 heq, heq]
    rcases lt_or_ge |t| 1 with ht | ht
    · have : 0 < expNegInvGlue (1 - t ^ 2) :=
        expNegInvGlue.pos_of_pos (by nlinarith [sq_abs t, abs_nonneg t])
      exact iff_of_false (by nlinarith [Real.exp_pos 1]) (not_le.2 ht)
    · exact iff_of_true (by
        rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs t])]
        norm_num) ht
  set a := (1 - ‖z‖ ^ 2) / (2 * Real.exp 1) with ha_def
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have hl0 : Real.log a < 0 := by
    have := log_depth_lt ha (by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖z‖]) (by positivity))
    linarith
  have hσ : rimProfile z = Real.sqrt (1 + (Real.log a)⁻¹) := rfl
  rw [← le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.exp 1), ← ha_def, hσ,
    Real.sqrt_le_left (abs_nonneg t), sq_abs]
  rcases le_or_gt (1 - t ^ 2) 0 with hu | hu
  · rw [expNegInvGlue.zero_of_nonpos hu]
    exact iff_of_true ha.le (by linarith [inv_lt_zero.2 hl0])
  · rw [expNegInvGlue, if_neg (not_le.2 hu), ← Real.le_log_iff_exp_le ha,
      ← inv_le_inv_of_neg hl0 (neg_lt_zero.2 (inv_pos.2 hu)), inv_neg, inv_inv]
    constructor <;> intro h <;> linarith

/-- The space tube cut down to the open box of radius and half-height `2`, with the junk values
`g` outside it. -/
noncomputable def boxTube (g : ℂ × ℝ → E3) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) E3 ∞ :=
  haveI := Classical.decPred fun p : ℂ × ℝ => p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2
  { toFun := fun p => if p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2 then spaceTube p else g p
    invFun := fun q => (shadow 0 q, q 2)
    source := ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2
    target := (fun q : E3 => (shadow 0 q, q 2)) ⁻¹' (ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2)
    map_source' := fun p hp => by
      rw [if_pos hp]
      show (shadow 0 (spaceTube p), (spaceTube p) 2) ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2
      rwa [show (shadow 0 (spaceTube p), (spaceTube p) 2) = p from
        spaceTube.left_inv' (mem_univ p)]
    map_target' := fun _ h => h
    left_inv' := fun p hp => by rw [if_pos hp]; exact spaceTube.left_inv' (mem_univ p)
    right_inv' := fun q hq => by
      replace hq : (shadow 0 q, q 2) ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2 := hq
      rw [if_pos hq]
      exact spaceTube.right_inv' (mem_univ q)
    open_source := isOpen_ball.prod isOpen_Ioo
    open_target := (isOpen_ball.prod isOpen_Ioo).preimage (continuousOn_univ.1 spaceTube.contMDiffOn_invFun.continuousOn)
    contMDiffOn_toFun := (spaceTube.contMDiffOn_toFun.mono (subset_univ _)).congr
      fun p hp => if_pos hp
    contMDiffOn_invFun := spaceTube.contMDiffOn_invFun.mono (subset_univ _) }

/-- Inside the box the tube is that of space, outside it the junk values. -/
theorem boxTube_apply (g : ℂ × ℝ → E3) (p : ℂ × ℝ) :
    (p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2 → boxTube g p = spaceTube p) ∧
      (p ∉ ball (0 : ℂ) 2 ×ˢ Ioo (-2 : ℝ) 2 → boxTube g p = g p) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

end StandardForms.CassonGordon.RoundedCylinder
