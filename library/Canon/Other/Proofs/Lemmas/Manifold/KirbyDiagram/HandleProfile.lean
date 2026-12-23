import Canon.Other.Proofs.Manifold.KirbyDiagram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of a handle along a flow

A handle attached along a tube in a section of a flow is read in a linear box `(x, y)` at the
saddle, where the flow is `(e⁻ᵗ x, eᵗ y)`. It is parametrised by `(a, z)`: the orbit is that of
`(a / √(coreSquare), z / √(1 + ‖z‖²))`, the time is `handleTime` of the depth in the collar and of
the weight of `z`. For `‖a‖ ≥ 1` the orbit does not depend on `‖a‖` and the depth is the logarithm
of the radius at which the handle is glued to the ball; for `‖a‖ ≤ 1` the time is the depth
counted back from the exit time `log` of the inverse weight.

## Main definitions

* `Canon.FlowHandle.coreSquare`, `depth`, `blend`, `handleTime`, `cocoreWeight`, `profile`.

## Main results

* `Canon.FlowHandle.injective_profile`, `Canon.FlowHandle.injective_fderiv_profile`;
* `Canon.FlowHandle.exists_profile_eq`: the part `‖a‖ ≤ 1` covers all later points.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.FlowHandle

/-- A smooth positive function of the squared radius which is the identity from one on. -/
def coreSquare (R : ℝ) : ℝ := R + expNegInvGlue (1 - R)

/-- The depth in the collar: minus the logarithm of `collarRadius` from one on. -/
def depth (R : ℝ) : ℝ := Real.log (2 * coreSquare R / (coreSquare R + 1)) / 2

/-- Zero for negative depths and one from depth `1 / 4` on. -/
def blend (s : ℝ) : ℝ := Real.smoothTransition (4 * s)

/-- The time along an orbit of weight `e` at depth `s`. -/
def handleTime (e s : ℝ) : ℝ := -s - Real.log ((1 - blend s) * e + blend s)

/-- The weight of the cocore point `z`. -/
def cocoreWeight {F : Type*} [NormedAddCommGroup F] (z : F) : ℝ := Real.exp (-(1 + ‖z‖ ^ 2))

/-- The time along the orbit of a handle point with squared radii `R` and `Z`. -/
def profileTime (R Z : ℝ) : ℝ := handleTime (Real.exp (-(1 + Z))) (depth R)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The point of the linear model that a handle point stands for. -/
def profile (p : E × F) : E × F :=
  ((Real.exp (-profileTime (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) * (√(coreSquare (‖p.1‖ ^ 2)))⁻¹) • p.1,
    (Real.exp (profileTime (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) * (√(1 + ‖p.2‖ ^ 2))⁻¹) • p.2)

theorem coreSquare_of_one_le {R : ℝ} (h : 1 ≤ R) : coreSquare R = R := by
  simp [coreSquare, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]

theorem coreSquare_pos {R : ℝ} (h : 0 ≤ R) : 0 < coreSquare R := by
  rcases eq_or_lt_of_le h with rfl | h
  · simpa [coreSquare] using expNegInvGlue.pos_of_pos one_pos
  · exact add_pos_of_pos_of_nonneg h (expNegInvGlue.nonneg _)

theorem contDiff_coreSquare : ContDiff ℝ ∞ coreSquare :=
  contDiff_id.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The derivative of `expNegInvGlue` is less than one. -/
theorem deriv_expNegInvGlue_lt_one (x : ℝ) :
    deriv expNegInvGlue x < 1 := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  simp only [Polynomial.derivative_one, sub_zero, mul_one, Polynomial.eval_one, one_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [h.deriv]
  rcases le_or_gt x 0 with hx | hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  rw [expNegInvGlue, if_neg hx.not_ge, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_one (Real.exp_pos _)]
  have := Real.sum_le_exp_of_nonneg (inv_nonneg.2 hx.le) 4
  simp [Finset.sum_range_succ, Nat.factorial] at this
  simp only [← inv_pow] at this
  nlinarith [mul_nonneg (inv_nonneg.2 hx.le) (sq_nonneg (x⁻¹ - 3 / 2)), inv_pos.2 hx]

/-- `coreSquare` is strictly increasing. -/
theorem strictMono_coreSquare : StrictMono coreSquare := by
  refine strictMono_of_deriv_pos fun x => ?_
  have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - x)) (1 - x) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h : HasDerivAt coreSquare (1 + deriv expNegInvGlue (1 - x) * (-1)) x :=
    (hasDerivAt_id x).add (hg.comp x ((hasDerivAt_id x).const_sub 1))
  rw [h.deriv]
  linarith [deriv_expNegInvGlue_lt_one (1 - x)]

/-- `coreSquare` is at least its derivative times the radius. -/
theorem mul_deriv_coreSquare_le {R : ℝ} (h : 0 ≤ R) : R * deriv coreSquare R ≤ coreSquare R := by
  have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - R)) (1 - R) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hd : HasDerivAt coreSquare (1 + deriv expNegInvGlue (1 - R) * (-1)) R :=
    (hasDerivAt_id R).add (hg.comp R ((hasDerivAt_id R).const_sub 1))
  have hd' : 0 ≤ deriv expNegInvGlue (1 - R) := expNegInvGlue.monotone.deriv_nonneg
  rw [hd.deriv, coreSquare]
  nlinarith [expNegInvGlue.nonneg (1 - R), mul_nonneg h hd']

/-- The squared radius of the orbit grows with the squared radius. -/
theorem monotoneOn_div_coreSquare : MonotoneOn (fun R => R / coreSquare R) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun R hR => ?_
  · exact continuousOn_id.div contDiff_coreSquare.continuous.continuousOn
      fun R hR => (coreSquare_pos hR).ne'
  · intro R hR
    rw [interior_Ici] at hR
    exact (differentiableAt_id.div (contDiff_coreSquare.differentiable (by simp) R)
      (coreSquare_pos (le_of_lt hR)).ne').differentiableWithinAt
  · rw [interior_Ici] at hR
    have hd := (hasDerivAt_id R).div ((contDiff_coreSquare.differentiable (by simp) R).hasDerivAt)
      (coreSquare_pos (le_of_lt hR)).ne'
    simp only [id_eq] at hd
    have hd' : HasDerivAt (fun R => R / coreSquare R)
        ((1 * coreSquare R - R * deriv coreSquare R) / coreSquare R ^ 2) R := hd
    rw [hd'.deriv]
    exact div_nonneg (by linarith [mul_deriv_coreSquare_le (le_of_lt hR)]) (sq_nonneg _)

theorem div_coreSquare_le_one {R : ℝ} (h : 0 ≤ R) : R / coreSquare R ≤ 1 := by
  rw [div_le_one (coreSquare_pos h)]
  exact le_add_of_nonneg_right (expNegInvGlue.nonneg _)

theorem depth_one : depth 1 = 0 := by
  simp [depth, coreSquare_of_one_le le_rfl]
  norm_num

theorem strictMonoOn_depth : StrictMonoOn depth (Ici 0) := by
  intro R hR R' hR' h
  have h1 := coreSquare_pos (R := R) hR
  have h2 := strictMono_coreSquare h
  have h3 : 0 < coreSquare R + 1 := by linarith
  have h4 : 0 < coreSquare R' + 1 := by linarith
  unfold depth
  refine div_lt_div_of_pos_right (Real.log_lt_log (by positivity) ?_) two_pos
  rw [div_lt_div_iff₀ h3 h4]
  nlinarith

theorem depth_nonpos {R : ℝ} (h : 0 ≤ R) (h1 : R ≤ 1) : depth R ≤ 0 := by
  rw [← depth_one]
  exact strictMonoOn_depth.monotoneOn h (show (0 : ℝ) ≤ 1 from zero_le_one) h1

theorem contDiffAt_depth {R : ℝ} (h : 0 ≤ R) : ContDiffAt ℝ ∞ depth R := by
  have hF := coreSquare_pos h
  have hc := contDiff_coreSquare.contDiffAt (x := R)
  exact (((contDiffAt_const.mul hc).div (hc.add contDiffAt_const) (by positivity)).log
    (div_pos (mul_pos two_pos hF) (add_pos hF one_pos)).ne').div_const 2

theorem deriv_depth_pos {R : ℝ} (h : 0 ≤ R) : 0 < deriv depth R := by
  have hF := coreSquare_pos h
  have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - R)) (1 - R) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hd : HasDerivAt coreSquare (1 + deriv expNegInvGlue (1 - R) * (-1)) R :=
    (hasDerivAt_id R).add (hg.comp R ((hasDerivAt_id R).const_sub 1))
  have hlog := (((hd.const_mul 2).div (hd.add_const 1) (by positivity)).log
    (by simp only [Pi.div_apply]; positivity)).div_const 2
  rw [(show HasDerivAt depth _ R from hlog).deriv]
  have hpos : 0 < 1 + deriv expNegInvGlue (1 - R) * (-1) := by
    linarith [deriv_expNegInvGlue_lt_one (1 - R)]
  simp only [Pi.div_apply]
  refine div_pos (div_pos (div_pos ?_ (by positivity)) (by positivity)) two_pos
  nlinarith

/-- From one on the depth is minus the logarithm of the radius of the collar. -/
theorem depth_sq {r : ℝ} (h : 1 ≤ r) : depth (r ^ 2) = -Real.log (Link.collarRadius r) := by
  have hr : 0 < r := one_pos.trans_le h
  rw [depth, coreSquare_of_one_le (one_le_pow₀ h), Link.collarRadius,
    Real.log_sqrt (by positivity), ← neg_div, ← Real.log_inv]
  congr 2
  field_simp

theorem blend_of_nonpos {s : ℝ} (h : s ≤ 0) : blend s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem blend_of_ge {s : ℝ} (h : 1 / 4 ≤ s) : blend s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem blend_nonneg (s : ℝ) : 0 ≤ blend s := Real.smoothTransition.nonneg _

theorem blend_le_one (s : ℝ) : blend s ≤ 1 := Real.smoothTransition.le_one _

theorem blend_pos {s : ℝ} (h : 0 < s) : 0 < blend s :=
  Real.smoothTransition.pos_of_pos (by linarith)

theorem monotone_blend : Monotone blend := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem mixed_pos {e s : ℝ} (he : 0 ≤ e) (h : 0 < e ∨ 0 < s) :
    0 < (1 - blend s) * e + blend s := by
  rcases eq_or_lt_of_le (blend_nonneg s) with hb | hb
  · rcases h with h | h
    · simpa [← hb] using h
    · exact absurd hb.symm (blend_pos h).ne'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (blend_le_one s)) he) hb

theorem handleTime_of_nonpos {e s : ℝ} (h : s ≤ 0) : handleTime e s = -s - Real.log e := by
  simp [handleTime, blend_of_nonpos h]

theorem handleTime_of_ge {e s : ℝ} (h : 1 / 4 ≤ s) : handleTime e s = -s := by
  simp [handleTime, blend_of_ge h]

theorem neg_le_handleTime {e s : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (h : 0 < e ∨ 0 < s) :
    -s ≤ handleTime e s := by
  have h1 := Real.log_nonpos (mixed_pos he h).le (by
    nlinarith [blend_le_one s, mul_nonneg (sub_nonneg.2 (blend_le_one s)) (sub_nonneg.2 he1)])
  unfold handleTime
  linarith

/-- In the collar the time stays before the exit. -/
theorem handleTime_lt {e s : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hs : 0 < s) :
    handleTime e s < -Real.log e := by
  have h1 : Real.log e ≤ Real.log ((1 - blend s) * e + blend s) :=
    Real.log_le_log he (by nlinarith [blend_nonneg s])
  unfold handleTime
  linarith

/-- The time decreases as the depth grows. -/
theorem handleTime_lt_handleTime {e s s' : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (h : 0 < e ∨ 0 < s)
    (hs : s < s') : handleTime e s' < handleTime e s := by
  have h1 : Real.log ((1 - blend s) * e + blend s) ≤
      Real.log ((1 - blend s') * e + blend s') :=
    Real.log_le_log (mixed_pos he h) (by nlinarith [monotone_blend hs.le])
  unfold handleTime
  linarith

/-- The time grows as the weight gets smaller. -/
theorem handleTime_le_handleTime {e e' s : ℝ} (he' : 0 < e') (h : e' ≤ e) :
    handleTime e s ≤ handleTime e' s := by
  have h1 : Real.log ((1 - blend s) * e' + blend s) ≤
      Real.log ((1 - blend s) * e + blend s) :=
    Real.log_le_log (mixed_pos he'.le (.inl he')) (by nlinarith [blend_le_one s])
  unfold handleTime
  linarith

theorem contDiffAt_handleTime {e s : ℝ} (he : 0 ≤ e) (h : 0 < e ∨ 0 < s) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => handleTime p.1 p.2) (e, s) := by
  have hb : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => blend p.2) (e, s) :=
    contDiff_blend.contDiffAt.comp (e, s) contDiffAt_snd
  exact contDiffAt_snd.neg.sub
    ((((contDiffAt_const.sub hb).mul contDiffAt_fst).add hb).log (mixed_pos he h).ne')

theorem hasDerivAt_handleTime {e s : ℝ} (he : 0 ≤ e) (h : 0 < e ∨ 0 < s) :
    HasDerivAt (handleTime e)
      (-1 - (1 - e) * deriv blend s / ((1 - blend s) * e + blend s)) s := by
  have hb : HasDerivAt blend (deriv blend s) s :=
    (contDiff_blend.differentiable (by simp) s).hasDerivAt
  have := (hasDerivAt_id s).neg.sub
    ((((hb.const_sub 1).mul_const e).add hb).log (mixed_pos he h).ne')
  exact this.congr_deriv (by simp only [Pi.add_apply]; ring)

theorem deriv_handleTime_neg {e s : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (h : 0 < e ∨ 0 < s) :
    deriv (handleTime e) s < 0 := by
  rw [(hasDerivAt_handleTime he h).deriv]
  have : 0 ≤ (1 - e) * deriv blend s / ((1 - blend s) * e + blend s) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 he1) monotone_blend.deriv_nonneg) (mixed_pos he h).le
  linarith

/-- The weight of a cocore point is that of its foot in the tube. -/
theorem expNegInvGlue_foot (Z : ℝ) (hZ : 0 ≤ Z) :
    expNegInvGlue (1 - Z / (1 + Z)) = Real.exp (-(1 + Z)) := by
  have h : 1 - Z / (1 + Z) = (1 + Z)⁻¹ := by field_simp; ring
  rw [h, expNegInvGlue, if_neg (by simp; linarith), inv_inv]

theorem contDiffAt_profileTime {R Z : ℝ} (hR : 0 ≤ R) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => profileTime q.1 q.2) (R, Z) :=
  (contDiffAt_handleTime (Real.exp_pos _).le (.inl (Real.exp_pos _))).comp (R, Z)
    (((contDiffAt_const.add contDiffAt_snd).neg.exp).prodMk
      ((contDiffAt_depth hR).comp (R, Z) contDiffAt_fst))

theorem profileTime_of_le_one {R Z : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1) :
    profileTime R Z = 1 + Z - depth R := by
  rw [profileTime, handleTime_of_nonpos (depth_nonpos hR hR1), Real.log_exp]
  ring

theorem profileTime_lt_profileTime {R R' Z : ℝ} (hR : 0 ≤ R) (hZ : 0 ≤ Z) (h : R < R') :
    profileTime R' Z < profileTime R Z :=
  handleTime_lt_handleTime (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    (.inl (Real.exp_pos _)) (strictMonoOn_depth hR (hR.trans h.le) h)

theorem profileTime_le_profileTime {R Z Z' : ℝ} (h : Z ≤ Z') :
    profileTime R Z ≤ profileTime R Z' :=
  handleTime_le_handleTime (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith))

/-- The partial derivatives of the time have the signs of its monotonicity. -/
theorem deriv_profileTime {R Z : ℝ} (hR : 0 ≤ R) (hZ : 0 ≤ Z) :
    deriv (fun x => profileTime x Z) R < 0 ∧ 0 ≤ deriv (profileTime R) Z := by
  refine ⟨?_, Monotone.deriv_nonneg fun _ _ h => profileTime_le_profileTime h⟩
  have h : HasDerivAt (fun x => profileTime x Z)
      (deriv (handleTime (Real.exp (-(1 + Z)))) (depth R) * deriv depth R) R :=
    ((hasDerivAt_handleTime (Real.exp_pos _).le
      (.inl (Real.exp_pos _))).differentiableAt.hasDerivAt).comp R
      ((contDiffAt_depth hR).differentiableAt (by simp)).hasDerivAt
  rw [h.deriv]
  exact mul_neg_of_neg_of_pos (deriv_handleTime_neg (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) (.inl (Real.exp_pos _))) (deriv_depth_pos hR)

theorem contDiff_profile : ContDiff ℝ ∞ (profile : E × F → E × F) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hR : ContDiffAt ℝ ∞ (fun q : E × F => ‖q.1‖ ^ 2) p := (contDiff_fst.norm_sq ℝ).contDiffAt
  have hZ : ContDiffAt ℝ ∞ (fun q : E × F => ‖q.2‖ ^ 2) p := (contDiff_snd.norm_sq ℝ).contDiffAt
  have hT : ContDiffAt ℝ ∞ (fun q : E × F => profileTime (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) p :=
    (contDiffAt_profileTime (sq_nonneg ‖p.1‖)).comp (f := fun q : E × F => (‖q.1‖ ^ 2, ‖q.2‖ ^ 2))
      p (hR.prodMk hZ)
  have hF : 0 < coreSquare (‖p.1‖ ^ 2) := coreSquare_pos (sq_nonneg _)
  exact ((hT.neg.exp.mul (((contDiff_coreSquare.contDiffAt.comp p hR).sqrt hF.ne').inv
      (Real.sqrt_pos.2 hF).ne')).smul contDiffAt_fst).prodMk
    ((hT.exp.mul (((contDiffAt_const.add hZ).sqrt (by positivity)).inv
      (by positivity))).smul contDiffAt_snd)

theorem norm_profile (p : E × F) :
    ‖(profile p).1‖ = Real.exp (-profileTime (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) *
        √(‖p.1‖ ^ 2 / coreSquare (‖p.1‖ ^ 2)) ∧
      ‖(profile p).2‖ = Real.exp (profileTime (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) *
        √(‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) := by
  constructor
  · rw [Real.sqrt_div' _ (coreSquare_pos (sq_nonneg _)).le, Real.sqrt_sq (norm_nonneg _)]
    simp only [profile, norm_smul, norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
    ring
  · rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (norm_nonneg _)]
    simp only [profile, norm_smul, norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
    ring

/-- The product of the norms of a profile point. -/
theorem norm_mul_norm_profile (p : E × F) :
    ‖(profile p).1‖ * ‖(profile p).2‖ =
      √(‖p.1‖ ^ 2 / coreSquare (‖p.1‖ ^ 2)) * √(‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) := by
  rw [(norm_profile p).1, (norm_profile p).2, mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

theorem norm_mul_norm_profile_lt_one (p : E × F) : ‖(profile p).1‖ * ‖(profile p).2‖ < 1 := by
  rw [norm_mul_norm_profile]
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2
    (div_coreSquare_le_one (sq_nonneg _)))).trans_lt ?_
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith

/-- Off the core the profile is off the cocore. -/
theorem profile_fst_eq_zero_iff {p : E × F} : (profile p).1 = 0 ↔ p.1 = 0 := by
  simp [profile, (Real.sqrt_pos.2 (coreSquare_pos (sq_nonneg ‖p.1‖))).ne']

theorem injective_profile : Function.Injective (profile : E × F → E × F) := by
  suffices key : ∀ p q : E × F, profile p = profile q → ‖p.1‖ ^ 2 ≤ ‖q.1‖ ^ 2 →
      ‖p.1‖ ^ 2 = ‖q.1‖ ^ 2 ∧ ‖p.2‖ ^ 2 = ‖q.2‖ ^ 2 by
    intro p q h
    obtain ⟨hR, hZ⟩ : ‖p.1‖ ^ 2 = ‖q.1‖ ^ 2 ∧ ‖p.2‖ ^ 2 = ‖q.2‖ ^ 2 := by
      rcases le_total (‖p.1‖ ^ 2) (‖q.1‖ ^ 2) with hle | hle
      · exact key p q h hle
      · exact (key q p h.symm hle).imp Eq.symm Eq.symm
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [profile, hR, hZ] at h1 h2
    exact Prod.ext (smul_right_injective E (mul_pos (Real.exp_pos _) (inv_pos.2
        (Real.sqrt_pos.2 (coreSquare_pos (sq_nonneg _))))).ne' h1)
      (smul_right_injective F (mul_pos (Real.exp_pos _) (inv_pos.2
        (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖q.2‖ ^ 2)))).ne' h2)
  intro p q h hle
  have hm := norm_mul_norm_profile p
  rw [h, norm_mul_norm_profile] at hm
  obtain ⟨hp1, hp2⟩ := norm_profile p
  obtain ⟨hq1, hq2⟩ := norm_profile q
  rw [h] at hp1 hp2
  set R := ‖p.1‖ ^ 2 with hRdef
  set R' := ‖q.1‖ ^ 2 with hR'def
  set Z := ‖p.2‖ ^ 2 with hZdef
  set Z' := ‖q.2‖ ^ 2 with hZ'def
  have hR : 0 ≤ R := sq_nonneg _
  have hZ : 0 ≤ Z := sq_nonneg _
  have hZ' : 0 ≤ Z' := sq_nonneg _
  -- the position in the cocore is monotone in `Z`
  have hw : ∀ {a b : ℝ}, 0 ≤ a → a < b → √(a / (1 + a)) < √(b / (1 + b)) := fun {a b} ha hab =>
    Real.sqrt_lt_sqrt (by positivity) (by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  have hν : √(R / coreSquare R) ≤ √(R' / coreSquare R') :=
    Real.sqrt_le_sqrt (monotoneOn_div_coreSquare hR (hR.trans hle) hle)
  rcases eq_or_lt_of_le hR with hR0 | hR0
  · have hq : q.1 = 0 := profile_fst_eq_zero_iff.1 (h ▸ profile_fst_eq_zero_iff.2
      (norm_eq_zero.1 (sq_eq_zero_iff.1 hR0.symm)))
    have hR'0 : R' = 0 := by simp [hR'def, hq]
    refine ⟨hR0.symm.trans hR'0.symm, ?_⟩
    rw [← hR0, hq2, hR'0] at hp2
    rcases lt_trichotomy Z Z' with hlt | heq | hlt
    · exact absurd hp2.symm (mul_lt_mul' (Real.exp_le_exp.2 (profileTime_le_profileTime hlt.le))
        (hw hZ hlt) (Real.sqrt_nonneg _) (Real.exp_pos _)).ne
    · exact heq
    · exact absurd hp2 (mul_lt_mul' (Real.exp_le_exp.2 (profileTime_le_profileTime hlt.le))
        (hw hZ' hlt) (Real.sqrt_nonneg _) (Real.exp_pos _)).ne
  have hνpos : 0 < √(R / coreSquare R) := Real.sqrt_pos.2 (div_pos hR0 (coreSquare_pos hR))
  have hRR : R = R' := by
    by_contra hne
    have hlt : R < R' := hle.lt_of_ne hne
    have hZZ : Z' ≤ Z := by
      by_contra hn
      nlinarith [hw hZ (not_le.1 hn), Real.sqrt_nonneg (Z / (1 + Z))]
    have ht : profileTime R' Z' < profileTime R Z :=
      (profileTime_lt_profileTime hR hZ' hlt).trans_le (profileTime_le_profileTime hZZ)
    exact absurd (hq1.symm.trans hp1) (mul_lt_mul (Real.exp_lt_exp.2 (neg_lt_neg ht)) hν
      hνpos (Real.exp_pos _).le).ne'
  refine ⟨hRR, ?_⟩
  rw [← hRR] at hm
  have hww := mul_left_cancel₀ hνpos.ne' hm
  rcases lt_trichotomy Z Z' with hlt | heq | hlt
  · exact absurd hww (hw hZ hlt).ne'
  · exact heq
  · exact absurd hww (hw hZ' hlt).ne

/-- The derivative of the time along a curve of squared radii. -/
theorem hasDerivAt_profileTime {u v : ℝ → ℝ} {u' v' : ℝ} {s : ℝ} (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) (hu0 : 0 ≤ u s) :
    HasDerivAt (fun x => profileTime (u x) (v x))
      (u' * deriv (fun x => profileTime x (v s)) (u s) + v' * deriv (profileTime (u s)) (v s))
      s := by
  have hd := ((contDiffAt_profileTime (Z := v s) hu0).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fun q : ℝ × ℝ => profileTime q.1 q.2) (u s, v s)
  have e1 : L (1, 0) = deriv (fun x => profileTime x (v s)) (u s) :=
    ((HasFDerivAt.comp_hasDerivAt_of_eq (u s) hd
      (HasDerivAt.prodMk (hasDerivAt_id (u s)) (hasDerivAt_const (u s) (v s))) rfl).deriv).symm
  have e2 : L (0, 1) = deriv (profileTime (u s)) (v s) :=
    ((HasFDerivAt.comp_hasDerivAt_of_eq (v s) hd
      (HasDerivAt.prodMk (hasDerivAt_const (v s) (u s)) (hasDerivAt_id (v s))) rfl).deriv).symm
  refine (HasFDerivAt.comp_hasDerivAt_of_eq s hd (HasDerivAt.prodMk hu hv) rfl).congr_deriv ?_
  rw [show ((u', v') : ℝ × ℝ) = u' • (1, 0) + v' • (0, 1) by simp, map_add, map_smul,
    map_smul, e1, e2]
  rfl

/-- The derivative of the factor of the core coordinate along a curve. -/
theorem hasDerivAt_coreFactor {T u : ℝ → ℝ} {T' u' s : ℝ} (hT : HasDerivAt T T' s)
    (hu : HasDerivAt u u' s) (hu0 : 0 ≤ u s) :
    HasDerivAt (fun x => Real.exp (-T x) * (√(coreSquare (u x)))⁻¹)
      (Real.exp (-T s) * (√(coreSquare (u s)))⁻¹ *
        (-T' - deriv coreSquare (u s) * u' / (2 * coreSquare (u s)))) s := by
  have hF : HasDerivAt (fun x => coreSquare (u x)) (deriv coreSquare (u s) * u') s :=
    ((contDiff_coreSquare.differentiable (by simp) _).hasDerivAt).comp s hu
  have hF0 := coreSquare_pos hu0
  refine (hT.neg.exp.mul ((hF.sqrt hF0.ne').inv (Real.sqrt_pos.2 hF0).ne')).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.inv_apply]
  field_simp
  rw [Real.sq_sqrt hF0.le]
  ring

/-- The derivative of the factor of the cocore coordinate along a curve. -/
theorem hasDerivAt_cocoreFactor {T v : ℝ → ℝ} {T' v' s : ℝ} (hT : HasDerivAt T T' s)
    (hv : HasDerivAt v v' s) (hv0 : 0 ≤ v s) :
    HasDerivAt (fun x => Real.exp (T x) * (√(1 + v x))⁻¹)
      (Real.exp (T s) * (√(1 + v s))⁻¹ * (T' - v' / (2 * (1 + v s)))) s := by
  have h1 : (0 : ℝ) < 1 + v s := by linarith
  refine (hT.exp.mul (((hv.const_add 1).sqrt h1.ne').inv (Real.sqrt_pos.2 h1).ne')).congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp
  rw [Real.sq_sqrt h1.le]
  ring

/-- A radial variation which the profile does not see vanishes. -/
theorem radial_kernel {R Z F₀ F₁ tR tZ c₁ c₂ T' : ℝ} (hR : 0 ≤ R) (hZ : 0 ≤ Z) (hF : 0 < F₀)
    (hRF : R * F₁ ≤ F₀) (htR : tR < 0) (htZ : 0 ≤ tZ)
    (hT : T' = 2 * c₁ * R * tR + 2 * c₂ * Z * tZ)
    (h₁ : c₁ = T' + F₁ * (2 * c₁ * R) / (2 * F₀))
    (h₂ : c₂ = -T' + 2 * c₂ * Z / (2 * (1 + Z))) :
    c₂ = 0 ∧ (R = 0 ∨ c₁ = 0) := by
  have hA : 0 ≤ F₀ - R * F₁ := sub_nonneg.2 hRF
  have hcA : c₁ * (F₀ - R * F₁) = T' * F₀ := by
    field_simp at h₁
    linear_combination h₁
  have hcB : c₂ = -(T' * (1 + Z)) := by
    field_simp at h₂
    linear_combination h₂
  have hTT : T' * (1 + 2 * Z * (1 + Z) * tZ) = 2 * R * tR * c₁ := by
    rw [hcB] at hT
    linear_combination hT
  have hpos : 0 < 1 + 2 * Z * (1 + Z) * tZ := by positivity
  rcases eq_or_lt_of_le hR with hR0 | hR0
  · rw [← hR0] at hTT
    have : T' = 0 := (mul_eq_zero.1 (by linarith :
      T' * (1 + 2 * Z * (1 + Z) * tZ) = 0)).resolve_right hpos.ne'
    exact ⟨by simp [hcB, this], .inl hR0.symm⟩
  have h3 : c₁ * ((F₀ - R * F₁) * (1 + 2 * Z * (1 + Z) * tZ) - 2 * R * tR * F₀) = 0 := by
    linear_combination (1 + 2 * Z * (1 + Z) * tZ) * hcA + F₀ * hTT
  have hc : c₁ = 0 := (mul_eq_zero.1 h3).resolve_right (ne_of_gt (by
    nlinarith [mul_nonneg hA hpos.le, mul_pos (mul_pos hR0 hF) (neg_pos.2 htR)]))
  have : T' = 0 := by
    rw [hc, zero_mul] at hcA
    exact (mul_eq_zero.1 hcA.symm).resolve_right hF.ne'
  exact ⟨by simp [hcB, this], .inr hc⟩

theorem injective_fderiv_profile (p : E × F) :
    Function.Injective (fderiv ℝ profile p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, z⟩ := p
  obtain ⟨da, dz⟩ := v
  have hline : HasDerivAt (fun s : ℝ => ((a, z) : E × F) + s • (da, dz)) (da, dz) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((da, dz) : E × F)).const_add (a, z)
  have hcomp : HasDerivAt (fun s : ℝ => profile (((a, z) : E × F) + s • (da, dz)))
      (0 : E × F) 0 := by
    rw [← hv]
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0
      ((contDiff_profile.differentiable (by simp) _).hasFDerivAt) hline (by simp)
  have hA : HasDerivAt (fun s : ℝ => a + s • da) da 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const da).const_add a
  have hB : HasDerivAt (fun s : ℝ => z + s • dz) dz 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z
  have hR : HasDerivAt (fun s : ℝ => ‖a + s • da‖ ^ 2) (2 * inner ℝ a da) 0 := by
    simpa using hA.norm_sq
  have hZ : HasDerivAt (fun s : ℝ => ‖z + s • dz‖ ^ 2) (2 * inner ℝ z dz) 0 := by
    simpa using hB.norm_sq
  have hT := hasDerivAt_profileTime hR hZ (sq_nonneg _)
  have hk := (hasDerivAt_coreFactor hT hR (sq_nonneg _)).smul hA
  have hl := (hasDerivAt_cocoreFactor hT hZ (sq_nonneg _)).smul hB
  have e := hcomp.unique (HasDerivAt.prodMk hk hl)
  simp only [zero_smul, add_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
  obtain ⟨ea, ez⟩ := e
  set R := ‖a‖ ^ 2
  set Z := ‖z‖ ^ 2
  set R₁ := 2 * inner ℝ a da
  set Z₁ := 2 * inner ℝ z dz
  set tR := deriv (fun x => profileTime x Z) R
  set tZ := deriv (profileTime R) Z
  set T' := R₁ * tR + Z₁ * tZ
  set k := Real.exp (-profileTime R Z) * (√(coreSquare R))⁻¹
  set l := Real.exp (profileTime R Z) * (√(1 + Z))⁻¹
  have hkp : 0 < k := mul_pos (Real.exp_pos _)
    (inv_pos.2 (Real.sqrt_pos.2 (coreSquare_pos (sq_nonneg _))))
  have hlp : 0 < l := by positivity
  set c₁ := T' + deriv coreSquare R * R₁ / (2 * coreSquare R) with hc₁
  set c₂ := -T' + Z₁ / (2 * (1 + Z)) with hc₂
  have ha : da = c₁ • a := by
    have h0 : k • (da - c₁ • a) = 0 := by refine Eq.trans ?_ ea.symm; rw [hc₁]; module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hkp.ne')
  have hz : dz = c₂ • z := by
    have h0 : l • (dz - c₂ • z) = 0 := by refine Eq.trans ?_ ez.symm; rw [hc₂]; module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hlp.ne')
  have hR1 : R₁ = 2 * c₁ * R := by
    simp only [R₁, R, ha, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hZ1 : Z₁ = 2 * c₂ * Z := by
    simp only [Z₁, Z, hz, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  obtain ⟨htR, htZ⟩ := deriv_profileTime (sq_nonneg ‖a‖) (sq_nonneg ‖z‖)
  obtain ⟨h2, h1⟩ := radial_kernel (T' := T') (c₁ := c₁) (c₂ := c₂) (sq_nonneg ‖a‖)
    (sq_nonneg ‖z‖) (coreSquare_pos (sq_nonneg ‖a‖)) (mul_deriv_coreSquare_le (sq_nonneg ‖a‖))
    htR htZ (by simp only [T', hR1, hZ1, R, Z]; rfl) (by rw [← hR1]) (by rw [← hZ1])
  refine Prod.ext ?_ (by simp [hz, h2])
  rcases h1 with h1 | h1
  · simp [ha, norm_eq_zero.1 (sq_eq_zero_iff.1 h1)]
  · simp [ha, h1]

/-- At the outer radii the profile is the orbit of a point of the tube, at the depth of the
collar. -/
theorem profile_of_one_le {a : E} (h : 1 ≤ ‖a‖) (z : F) :
    profile (a, z) =
      (Real.exp (-handleTime (cocoreWeight z) (-Real.log (Link.collarRadius ‖a‖))) •
          ‖a‖⁻¹ • a,
        Real.exp (handleTime (cocoreWeight z) (-Real.log (Link.collarRadius ‖a‖))) •
          (√(1 + ‖z‖ ^ 2))⁻¹ • z) := by
  simp [profile, profileTime, cocoreWeight, depth_sq h, coreSquare_of_one_le (one_le_pow₀ h),
    Real.sqrt_sq (norm_nonneg a), smul_smul]

/-- The inner points are past the exit time of their orbit. -/
theorem norm_profile_fst_le {p : E × F} (h : ‖p.1‖ ≤ 1) :
    ‖(profile p).1‖ ≤ expNegInvGlue (1 - (‖(profile p).1‖ * ‖(profile p).2‖) ^ 2) := by
  have hR : ‖p.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have hν := div_coreSquare_le_one (sq_nonneg ‖p.1‖)
  have hν0 : 0 ≤ ‖p.1‖ ^ 2 / coreSquare (‖p.1‖ ^ 2) :=
    div_nonneg (sq_nonneg _) (coreSquare_pos (sq_nonneg _)).le
  calc ‖(profile p).1‖ ≤ Real.exp (-profileTime (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) := by
        rw [(norm_profile p).1]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.sqrt_le_one.2 hν)
    _ ≤ Real.exp (-(1 + ‖p.2‖ ^ 2)) := by
        rw [profileTime_of_le_one (sq_nonneg _) hR]
        exact Real.exp_le_exp.2 (by linarith [depth_nonpos (sq_nonneg ‖p.1‖) hR])
    _ = expNegInvGlue (1 - ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) :=
        (expNegInvGlue_foot _ (sq_nonneg _)).symm
    _ ≤ _ := by
        refine expNegInvGlue.monotone (sub_le_sub_left ?_ _)
        rw [norm_mul_norm_profile, mul_pow, Real.sq_sqrt hν0, Real.sq_sqrt (by positivity)]
        exact mul_le_of_le_one_left (by positivity) hν

/-- Every point past the exit time is the profile of an inner point. -/
theorem exists_profile_eq {x : E} {y : F} (h1 : ‖x‖ * ‖y‖ < 1)
    (h : ‖x‖ ≤ expNegInvGlue (1 - (‖x‖ * ‖y‖) ^ 2)) :
    ∃ p : E × F, ‖p.1‖ ≤ 1 ∧ profile p = (x, y) := by
  set X := ‖x‖
  set Y := ‖y‖
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  suffices hs : ∃ R Z : ℝ, 0 ≤ R ∧ R ≤ 1 ∧ 0 ≤ Z ∧
      Real.exp (-profileTime R Z) * √(R / coreSquare R) = X ∧
      Real.exp (profileTime R Z) * √(Z / (1 + Z)) = Y by
    obtain ⟨R, Z, hR, hR1, hZ, eX, eY⟩ := hs
    have hcs := coreSquare_pos hR
    have hnR : ‖(√R / X) • x‖ ^ 2 = R := by
      rcases eq_or_lt_of_le hX with h0 | h0
      · rw [← h0] at eX
        have hz := (mul_eq_zero.1 eX).resolve_left (Real.exp_pos _).ne'
        rw [Real.sqrt_eq_zero (div_nonneg hR hcs.le), div_eq_zero_iff] at hz
        simp [hz.resolve_right hcs.ne']
      · rw [norm_smul, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg h0.le, div_mul_cancel₀ _ h0.ne', Real.sq_sqrt hR]
    have hnZ : ‖(√Z / Y) • y‖ ^ 2 = Z := by
      rcases eq_or_lt_of_le hY with h0 | h0
      · rw [← h0] at eY
        have hz := (mul_eq_zero.1 eY).resolve_left (Real.exp_pos _).ne'
        rw [Real.sqrt_eq_zero (by positivity), div_eq_zero_iff] at hz
        simp [hz.resolve_right (by positivity)]
      · rw [norm_smul, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg h0.le, div_mul_cancel₀ _ h0.ne', Real.sq_sqrt hZ]
    refine ⟨((√R / X) • x, (√Z / Y) • y), ?_, ?_⟩
    · refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [hnR]; exact hR1
    simp only [profile, hnR, hnZ, smul_smul, Prod.mk.injEq]
    constructor
    · rcases eq_or_lt_of_le hX with h0 | h0
      · simp [show x = 0 from norm_eq_zero.1 h0.symm]
      · rw [show Real.exp (-profileTime R Z) * (√(coreSquare R))⁻¹ * (√R / X) = 1 by
          rw [Real.sqrt_div' _ hcs.le] at eX; field_simp at eX ⊢; linarith, one_smul]
    · rcases eq_or_lt_of_le hY with h0 | h0
      · simp [show y = 0 from norm_eq_zero.1 h0.symm]
      · rw [show Real.exp (profileTime R Z) * (√(1 + Z))⁻¹ * (√Z / Y) = 1 by
          rw [Real.sqrt_div' _ (by positivity)] at eY; field_simp at eY ⊢; linarith, one_smul]
  have hcT : ∀ R Z, 0 ≤ R → ContinuousAt (fun q : ℝ × ℝ => profileTime q.1 q.2) (R, Z) :=
    fun R Z hR => (contDiffAt_profileTime hR).continuousAt
  have hνc : ContinuousOn (fun R => R / coreSquare R) (Icc 0 1) :=
    continuousOn_id.div contDiff_coreSquare.continuous.continuousOn
      fun R hR => (coreSquare_pos hR.1).ne'
  have hν1 : (1 : ℝ) / coreSquare 1 = 1 := by simp [coreSquare_of_one_le le_rfl]
  rcases eq_or_lt_of_le hX with hX0 | hX0
  · -- the cocore
    set G := fun Z : ℝ => Real.exp (profileTime 0 Z) * √(Z / (1 + Z)) with hG
    set Z₁ := max 1 (2 * Y) with hZ₁
    have hGc : ContinuousOn G (Icc 0 Z₁) := fun Z hZ => by
      refine ContinuousAt.continuousWithinAt ((Real.continuous_exp.continuousAt.comp
        ((hcT 0 Z le_rfl).comp_of_eq (f := fun Z : ℝ => ((0 : ℝ), Z)) (by fun_prop) rfl)).mul ?_)
      exact (continuousAt_id.div (continuousAt_const.add continuousAt_id)
        (show (1 : ℝ) + Z ≠ 0 by linarith [hZ.1])).sqrt
    have hbig : Y ≤ G Z₁ := by
      have h1 : (1 : ℝ) ≤ Z₁ := le_max_left _ _
      have hw : (1 : ℝ) / 2 ≤ √(Z₁ / (1 + Z₁)) := Real.le_sqrt_of_sq_le (by
        rw [le_div_iff₀ (by linarith)]; linarith)
      have he : 2 * Y ≤ Real.exp (profileTime 0 Z₁) := by
        rw [profileTime_of_le_one le_rfl zero_le_one]
        linarith [Real.add_one_le_exp (1 + Z₁ - depth 0), le_max_right 1 (2 * Y),
          depth_nonpos le_rfl zero_le_one]
      calc Y = 2 * Y * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul he hw (by norm_num) (Real.exp_pos _).le
    obtain ⟨Z, hZ, hGZ⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_left _ _)) hGc
      (show Y ∈ Icc (G 0) (G Z₁) from ⟨by simpa [hG] using hY, hbig⟩)
    exact ⟨0, Z, le_rfl, zero_le_one, hZ.1, by simp [← hX0], hGZ⟩
  set m := X * Y with hm
  have hm0 : 0 ≤ m := mul_nonneg hX hY
  have hm2 : m ^ 2 < 1 := pow_lt_one₀ hm0 h1 two_ne_zero
  rcases eq_or_lt_of_le hm0 with hm00 | hm00
  · -- the core
    have hY0 : Y = 0 := (mul_eq_zero.1 hm00.symm).resolve_left hX0.ne'
    set G := fun R : ℝ => Real.exp (-profileTime R 0) * √(R / coreSquare R) with hG
    have hGc : ContinuousOn G (Icc 0 1) := fun R hR =>
      (ContinuousAt.continuousWithinAt (Real.continuous_exp.continuousAt.comp
        ((hcT R 0 hR.1).comp_of_eq (f := fun R : ℝ => (R, (0 : ℝ))) (by fun_prop) rfl).neg)).mul
        (hνc R hR).sqrt
    obtain ⟨R, hR, hGR⟩ := intermediate_value_Icc zero_le_one hGc
      (show X ∈ Icc (G 0) (G 1) from ⟨by simpa [hG] using hX, by
        rw [← hm00, zero_pow two_ne_zero, sub_zero, expNegInvGlue, if_neg one_pos.not_ge,
          inv_one] at h
        simpa [hG, hν1, profileTime_of_le_one zero_le_one le_rfl, depth_one] using h⟩)
    exact ⟨R, 0, hR.1, hR.2, le_rfl, hGR, by simp [hY0]⟩
  -- the height of the orbit of product `m` at squared radius `R`
  set H := fun R : ℝ => Real.exp (-profileTime R (m ^ 2 / (R / coreSquare R - m ^ 2))) *
    √(R / coreSquare R) with hH
  have htop : X ≤ H 1 := by
    rw [hH]
    simp only [hν1, Real.sqrt_one, mul_one, profileTime_of_le_one zero_le_one le_rfl, depth_one,
      sub_zero]
    refine h.trans (le_of_eq ?_)
    rw [← expNegInvGlue_foot _ (div_nonneg (sq_nonneg m) (by linarith))]
    congr 1
    have : (1 : ℝ) - m ^ 2 ≠ 0 := by linarith
    field_simp
    ring
  set K := max 1 (-Real.log X)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  have hmm : 0 < m ^ 2 := pow_pos hm00 2
  set δ := min (1 - m ^ 2) (m ^ 2 / K)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hmm hK)
  have hδ1 : m ^ 2 + δ ≤ 1 := by linarith [min_le_left (1 - m ^ 2) (m ^ 2 / K)]
  obtain ⟨R₀, hR₀, hνR₀⟩ := intermediate_value_Icc zero_le_one hνc
    (show m ^ 2 + δ ∈ Icc (0 / coreSquare 0) (1 / coreSquare 1) from
      ⟨by rw [zero_div]; linarith, by rw [hν1]; exact hδ1⟩)
  simp only at hνR₀
  have hge : ∀ R ∈ Icc R₀ 1, m ^ 2 + δ ≤ R / coreSquare R := fun R hR =>
    hνR₀.symm.le.trans (monotoneOn_div_coreSquare hR₀.1 (hR₀.1.trans hR.1) hR.1)
  have hHc : ContinuousOn H (Icc R₀ 1) := fun R hR => by
    have hc : ContinuousWithinAt (fun R => R / coreSquare R) (Icc R₀ 1) R :=
      (hνc.mono (Icc_subset_Icc_left hR₀.1)) R hR
    exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (((hcT R _ (hR₀.1.trans hR.1)).comp_continuousWithinAt_of_eq
        (f := fun R => (R, m ^ 2 / (R / coreSquare R - m ^ 2)))
        (continuousWithinAt_id.prodMk (continuousWithinAt_const.div
          (hc.sub continuousWithinAt_const)
          (sub_pos.2 ((lt_add_of_pos_right _ hδ).trans_le (hge R hR))).ne')) rfl).neg)).mul hc.sqrt
  have hlow : H R₀ ≤ X := by
    have hd := depth_nonpos hR₀.1 hR₀.2
    have hKm : K ≤ m ^ 2 / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      exact (le_div_iff₀ hK).1 (min_le_right _ _)
    calc H R₀ ≤ Real.exp (-(m ^ 2 / δ)) := by
          simp only [hH, hνR₀, add_sub_cancel_left, profileTime_of_le_one hR₀.1 hR₀.2]
          refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.sqrt_le_one.2 hδ1)).trans
            (Real.exp_le_exp.2 (by linarith))
      _ ≤ Real.exp (Real.log X) :=
          Real.exp_le_exp.2 (by linarith [le_max_right 1 (-Real.log X)])
      _ = X := Real.exp_log hX0
  obtain ⟨R, hR, hHR⟩ := intermediate_value_Icc hR₀.2 hHc ⟨hlow, htop⟩
  set ν := R / coreSquare R
  have hνm : 0 < ν - m ^ 2 := by linarith [hge R hR]
  refine ⟨R, m ^ 2 / (ν - m ^ 2), hR₀.1.trans hR.1, hR.2, div_nonneg hmm.le hνm.le, hHR, ?_⟩
  have hν' : ν ≠ 0 := by linarith [hge R hR]
  have hw : m ^ 2 / (ν - m ^ 2) / (1 + m ^ 2 / (ν - m ^ 2)) = m ^ 2 / ν := by
    field_simp
    ring
  rw [hw, Real.sqrt_div (sq_nonneg m), Real.sqrt_sq hm0]
  have hν0 : 0 < √ν := Real.sqrt_pos.2 (by linarith)
  have hE : Real.exp (profileTime R (m ^ 2 / (ν - m ^ 2))) = √ν / X := by
    simp only [hH] at hHR
    rw [Real.exp_neg] at hHR
    rw [eq_div_iff hX0.ne', ← hHR]
    simp only [ν]
    field_simp
  rw [hE, hm]
  field_simp


end Canon.FlowHandle

end
