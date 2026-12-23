/-
Functions whose value and first two derivatives at a point are bounded.
-/
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Value and first two derivatives

We bound the value of a function and its first two derivatives at a point by one number, and see how
this number changes under sums, products, inverses and the arctangent.

## Main definition

* `SeibergWitten.HeegaardPlug.JetLE`: the three numbers are at most `b`.
-/

open Filter Set Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ} {x : E} {a b c : ℝ}

/-- The value of the smooth function `F` at `x`, and its first two derivatives there, are at most
`b`. -/
structure JetLE (b : ℝ) (F : E → ℝ) (x : E) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ F x
  abs_le : |F x| ≤ b
  norm_fderiv_le : ‖fderiv ℝ F x‖ ≤ b
  norm_fderiv_fderiv_le : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ b

/-- Smooth functions are differentiable near the point. -/
private theorem eventually_differentiableAt (h : ContDiffAt ℝ ∞ F x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
  ((h.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono
    fun _ hy => hy.differentiableAt one_ne_zero

/-- The derivative of a smooth function is differentiable. -/
private theorem differentiableAt_fderiv (h : ContDiffAt ℝ ∞ F x) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  (h.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero

namespace JetLE

/-- The bound is not negative. -/
theorem nonneg (h : JetLE b F x) : 0 ≤ b := (abs_nonneg _).trans h.abs_le

/-- A larger bound. -/
theorem mono (h : JetLE b F x) (hbc : b ≤ c) : JetLE c F x :=
  ⟨h.1, h.2.trans hbc, h.3.trans hbc, h.4.trans hbc⟩

/-- The bound depends on the function near the point only. -/
theorem congr (h : JetLE b F x) (hG : G =ᶠ[𝓝 x] F) : JetLE b G x := by
  refine ⟨h.1.congr_of_eventuallyEq hG, ?_, ?_, ?_⟩
  · rw [hG.eq_of_nhds]
    exact h.2
  · rw [hG.fderiv_eq]
    exact h.3
  · rw [hG.fderiv.fderiv_eq]
    exact h.4

/-- Constant functions. -/
theorem const (c : ℝ) : JetLE |c| (fun _ => c) x := by
  refine ⟨contDiffAt_const, le_rfl, ?_, ?_⟩
  · rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
    exact abs_nonneg c
  · rw [fderiv_fun_const, Pi.zero_def, fderiv_fun_const, Pi.zero_apply, norm_zero]
    exact abs_nonneg c

/-- Sums. -/
theorem add (hF : JetLE a F x) (hG : JetLE b G x) : JetLE (a + b) (fun y => F y + G y) x := by
  have h1 : fderiv ℝ (fun y => F y + G y) =ᶠ[𝓝 x] fun y => fderiv ℝ F y + fderiv ℝ G y := by
    filter_upwards [eventually_differentiableAt hF.1, eventually_differentiableAt hG.1] with y h1 h2
    exact fderiv_fun_add h1 h2
  refine ⟨ContDiffAt.add hF.1 hG.1, (abs_add_le _ _).trans (add_le_add hF.2 hG.2), ?_, ?_⟩
  · rw [h1.eq_of_nhds]
    exact norm_add_le_of_le hF.3 hG.3
  · rw [h1.fderiv_eq, fderiv_fun_add (differentiableAt_fderiv hF.1) (differentiableAt_fderiv hG.1)]
    exact norm_add_le_of_le hF.4 hG.4

/-- Products. -/
theorem mul (hF : JetLE a F x) (hG : JetLE b G x) : JetLE (4 * (a * b)) (fun y => F y * G y) x := by
  have h0 : 0 ≤ a * b := mul_nonneg hF.nonneg hG.nonneg
  have h1 : fderiv ℝ (fun y => F y * G y) =ᶠ[𝓝 x] F • fderiv ℝ G + G • fderiv ℝ F := by
    filter_upwards [eventually_differentiableAt hF.1, eventually_differentiableAt hG.1] with y h1 h2
    exact fderiv_fun_mul h1 h2
  have h2 : |F x| * ‖fderiv ℝ G x‖ ≤ a * b := by gcongr; exacts [hF.nonneg, hF.2, hG.3]
  have h3 : |G x| * ‖fderiv ℝ F x‖ ≤ a * b := by
    rw [mul_comm]
    gcongr
    exacts [hF.nonneg, hF.3, hG.2]
  refine ⟨ContDiffAt.mul hF.1 hG.1, ?_, ?_, ?_⟩
  · rw [abs_mul]
    have h4 : |F x| * |G x| ≤ a * b := by gcongr; exacts [hF.nonneg, hF.2, hG.2]
    linarith
  · rw [h1.eq_of_nhds]
    refine (norm_add_le _ _).trans ?_
    rw [Pi.smul_apply', Pi.smul_apply', norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  · have h4 := ((eventually_differentiableAt hF.1).self_of_nhds.hasFDerivAt.smul
      (differentiableAt_fderiv hG.1).hasFDerivAt).add
        ((eventually_differentiableAt hG.1).self_of_nhds.hasFDerivAt.smul
          (differentiableAt_fderiv hF.1).hasFDerivAt)
    rw [h1.fderiv_eq, h4.fderiv]
    have h5 : ‖F x • fderiv ℝ (fderiv ℝ G) x‖ ≤ a * b := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exacts [hF.nonneg, hF.2, hG.4]
    have h6 : ‖G x • fderiv ℝ (fderiv ℝ F) x‖ ≤ a * b := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      gcongr
      exacts [hF.nonneg, hF.4, hG.2]
    have h7 : ‖(fderiv ℝ F x).smulRight (fderiv ℝ G x)‖ ≤ a * b := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      gcongr
      exacts [hF.nonneg, hF.3, hG.3]
    have h8 : ‖(fderiv ℝ G x).smulRight (fderiv ℝ F x)‖ ≤ a * b := by
      rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
      gcongr
      exacts [hF.nonneg, hF.3, hG.3]
    refine (norm_add_le_of_le (norm_add_le_of_le h5 h7) (norm_add_le_of_le h6 h8)).trans ?_
    linarith

/-- Negatives. -/
theorem neg (h : JetLE b F x) : JetLE b (fun y => -F y) x := by
  refine ⟨ContDiffAt.neg h.1, by rw [abs_neg]; exact h.2, ?_, ?_⟩
  · rw [fderiv_fun_neg, norm_neg]
    exact h.3
  · rw [show fderiv ℝ (fun y => -F y) = fun y => -fderiv ℝ F y from
      funext fun y => fderiv_fun_neg, fderiv_fun_neg, norm_neg]
    exact h.4

/-- The first derivative. -/
theorem abs_fderiv_le (h : JetLE b F x) {v : E} {n : ℝ} (hv : ‖v‖ ≤ n) :
    |fderiv ℝ F x v| ≤ b * n :=
  ((fderiv ℝ F x).le_opNorm v).trans (mul_le_mul h.3 hv (norm_nonneg v) h.nonneg)

/-- The second derivative. -/
theorem abs_fderiv_fderiv_le (h : JetLE b F x) {u v : E} {n : ℝ} (hv : ‖v‖ ≤ n) (hu : ‖u‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ F) x v u| ≤ b * n := by
  refine ((fderiv ℝ (fderiv ℝ F) x v).le_opNorm u).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_)
  exact ((fderiv ℝ (fderiv ℝ F) x).le_opNorm v).trans (mul_le_mul h.4 hv (norm_nonneg v) h.nonneg)

/-- Functions of functions. -/
theorem comp_of_le {g : ℝ → ℝ} (hF : ContDiffAt ℝ ∞ F x) (hb : ‖fderiv ℝ F x‖ ≤ b)
    (ha : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ a) (hg : ContDiffAt ℝ ∞ g (F x)) (h0 : |g (F x)| ≤ c)
    (h1 : |deriv g (F x)| * b ≤ c)
    (h2 : |deriv g (F x)| * a + |deriv (deriv g) (F x)| * (b * b) ≤ c) :
    JetLE c (fun y => g (F y)) x := by
  have h4 : fderiv ℝ (fun y => g (F y)) =ᶠ[𝓝 x] (fun y => deriv g (F y)) • fderiv ℝ F := by
    filter_upwards [eventually_differentiableAt hF,
      hF.continuousAt.eventually (eventually_differentiableAt hg)] with y h4 h5
    exact (h5.hasDerivAt.comp_hasFDerivAt y h4.hasFDerivAt).fderiv
  have h5 : DifferentiableAt ℝ (deriv g) (F x) := by
    have h6 : ContDiffAt ℝ 1 (fun z => fderiv ℝ g z 1) (F x) :=
      (hg.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiffAt_const
    exact h6.differentiableAt one_ne_zero
  have h6 := (h5.hasDerivAt.comp_hasFDerivAt x (hF.differentiableAt (by simp)).hasFDerivAt).smul
    (differentiableAt_fderiv hF).hasFDerivAt
  refine ⟨hg.comp x hF, h0, ?_, ?_⟩
  · rw [h4.eq_of_nhds, Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans h1
  · rw [h4.fderiv_eq, show (fun y => deriv g (F y)) = deriv g ∘ F from rfl, h6.fderiv]
    refine (norm_add_le_of_le ?_ ?_).trans h2
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
      gcongr
      exact (norm_nonneg _).trans hb

/-- Functions of the first variable. -/
theorem comp_fst {g : ℝ → ℝ} {y : ℝ × ℝ} (hg : ContDiffAt ℝ ∞ g y.1) (h0 : |g y.1| ≤ c)
    (h1 : |deriv g y.1| ≤ c) (h2 : |deriv (deriv g) y.1| ≤ c) :
    JetLE c (fun y : ℝ × ℝ => g y.1) y := by
  have h3 : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
    funext fun _ => fderiv_fst
  refine comp_of_le (b := 1) (a := 0) contDiffAt_fst ?_ ?_ hg h0 (by simpa using h1)
    (by simpa using h2)
  · rw [h3]
    exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  · rw [h3, fderiv_fun_const, Pi.zero_apply, norm_zero]

/-- Functions of the second variable. -/
theorem comp_snd {g : ℝ → ℝ} {y : ℝ × ℝ} (hg : ContDiffAt ℝ ∞ g y.2) (h0 : |g y.2| ≤ c)
    (h1 : |deriv g y.2| ≤ c) (h2 : |deriv (deriv g) y.2| ≤ c) :
    JetLE c (fun y : ℝ × ℝ => g y.2) y := by
  have h3 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun _ => fderiv_snd
  refine comp_of_le (b := 1) (a := 0) contDiffAt_snd ?_ ?_ hg h0 (by simpa using h1)
    (by simpa using h2)
  · rw [h3]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  · rw [h3, fderiv_fun_const, Pi.zero_apply, norm_zero]

/-- Inverses. -/
theorem inv (h : JetLE b F x) (hF : 1 / 2 ≤ F x) :
    JetLE (2 + 4 * b + 16 * b ^ 2) (fun y => (F y)⁻¹) x := by
  have h0 : 0 < F x := by linarith
  have h1 : (F x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 two_pos]; linarith
  have hb := h.nonneg
  have h2 : |deriv (fun x : ℝ => x⁻¹) (F x)| ≤ 4 := by
    rw [deriv_inv, abs_neg, abs_of_pos (inv_pos.2 (pow_pos h0 2)), ← inv_pow]
    nlinarith [inv_pos.2 h0]
  have h3 : |deriv (deriv fun x : ℝ => x⁻¹) (F x)| ≤ 16 := by
    rw [deriv_inv', (((hasDerivAt_pow 2 (F x)).fun_inv (pow_ne_zero 2 h0.ne')).fun_neg).deriv]
    rw [show -(-((2 : ℕ) * F x ^ (2 - 1)) / (F x ^ 2) ^ 2) = 2 * (F x)⁻¹ ^ 3 by
      push_cast
      field_simp, abs_of_pos (by positivity)]
    have h4 := pow_le_pow_left₀ (inv_pos.2 h0).le h1 3
    linarith
  refine comp_of_le h.1 h.3 h.4 (contDiffAt_id.inv h0.ne') ?_ ?_ ?_
  · rw [abs_of_pos (inv_pos.2 h0)]
    nlinarith
  · nlinarith
  · nlinarith [mul_nonneg hb hb]

/-- The arctangent. -/
theorem arctan (h : JetLE b F x) : JetLE (b + b ^ 2) (fun y => Real.arctan (F y)) x := by
  have hb := h.nonneg
  have h1 (x : ℝ) : 1 ≤ 1 + x ^ 2 := by nlinarith
  have h2 (x : ℝ) : |deriv Real.arctan x| ≤ 1 := by
    rw [Real.deriv_arctan, abs_of_pos (by have := h1 x; positivity)]
    exact div_le_one_of_le₀ (h1 x) (by linarith [h1 x])
  have h3 (x : ℝ) : |deriv (deriv Real.arctan) x| ≤ 1 := by
    have h4 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have h5 := h1 x
    rw [Real.deriv_arctan]
    simp only [one_div]
    have h6 : 0 < 1 + x ^ 2 := by linarith
    rw [(h4.fun_inv h6.ne').deriv, abs_div, abs_neg, abs_of_pos (pow_pos h6 2)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [_root_.abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  refine comp_of_le h.1 h.3 h.4 Real.contDiff_arctan.contDiffAt ?_ ?_ ?_
  · have h4 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.arctan) (C := 1)
      (fun x _ => Real.differentiable_arctan x) (fun x _ => h2 x) (mem_univ 0) (mem_univ (F x))
    rw [Real.arctan_zero, sub_zero, sub_zero, one_mul] at h4
    exact h4.trans (h.2.trans (by nlinarith))
  · nlinarith [h2 (F x)]
  · nlinarith [h2 (F x), h3 (F x), mul_nonneg hb hb]

end JetLE

end SeibergWitten.HeegaardPlug
