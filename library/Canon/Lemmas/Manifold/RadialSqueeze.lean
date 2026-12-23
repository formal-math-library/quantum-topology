/-
A space carried radially onto an open ball, fixing a smaller ball.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial squeezes

For `0 ≤ c < b` a real inner product space is carried onto its open ball of radius `b` by a
diffeomorphism that keeps every ray and fixes the closed ball of radius `c`.

## Main results

* `Manifold.exists_radialSqueeze`: the diffeomorphism and its inverse.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The factor by which the ball of radius `√u` is stretched at the square of radius `s`, the
ball of radius `√l` being fixed. -/
private def stretchFactor (l u s : ℝ) : ℝ :=
  1 + Real.smoothTransition (s - l) / (u - s)

/-- The square of the radius after the stretch. -/
private def stretchSquare (l u s : ℝ) : ℝ := s * stretchFactor l u s ^ 2

variable {l u : ℝ}

private theorem one_le_stretchFactor {s : ℝ} (hs : s < u) : 1 ≤ stretchFactor l u s :=
  le_add_of_nonneg_right (div_nonneg (Real.smoothTransition.nonneg _) (by linarith))

private theorem stretchFactor_of_le {s : ℝ} (hs : s ≤ l) : stretchFactor l u s = 1 := by
  simp [stretchFactor, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]

private theorem contDiffAt_stretchFactor {s : ℝ} (hs : s < u) :
    ContDiffAt ℝ ∞ (stretchFactor l u) s :=
  contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp s
    (contDiffAt_id.sub contDiffAt_const)).div (contDiffAt_const.sub contDiffAt_id)
      (sub_ne_zero.2 hs.ne'))

private theorem contDiffAt_stretchSquare {s : ℝ} (hs : s < u) :
    ContDiffAt ℝ ∞ (stretchSquare l u) s :=
  contDiffAt_id.mul ((contDiffAt_stretchFactor hs).pow 2)

private theorem deriv_stretchSquare_pos (hl : 0 ≤ l) {s : ℝ} (hs : s < u) :
    0 < deriv (stretchSquare l u) s := by
  have hst : HasDerivAt (fun t : ℝ => Real.smoothTransition (t - l))
      (deriv Real.smoothTransition (s - l)) s := by
    simpa [Function.comp_def] using ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) _).hasDerivAt.comp s ((hasDerivAt_id s).sub_const l)
  set e := (deriv Real.smoothTransition (s - l) * (u - s) -
    Real.smoothTransition (s - l) * -1) / (u - s) ^ 2 with he
  have hf : HasDerivAt (stretchFactor l u) e s :=
    ((hst.fun_div ((hasDerivAt_id s).const_sub u) (sub_ne_zero.2 hs.ne')).const_add 1)
  have hH : HasDerivAt (stretchSquare l u)
      (1 * stretchFactor l u s ^ 2 + s * (2 * stretchFactor l u s ^ 1 * e)) s :=
    (hasDerivAt_id s).mul (hf.pow 2)
  rw [hH.deriv]
  have hd : 0 ≤ deriv Real.smoothTransition (s - l) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h1 := one_le_stretchFactor (l := l) hs
  have he0 : 0 ≤ s * e := by
    rcases le_or_gt 0 s with h | h
    · refine mul_nonneg h (div_nonneg ?_ (sq_nonneg _))
      nlinarith [Real.smoothTransition.nonneg (s - l),
        mul_nonneg hd (show 0 ≤ u - s by linarith)]
    · have hz : deriv Real.smoothTransition (s - l) = 0 := by
        rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_, deriv_const]
        filter_upwards [Iio_mem_nhds (show s - l < 0 by linarith)] with t ht
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      simp [he, hz, Real.smoothTransition.zero_of_nonpos (show s - l ≤ 0 by linarith)]
  nlinarith [mul_nonneg he0 (zero_le_one.trans h1)]

private theorem strictMonoOn_stretchSquare (hl : 0 ≤ l) :
    StrictMonoOn (stretchSquare l u) (Iio u) :=
  strictMonoOn_of_deriv_pos (convex_Iio u)
    (fun _ hs => (contDiffAt_stretchSquare hs).continuousAt.continuousWithinAt) fun _ hs =>
      deriv_stretchSquare_pos hl (by rwa [interior_Iio] at hs)

private theorem surjOn_stretchSquare (hl : 0 ≤ l) (hlu : l < u) :
    SurjOn (stretchSquare l u) (Iio u) univ := by
  intro y _
  rcases le_or_gt y l with hy | hy
  · exact ⟨y, hy.trans_lt hlu, by simp [stretchSquare, stretchFactor_of_le hy]⟩
  set m := Real.smoothTransition ((u - l) / 2)
  have hm : 0 < m := Real.smoothTransition.pos_of_pos (by linarith)
  have hy0 : 0 < y := hl.trans_lt hy
  set e := min ((u - l) / 2) ((u + l) / 2 * m / y)
  have hu : 0 < u + l := by linarith
  have he : 0 < e := lt_min (by linarith) (by positivity)
  have he1 : e ≤ (u - l) / 2 := min_le_left _ _
  have he2 : y * e ≤ (u + l) / 2 * m := by
    have := min_le_right ((u - l) / 2) ((u + l) / 2 * m / y)
    rw [le_div_iff₀ hy0] at this
    linarith
  have hs : u - e < u := by linarith
  have hb : y ≤ stretchSquare l u (u - e) := by
    have hmono : m ≤ Real.smoothTransition (u - e - l) :=
      Real.smoothTransition.monotone (by linarith)
    have h1 : y ≤ (u - e) * (Real.smoothTransition (u - e - l) / (u - (u - e))) := by
      rw [sub_sub_cancel, ← mul_div_assoc, le_div_iff₀ he]
      exact he2.trans (mul_le_mul (by linarith) hmono hm.le (by linarith))
    have h2 := one_le_stretchFactor (l := l) hs
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    refine le_trans ?_ (le_self_pow₀ h2 two_ne_zero)
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨s, hs', hse⟩ := intermediate_value_Icc (show l ≤ u - e by linarith) (fun s hs' =>
    (contDiffAt_stretchSquare (hs'.2.trans_lt hs)).continuousAt.continuousWithinAt)
    ⟨by simpa [stretchSquare, stretchFactor_of_le le_rfl] using hy.le, hb⟩
  exact ⟨s, hs'.2.trans_lt hs, hse⟩

private theorem contDiff_invFunOn_stretchSquare (hl : 0 ≤ l) (hlu : l < u) :
    ContDiff ℝ ∞ (invFunOn (stretchSquare l u) (Iio u)) := contDiff_iff_contDiffAt.2 fun y => by
  obtain ⟨s, hs, rfl⟩ := surjOn_stretchSquare hl hlu (mem_univ y)
  have hd : HasFDerivAt (stretchSquare l u) (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 _ (deriv_stretchSquare_pos hl hs).ne') : ℝ →L[ℝ] ℝ) s := by
    refine ((contDiffAt_stretchSquare hs).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
      |>.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ((contDiffAt_stretchSquare hs).to_localInverse hd hn).congr_of_eventuallyEq ?_
  exact ((contDiffAt_stretchSquare hs).hasStrictFDerivAt' hd hn).localInverse_unique
    (eventually_of_mem (Iio_mem_nhds hs) fun _ ht =>
      (strictMonoOn_stretchSquare hl).injOn.leftInvOn_invFunOn ht)

/-- **A radial squeeze.**  For `0 ≤ c < b` there are a smooth map `ψ` of the space onto its open
ball of radius `b`, keeping rays and fixing the closed ball of radius `c`, and a smooth inverse
on that ball. -/
theorem exists_radialSqueeze {b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    ∃ ψ σ : E → E, ContDiff ℝ ∞ ψ ∧ ContDiffOn ℝ ∞ σ (ball 0 b) ∧ (∀ w, ‖ψ w‖ < b) ∧
      (∀ w, σ (ψ w) = w) ∧ (∀ y, ‖y‖ < b → ψ (σ y) = y) ∧
      (∀ w, ‖w‖ ≤ c → ψ w = w) ∧ ∀ w, ∃ r : ℝ, 0 < r ∧ ψ w = r • w := by
  have hl : 0 ≤ c ^ 2 := sq_nonneg c
  have hlu : c ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcb hc two_ne_zero
  set f := stretchFactor (c ^ 2) (b ^ 2)
  set H := stretchSquare (c ^ 2) (b ^ 2)
  set G := invFunOn H (Iio (b ^ 2))
  have hG : ∀ y, G y < b ^ 2 := fun y => invFunOn_mem (surjOn_stretchSquare hl hlu (mem_univ y))
  have hHG : ∀ y, H (G y) = y := fun y => invFunOn_eq (surjOn_stretchSquare hl hlu (mem_univ y))
  have hGH : ∀ s, s < b ^ 2 → G (H s) = s := fun _ hs =>
    (strictMonoOn_stretchSquare hl).injOn.leftInvOn_invFunOn hs
  have hfpos : ∀ s, s < b ^ 2 → 0 < f s := fun _ hs => one_pos.trans_le (one_le_stretchFactor hs)
  have hsq : ∀ y : E, ‖y‖ < b → ‖y‖ ^ 2 < b ^ 2 := fun y hy =>
    pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
  refine ⟨fun w => (f (G (‖w‖ ^ 2)))⁻¹ • w, fun y => f (‖y‖ ^ 2) • y, ?_, ?_, fun w => ?_,
    fun w => ?_, fun y hy => ?_, fun w hw => ?_,
    fun w => ⟨_, inv_pos.2 (hfpos _ (hG _)), rfl⟩⟩
  · refine contDiff_iff_contDiffAt.2 fun w => ?_
    have hq : ContDiffAt ℝ ∞ (fun w : E => f (G (‖w‖ ^ 2))) w :=
      ContDiffAt.comp (g := f) w (contDiffAt_stretchFactor (hG _))
        ((contDiff_invFunOn_stretchSquare hl hlu).comp (contDiff_norm_sq ℝ)).contDiffAt
    exact (hq.inv (hfpos _ (hG _)).ne').smul contDiffAt_id
  · intro y hy
    exact ((ContDiffAt.comp (g := f) y
      (contDiffAt_stretchFactor (hsq y (mem_ball_zero_iff.1 hy)))
      (contDiff_norm_sq ℝ).contDiffAt).smul contDiffAt_id).contDiffWithinAt
  · have hf0 := hfpos _ (hG (‖w‖ ^ 2))
    have e : ‖(f (G (‖w‖ ^ 2)))⁻¹ • w‖ ^ 2 = G (‖w‖ ^ 2) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        inv_mul_eq_iff_eq_mul₀ (by positivity), mul_comm]
      exact (hHG _).symm
    exact lt_of_pow_lt_pow_left₀ 2 (hc.trans hcb.le) (e.trans_lt (hG _))
  · have hf0 := hfpos _ (hG (‖w‖ ^ 2))
    have e : ‖(f (G (‖w‖ ^ 2)))⁻¹ • w‖ ^ 2 = G (‖w‖ ^ 2) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        inv_mul_eq_iff_eq_mul₀ (by positivity), mul_comm]
      exact (hHG _).symm
    simp only [e, smul_smul]
    rw [mul_inv_cancel₀ hf0.ne', one_smul]
  · have hf0 := hfpos _ (hsq y hy)
    have e : ‖f (‖y‖ ^ 2) • y‖ ^ 2 = H (‖y‖ ^ 2) := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
      rfl
    simp only [e, hGH _ (hsq y hy), smul_smul]
    rw [inv_mul_cancel₀ hf0.ne', one_smul]
  · have hle : ‖w‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have hH : H (‖w‖ ^ 2) = ‖w‖ ^ 2 := by simp [H, stretchSquare, stretchFactor_of_le hle]
    have hG' : G (‖w‖ ^ 2) = ‖w‖ ^ 2 := by
      conv_lhs => rw [← hH]
      exact hGH _ (hle.trans_lt hlu)
    simp [hG', f, stretchFactor_of_le hle]

end Manifold

end
