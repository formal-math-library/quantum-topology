/-
Functions with the shape of a hill.
-/
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hills

There are hills of every height with dips of every depth.

## Main result

* `MonopoleFloer.exists_isHillProfile`: the profile of a hill.
-/

open scoped ContDiff
open Set intervalIntegral
open MeasureTheory (volume ae_of_all)

namespace MonopoleFloer

/-- The fundamental theorem of calculus for a smooth function. -/
private theorem hasDerivAt_integral {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a x : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, g t) (g x) x :=
  integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
    (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt

/-- The integral of a smooth function is smooth. -/
private theorem contDiff_integral {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ fun x => ∫ t in a..x, g t := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_integral hg a x).differentiableAt, ?_⟩
  rwa [show deriv (fun x => ∫ t in a..x, g t) = g from
    funext fun x => (hasDerivAt_integral hg a x).deriv]

/-- **Hills have profiles** of every height and depth. -/
theorem exists_isHillProfile {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : ∃ k, IsHillProfile k C K := by
  let p (x : ℝ) : ℝ := expNegInvGlue (1 / 2 - x)
  let n (x : ℝ) : ℝ := expNegInvGlue (x - 1 / 2) * expNegInvGlue (1 - x)
  have hp : ContDiff ℝ ∞ p := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hn : ContDiff ℝ ∞ n := (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hp0 (x : ℝ) (hx : 1 / 2 ≤ x) : p x = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have hn0 (x : ℝ) (hx : x ≤ 1 / 2) : n x = 0 :=
    mul_eq_zero_of_left (expNegInvGlue.zero_of_nonpos (by linarith)) _
  have hn1 (x : ℝ) (hx : 1 ≤ x) : n x = 0 :=
    mul_eq_zero_of_right _ (expNegInvGlue.zero_of_nonpos (by linarith))
  have hp' (x : ℝ) (hx : x < 1 / 2) : 0 < p x := expNegInvGlue.pos_of_pos (by linarith)
  have hn' (x : ℝ) (hx : x ∈ Ioo (1 / 2 : ℝ) 1) : 0 < n x :=
    mul_pos (expNegInvGlue.pos_of_pos (by linarith [hx.1]))
      (expNegInvGlue.pos_of_pos (by linarith [hx.2]))
  have hP : 0 < ∫ x in (1 / 4 : ℝ)..1 / 2, p x :=
    intervalIntegral_pos_of_pos_on (hp.continuous.intervalIntegrable _ _)
      (fun x hx => hp' x hx.2) (by norm_num)
  have hN : 0 < ∫ x in (1 / 2 : ℝ)..1, n x :=
    intervalIntegral_pos_of_pos_on (hn.continuous.intervalIntegrable _ _) hn' (by norm_num)
  let α := (K + C) / ∫ x in (1 / 4 : ℝ)..1 / 2, p x
  let β := K / ∫ x in (1 / 2 : ℝ)..1, n x
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  let g (x : ℝ) : ℝ := α * p x - β * n x
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul hp).sub (contDiff_const.mul hn)
  have hd (x : ℝ) : deriv (fun x => K + ∫ t in (1 / 2 : ℝ)..x, g t) x = g x :=
    ((hasDerivAt_integral hg _ x).const_add K).deriv
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := hg.continuous.intervalIntegrable _ _
  have h₁ : ∫ t in (1 / 2 : ℝ)..1, g t = -K := by
    rw [integral_congr (g := fun t => -β * n t) fun t ht => ?_, integral_const_mul, neg_mul,
      div_mul_cancel₀ _ hN.ne']
    rw [uIcc_of_le (by norm_num)] at ht
    simp [g, hp0 t ht.1]
  have h₂ : ∫ t in (1 / 4 : ℝ)..1 / 2, g t = K + C := by
    rw [integral_congr (g := fun t => α * p t) fun t ht => ?_, integral_const_mul,
      div_mul_cancel₀ _ hP.ne']
    rw [uIcc_of_le (by norm_num)] at ht
    simp [g, hn0 t ht.2]
  refine ⟨fun x => K + ∫ t in (1 / 2 : ℝ)..x, g t, contDiff_const.add (contDiff_integral hg _),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by simp, ?_⟩
  · have h₃ : ∫ t in (1 : ℝ)..x, g t = 0 := integral_zero_ae (ae_of_all _ fun t ht => by
      rw [uIoc_of_le hx] at ht
      simp [g, hp0 t (by linarith [ht.1]), hn1 t ht.1.le])
    rw [← integral_add_adjacent_intervals (hi _ 1) (hi _ _), h₁, h₃]
    ring
  · rw [hd]
    simpa [g, hp0 x hx.1.le] using mul_pos hβ (hn' x hx)
  · rw [hd]
    simpa [g, hn0 x hx.le] using mul_pos hα (hp' x hx)
  · rw [integral_symm, h₂]
    ring

end MonopoleFloer
