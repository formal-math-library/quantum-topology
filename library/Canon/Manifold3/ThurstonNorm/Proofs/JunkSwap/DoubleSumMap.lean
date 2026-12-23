/-
The map whose level is the double sum of two sheets.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Phase
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Rise

/-!
# The map of the double sum

The exponential of the sum of the steps of two phases is `-1` on the double sum: on the levels one
of the two maps off the window of the other, and on the lower and the upper arc in the square of
the windows.

## Main definitions

* `Manifold3.JunkSwap.sumMap`, `Manifold3.JunkSwap.doubleSum`

## Main results

* `Manifold3.JunkSwap.continuous_sumMap`
* `Manifold3.JunkSwap.mem_doubleSum_iff_of_fst_off`, `Manifold3.JunkSwap.mem_doubleSum_iff`
-/

noncomputable section

open Set Filter Topology Real
open Circle (phase)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] {f g : C(N, Circle)} {w : ℝ} {x : N}

/-- The exponential of the sum of the steps of the two phases. -/
def sumMap (w : ℝ) (f g : C(N, Circle)) (x : N) : Circle :=
  Circle.exp (2 * π * (Topology.Grid.step w (phase f x) + Topology.Grid.step w (phase g x)))

/-- The smoothed double sum of the levels one of two maps. -/
def doubleSum (w : ℝ) (f g : C(N, Circle)) : Set N :=
  {x | sumMap w f g x = Circle.exp π}

/-- Off the window the exponential of a step is `-1`. -/
theorem exp_step_of_off (hw : 0 < w) (hw' : w < 1 / 2) {t : ℝ} (h : w ≤ |t|)
    (h' : |t| ≤ 1 / 2) : Circle.exp (2 * π * Topology.Grid.step w t) = Circle.exp π := by
  rw [exp_two_pi_eq_exp_pi_iff]
  rcases le_abs.1 h with h1 | h1
  · refine ⟨0, ?_⟩
    rw [Topology.Grid.step_eq_add_half (k := 0) hw hw'
      ⟨by push_cast; linarith, by push_cast; linarith [le_abs_self t]⟩]
    push_cast
    ring
  · refine ⟨-1, ?_⟩
    rw [Topology.Grid.step_eq_add_half (k := -1) hw hw'
      ⟨by push_cast; linarith [neg_abs_le t], by push_cast; linarith⟩]
    push_cast
    ring

/-- Within half a turn the exponential of a step is `1` only at zero. -/
theorem exp_step_eq_one_iff (hw : 0 < w) (hw' : w < 1 / 2) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Circle.exp (2 * π * Topology.Grid.step w t) = 1 ↔ t = 0 := by
  rcases lt_or_ge |t| w with h | h
  · rw [step_eq_riseWindow hw (h.trans hw'), exp_two_pi_eq_one_iff, ← riseWindow_eq_half_iff hw]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by rw [h]; norm_num⟩⟩
    obtain ⟨h0, h1⟩ := riseWindow_mem_Icc (w := w) t
    have l : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have u : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : n = 0 := by have := Int.cast_lt.1 l; have := Int.cast_lt.1 u; omega
    rw [this] at hn
    push_cast at hn
    linarith
  · rw [exp_step_of_off hw hw' h ht]
    refine iff_of_false (fun e => ?_) fun e => ?_
    · have := congrArg Subtype.val e
      simp at this
      norm_num at this
    · rw [e, abs_zero] at h
      linarith

/-- The map of the double sum is symmetric. -/
theorem sumMap_comm (w : ℝ) (f g : C(N, Circle)) : sumMap w f g = sumMap w g f :=
  funext fun x => by rw [sumMap, sumMap, add_comm]

/-- In the square the exponent is the sum of the rises. -/
theorem sumMap_of_small (hw : 0 < w) (h1 : |phase f x| < 1 / 2) (h2 : |phase g x| < 1 / 2) :
    sumMap w f g x =
      Circle.exp (2 * π * (riseWindow w (phase f x) + riseWindow w (phase g x))) := by
  rw [sumMap, step_eq_riseWindow hw h1, step_eq_riseWindow hw h2, exp_two_pi_eq_exp_iff]
  exact ⟨-1, by push_cast; ring⟩

/-- In the square the double sum is where the phases lie on a sum curve. -/
theorem mem_doubleSum_iff (hw : 0 < w) (h1 : |phase f x| < 1 / 2) (h2 : |phase g x| < 1 / 2) :
    x ∈ doubleSum w f g ↔ ∃ j, (phase f x, phase g x) ∈ sumCurve w j := by
  show sumMap w f g x = _ ↔ _
  rw [sumMap_of_small hw h1 h2, exp_two_pi_eq_exp_pi_iff]
  obtain ⟨a0, a1⟩ := riseWindow_mem_Icc (w := w) (phase f x)
  obtain ⟨b0, b1⟩ := riseWindow_mem_Icc (w := w) (phase g x)
  constructor
  · rintro ⟨n, hn⟩
    have l : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
    have u : (n : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    rcases (show n = 0 ∨ n = 1 by have := Int.cast_lt.1 l; have := Int.cast_lt.1 u; omega)
      with rfl | rfl
    · exact ⟨false, by simp only [sumCurve, mem_ofPred_eq, hn]; simp⟩
    · exact ⟨true, by simp only [sumCurve, mem_ofPred_eq, hn]; norm_num⟩
  · rintro ⟨j, hj⟩
    cases j
    · exact ⟨0, by simpa [sumCurve] using hj⟩
    · exact ⟨1, by rw [show riseWindow w (phase f x) + riseWindow w (phase g x) = 3 / 2 from hj]
                   norm_num⟩

/-- Off the window of the first map the double sum is the level of the second. -/
theorem mem_doubleSum_iff_of_fst_off (hw : 0 < w) (hw' : w < 1 / 2) (h : w ≤ |phase f x|) :
    x ∈ doubleSum w f g ↔ g x = 1 := by
  show sumMap w f g x = _ ↔ _
  rw [sumMap, mul_add, Circle.exp_add, exp_step_of_off hw hw' h (Circle.abs_phase_le _ _),
    mul_eq_left, exp_step_eq_one_iff hw hw' (Circle.abs_phase_le _ _), Circle.phase_eq_zero_iff]

/-- Off the window of the second map the double sum is the level of the first. -/
theorem mem_doubleSum_iff_of_snd_off (hw : 0 < w) (hw' : w < 1 / 2) (h : w ≤ |phase g x|) :
    x ∈ doubleSum w f g ↔ f x = 1 := by
  rw [show doubleSum w f g = doubleSum w g f by simp only [doubleSum, sumMap_comm]]
  exact mem_doubleSum_iff_of_fst_off hw hw' h

/-- The exponential of the step of a phase is continuous. -/
theorem continuous_exp_step (hw : 0 < w) (hw' : w < 1 / 2) (f : C(N, Circle)) :
    Continuous fun x => Circle.exp (2 * π * Topology.Grid.step w (phase f x)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_ge |phase f x| (1 / 2) with h | h
  · exact Circle.exp.continuous.continuousAt.comp (continuousAt_const.mul
      (((Topology.Grid.contDiff_step hw hw').continuous.continuousAt).comp
        (Circle.continuousAt_phase f.continuous h)))
  · refine (continuousAt_const (y := Circle.exp π)).congr ?_
    filter_upwards [(Circle.continuous_abs_phase f.continuous).continuousAt.eventually
      (eventually_gt_nhds (hw'.trans_le h))] with y hy
    exact (exp_step_of_off hw hw' hy.le (Circle.abs_phase_le _ _)).symm

/-- The map of the double sum is continuous. -/
theorem continuous_sumMap (hw : 0 < w) (hw' : w < 1 / 2) : Continuous (sumMap w f g) := by
  simp only [funext fun x => show sumMap w f g x =
    Circle.exp (2 * π * Topology.Grid.step w (phase f x)) *
      Circle.exp (2 * π * Topology.Grid.step w (phase g x)) by
    rw [sumMap, mul_add, Circle.exp_add]]
  exact (continuous_exp_step hw hw' f).mul (continuous_exp_step hw hw' g)

/-- The double sum is closed. -/
theorem isClosed_doubleSum (hw : 0 < w) (hw' : w < 1 / 2) : IsClosed (doubleSum w f g) :=
  isClosed_eq (continuous_sumMap hw hw') continuous_const

/-- The imaginary part is negative above the lower and above the upper arc. -/
theorem im_exp_two_pi_neg_iff {H : ℝ} {j : Bool}
    (h : |H - (if j then 3 / 2 else 1 / 2)| < 1 / 2) :
    (Circle.exp (2 * π * H) : ℂ).im < 0 ↔ (if j then (3 / 2 : ℝ) else 1 / 2) < H := by
  set c : ℝ := if j then 3 / 2 else 1 / 2 with hc
  have e : Real.sin (2 * π * H) = -Real.sin (2 * π * (H - c)) := by
    cases j
    · rw [show 2 * π * H = 2 * π * (H - c) + π by rw [hc]; simp; ring, Real.sin_add_pi]
    · rw [show 2 * π * H = 2 * π * (H - c) + π + 2 * π by rw [hc]; simp; ring,
        Real.sin_add_two_pi, Real.sin_add_pi]
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, e, neg_lt_zero]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  refine ⟨fun hs => ?_, fun hp => Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])⟩
  by_contra hn
  exact hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (by nlinarith [Real.pi_pos, not_lt.1 hn]) (by nlinarith [Real.pi_pos]))

end Manifold3.JunkSwap

end
