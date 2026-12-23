import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gluing smooth functions in succession and periodically

A function that follows one smooth function up to a point and another one afterwards is smooth if
the two agree near the point, and a smooth function on a period that agrees near its start with
its translate from near its end continues smoothly and periodically.

## Main results

* `Canon.contDiff_ite_le`
* `Canon.contDiff_periodicContinuation`
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two smooth functions that agree near a point join there to a smooth function. -/
theorem contDiff_ite_le {f g : ℝ → F} {b : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : f =ᶠ[𝓝 b] g) : ContDiff ℝ ∞ fun t => if t ≤ b then f t else g t := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_trichotomy t b with ht | rfl | ht
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with x hx using if_pos hx.le
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [h] with x hx
    split_ifs
    exacts [rfl, hx.symm]
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with x hx using if_neg hx.not_ge

/-- The continuation with period `P` of the values on `[0, P)`. -/
def periodicContinuation {P : ℝ} (hP : 0 < P) (f : ℝ → F) (t : ℝ) : F :=
  f (toIcoMod hP 0 t)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma periodicContinuation_periodic {P : ℝ} (hP : 0 < P) (f : ℝ → F) :
    Function.Periodic (periodicContinuation hP f) P := fun t => by
  simp [periodicContinuation]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma periodicContinuation_eq {P : ℝ} (hP : 0 < P) (f : ℝ → F) {t : ℝ} (ht : t ∈ Ico 0 P) :
    periodicContinuation hP f t = f t := by
  rw [periodicContinuation, (toIcoMod_eq_self hP).2 (by simpa using ht)]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- If the function agrees near zero with its translate by the period, so does the periodic
continuation with it near the points of the period. -/
lemma periodicContinuation_eventuallyEq {P : ℝ} (hP : 0 < P) {f : ℝ → F}
    (h : ∀ᶠ t in 𝓝 0, f (t + P) = f t) {y : ℝ} (hy : y ∈ Ico 0 P) :
    periodicContinuation hP f =ᶠ[𝓝 y] f := by
  rcases hy.1.eq_or_lt with rfl | h0
  · filter_upwards [h, Ioo_mem_nhds (neg_lt_zero.2 hP) hP] with x hx hx'
    rcases le_or_gt 0 x with hx0 | hx0
    · exact periodicContinuation_eq hP f ⟨hx0, hx'.2⟩
    · rw [← periodicContinuation_periodic hP f x,
        periodicContinuation_eq hP f ⟨by linarith [hx'.1], by linarith⟩, hx]
  · filter_upwards [Ioo_mem_nhds h0 hy.2] with x hx
    exact periodicContinuation_eq hP f ⟨hx.1.le, hx.2⟩

/-- The periodic continuation is smooth if the function agrees near zero with its translate by
the period. -/
theorem contDiff_periodicContinuation {P : ℝ} (hP : 0 < P) {f : ℝ → F} (hf : ContDiff ℝ ∞ f)
    (h : ∀ᶠ t in 𝓝 0, f (t + P) = f t) : ContDiff ℝ ∞ (periodicContinuation hP f) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  set n := toIcoDiv hP 0 t
  have hmem : t - n • P ∈ Ico 0 P := by
    have e := toIcoMod_mem_Ico hP 0 t
    rw [zero_add] at e
    rwa [← self_sub_toIcoDiv_zsmul hP 0 t] at e
  have hev : periodicContinuation hP f =ᶠ[𝓝 t] fun x => f (x - n • P) := by
    have hc : Tendsto (fun x => x - n • P) (𝓝 t) (𝓝 (t - n • P)) :=
      (continuous_id.sub continuous_const).tendsto t
    have key := periodicContinuation_eventuallyEq hP h hmem
    filter_upwards [hc.eventually key] with x hx
    rw [← hx, ((periodicContinuation_periodic hP f).zsmul n).sub_eq x]
  exact ((hf.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hev

end Canon

end
