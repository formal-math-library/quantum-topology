/-
Mean slopes of a function that is smooth on the unit interval, up to its ends.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean slopes on the unit interval

The mean slope of `f` between two times of `[0, 1]` is the mean of its derivative within `[0, 1]`
between them: the difference quotient, and the derivative when the two times coincide.  It is
continuous in the two times together.

## Main definitions

* `Skein.SLnTriangle.meanSlope f s t`.

## Main results

* `Skein.SLnTriangle.continuous_meanSlope`, `sub_mul_meanSlope`, `meanSlope_self`.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace Skein.SLnTriangle

/-- The mean slope of `f` between the times `s` and `t` of `[0, 1]`, the derivative there being
continued by constants outside the interval. -/
def meanSlope (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1,
    IccExtend zero_le_one (fun r : Icc (0 : ℝ) 1 => derivWithin f (Icc 0 1) r) (s + (t - s) * θ)

variable {f : ℝ → ℝ}

/-- The continued derivative is continuous. -/
theorem continuous_IccExtend_derivWithin (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    Continuous (IccExtend zero_le_one fun r : Icc (0 : ℝ) 1 => derivWithin f (Icc 0 1) r) :=
  ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)).domRestrict).Icc_extend'

/-- The mean slope is continuous in the two times. -/
theorem continuous_meanSlope (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    Continuous fun p : ℝ × ℝ => meanSlope f p.1 p.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) θ => IccExtend zero_le_one
      (fun r : Icc (0 : ℝ) 1 => derivWithin f (Icc 0 1) r) (p.1 + (p.2 - p.1) * θ))
    ((continuous_IccExtend_derivWithin hf).comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + (q.1.2 - q.1.1) * q.2)) 0 1

/-- The mean slope between a time and itself is the derivative. -/
theorem meanSlope_self {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    meanSlope f s s = derivWithin f (Icc 0 1) s := by
  simp [meanSlope, IccExtend_of_mem zero_le_one _ hs]

/-- The mean slope is the difference quotient. -/
theorem sub_mul_meanSlope (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (t - s) * meanSlope f s t = f t - f s := by
  rw [meanSlope, ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hf.continuousOn.mono (Icc_subset_Icc hs.1 ht.2)) (fun x hx => ?_)
    ((continuous_IccExtend_derivWithin hf).intervalIntegrable _ _)
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hs.1 hx.1, lt_of_lt_of_le hx.2 ht.2⟩
  rw [IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self hx')]
  exact ((hf x (Ioo_subset_Icc_self hx')).differentiableWithinAt (by simp)).hasDerivWithinAt
    |>.hasDerivAt (Icc_mem_nhds hx'.1 hx'.2)

/-- The mean slope from a lower value up to a higher one is positive. -/
theorem meanSlope_pos (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) (h : f s < f t) :
    0 < meanSlope f s t := by
  have h' := sub_mul_meanSlope hf hs ht hst.le
  by_contra hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hst.le) (not_lt.1 hle)]

/-- The mean slope from a higher value down to a lower one is negative. -/
theorem meanSlope_neg (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) (h : f t < f s) :
    meanSlope f s t < 0 := by
  have h' := sub_mul_meanSlope hf hs ht hst.le
  by_contra hle
  nlinarith [mul_nonneg (sub_nonneg.2 hst.le) (not_lt.1 hle)]

/-- If the function is higher at the later times than at `0`, its derivative at `0` is not
negative. -/
theorem derivWithin_zero_nonneg (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f 0 < f t) : 0 ≤ derivWithin f (Icc 0 1) 0 := by
  have hc : Continuous fun r => meanSlope f 0 r :=
    (continuous_meanSlope hf).comp (continuous_const.prodMk continuous_id)
  have hsub : closure (Ioo (0 : ℝ) 1) ⊆ {r | 0 ≤ meanSlope f 0 r} :=
    closure_minimal (fun r hr => (meanSlope_pos hf ⟨le_rfl, zero_le_one⟩
      (Ioo_subset_Icc_self hr) hr.1 (h r hr)).le) (isClosed_le continuous_const hc)
  have h0 := hsub (by simp [closure_Ioo zero_ne_one] : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1))
  rwa [← meanSlope_self ⟨le_rfl, zero_le_one⟩]

/-- If the function is higher at the earlier times than at `1`, its derivative at `1` is not
positive. -/
theorem derivWithin_one_nonpos (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f 1 < f t) : derivWithin f (Icc 0 1) 1 ≤ 0 := by
  have hc : Continuous fun r => meanSlope f r 1 :=
    (continuous_meanSlope hf).comp (continuous_id.prodMk continuous_const)
  have hsub : closure (Ioo (0 : ℝ) 1) ⊆ {r | meanSlope f r 1 ≤ 0} :=
    closure_minimal (fun r hr => (meanSlope_neg hf (Ioo_subset_Icc_self hr)
      ⟨zero_le_one, le_rfl⟩ hr.2 (h r hr)).le) (isClosed_le hc continuous_const)
  have h0 := hsub (by simp [closure_Ioo zero_ne_one] : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1))
  rwa [← meanSlope_self ⟨zero_le_one, le_rfl⟩]

end Skein.SLnTriangle

end
