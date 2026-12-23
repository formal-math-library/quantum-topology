import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Data.Set.Card

/-!
# Peaks of functions of period one

The local maxima of a function of period one form a subset of the circle. When all critical
points are simple there are finitely many, as many as there are local minima, and their number
does not change with the parameter.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Port

/-- Every critical point of the function is simple. -/
def HasSimpleCriticalPoints (f : ℝ → ℝ) : Prop :=
  ∀ t, deriv f t = 0 → deriv (deriv f) t ≠ 0

variable {f g : ℝ → ℝ}

/-- A peak is a critical point of negative second derivative. -/
lemma HasSimpleCriticalPoints.isLocalMax_iff (hM : HasSimpleCriticalPoints f)
    (hc : Continuous f) {t : ℝ} :
    IsLocalMax f t ↔ deriv f t = 0 ∧ deriv (deriv f) t < 0 := by
  refine ⟨fun h => ⟨h.deriv_eq_zero, ?_⟩, fun h => isLocalMax_of_deriv_deriv_neg h.2 h.1
    hc.continuousAt⟩
  refine (hM t h.deriv_eq_zero).lt_or_gt.resolve_right fun hpos => ?_
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc.continuousAt
  have he : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [h, hmin] with x h₁ h₂ using le_antisymm h₁ h₂
  rw [he.deriv.deriv_eq] at hpos
  simp at hpos

/-- Simple critical points are finitely many in a compact interval. -/
lemma HasSimpleCriticalPoints.finite_critical (hM : HasSimpleCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (a b : ℝ) : {t ∈ Icc a b | deriv f t = 0}.Finite := by
  have hd : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hc : IsCompact {t ∈ Icc a b | deriv f t = 0} :=
    isCompact_Icc.inter_right (isClosed_eq hd continuous_const)
  refine hc.finite (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  have := ((differentiableAt_of_deriv_ne_zero (hM z hz.2)).hasDerivAt).eventually_ne
    (hM z hz.2) (c := 0)
  exact inf_principal_eq_bot.2 (mem_of_superset this fun y hy h => hy h.2)

/-- Simple critical points stay simple under negation. -/
lemma HasSimpleCriticalPoints.neg (hM : HasSimpleCriticalPoints f) :
    HasSimpleCriticalPoints fun t => -f t := fun t h => by
  have e : deriv (fun t => -f t) = fun t => -deriv f t := funext fun _ => deriv.fun_neg
  rw [e] at h ⊢
  simp only [neg_eq_zero] at h
  simpa [deriv.fun_neg] using hM t h

/-- Near a point where the derivative vanishes and the second derivative is negative, the
derivative is negative to the right and positive to the left. -/
lemma eventually_deriv_sign {t : ℝ} (h₂ : deriv (deriv f) t < 0) (h₁ : deriv f t = 0) :
    ∀ᶠ s in 𝓝 t, (t < s → deriv f s < 0) ∧ (s < t → 0 < deriv f s) := by
  have hs : ∀ᶠ s in 𝓝[≠] t, slope (deriv f) t s < 0 :=
    (differentiableAt_of_deriv_ne_zero h₂.ne).hasDerivAt.tendsto_slope.eventually_lt_const h₂
  filter_upwards [eventually_nhdsWithin_iff.1 hs] with s h
  simp only [slope_def_field, h₁, sub_zero, mem_compl_iff, mem_singleton_iff] at h
  constructor
  · intro hlt
    have h' := h hlt.ne'
    rw [div_lt_iff₀ (by linarith)] at h'
    linarith
  · intro hlt
    have h' := h hlt.ne
    rw [div_lt_iff_of_neg (by linarith)] at h'
    linarith

/-- An increasing change of parameter commuting with the unit translation keeps simple critical
points simple. -/
lemma HasSimpleCriticalPoints.comp (hM : HasSimpleCriticalPoints f) (hf : ContDiff ℝ ∞ f)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) :
    HasSimpleCriticalPoints (f ∘ h) := by
  have hf' := contDiff_infty_iff_deriv.1 hf
  have hh' := contDiff_infty_iff_deriv.1 hh
  have e : deriv (f ∘ h) = fun t => deriv f (h t) * deriv h t :=
    funext fun t => deriv_comp t (hf'.1 _) (hh'.1 _)
  intro t ht
  rw [e] at ht ⊢
  have h1 : deriv f (h t) = 0 := by simpa [(hd t).ne'] using ht
  have hder : HasDerivAt (fun t => deriv f (h t) * deriv h t)
      (deriv (deriv f) (h t) * deriv h t * deriv h t + deriv f (h t) * deriv (deriv h) t) t :=
    (((hf'.2.differentiable (by simp) (h t)).hasDerivAt).comp t (hh'.1 t).hasDerivAt).mul
      (hh'.2.differentiable (by simp) t).hasDerivAt
  rw [hder.deriv, h1, zero_mul, add_zero]
  exact mul_ne_zero (mul_ne_zero (hM _ h1) (hd t).ne') (hd t).ne'

end Port

end
