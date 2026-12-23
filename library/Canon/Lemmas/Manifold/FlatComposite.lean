/-
A continuous function that is smooth where it is positive becomes smooth after a flat change of its
values.
-/
import Canon.Lemmas.Manifold.WeightedSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flat changes of the values of a function

A continuous function on a manifold that is smooth where it is positive can be made smooth
everywhere: it is followed by a smooth function of one variable that vanishes on the negative
numbers and has a positive derivative at the positive ones.

## Main results

* `Manifold.exists_flat_comp_contMDiff`.
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

/-- The derivative of the flat function `exp (-1 / t)` is positive at the positive numbers. -/
private theorem deriv_glue_pos {t : ℝ} (ht : 0 < t) : 0 < deriv expNegInvGlue t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [h.deriv]
  exact mul_pos (by positivity) (expNegInvGlue.pos_of_pos ht)

/-- The change of values, before it is normalised. -/
private theorem exists_flat_comp {f : M → ℝ} (hf : Continuous f)
    (hs : ∀ x, 0 < f x → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ 0, θ t = 0) ∧ (∀ t > 0, 0 < deriv θ t) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => θ (f x) := by
  let χ : ℕ → ℝ → ℝ := fun n t => expNegInvGlue (t - 1 / (n + 1))
  have hχ (n : ℕ) : ContDiff ℝ ∞ (χ n) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hpos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hχf (n : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => χ n (f x) := fun x => by
    rcases lt_or_ge (f x) (1 / (n + 1)) with h | h
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hf.continuousAt.eventually_lt_const h] with y hy
      exact expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hy.le)
    · exact (hχ n).contMDiff.contMDiffAt.comp x (hs x ((hpos n).trans_le h))
  -- one choice of weights for the functions on the manifold and for those on the line
  obtain ⟨w, hw, hsm, hsum⟩ := exists_pos_contMDiff_tsum (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ)
    (f := fun n (p : M × ℝ) => (χ n (f p.1), χ n p.2)) fun n =>
      ((hχf n).comp contMDiff_fst).prodMk_space ((hχ n).contMDiff.comp contMDiff_snd)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨expNegInvGlue, expNegInvGlue.contDiff, fun t => expNegInvGlue.zero_of_nonpos,
      fun t => deriv_glue_pos, fun x => isEmptyElim x⟩
  let θ : ℝ → ℝ := fun t => ∑' n, w n * χ n t
  have hsum₁ (t : ℝ) : Summable fun n => w n * χ n t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).summable (hsum (x₀, t))
  have hθ : ContDiff ℝ ∞ θ := by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ =>
        (∑' n, w n • ((χ n (f x₀), χ n t) : ℝ × ℝ)).2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp
        (hsm.comp (contMDiff_const.prodMk contMDiff_id))
    refine contMDiff_iff_contDiff.1 (h.congr fun t => ?_)
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).map_tsum (hsum (x₀, t))).symm
  have hf' : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => θ (f x) := by
    have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x : M =>
        (∑' n, w n • ((χ n (f x), χ n 0) : ℝ × ℝ)).1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp
        (hsm.comp (contMDiff_id.prodMk contMDiff_const))
    refine h.congr fun x => ?_
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).map_tsum (hsum (x, 0))).symm
  have hχm (n : ℕ) : Monotone (χ n) := fun s t h => expNegInvGlue.monotone (sub_le_sub_right h _)
  have hd : ∀ t > 0, 0 < deriv θ t := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    -- without one of its terms the sum is still increasing
    have hm : Monotone fun s => θ s - w n * χ n s := fun s u h => by
      have h1 := ((hsum₁ u).sub (hsum₁ s)).le_tsum n fun k _ =>
        sub_nonneg.2 (mul_le_mul_of_nonneg_left (hχm k h) (hw k).le)
      rw [(hsum₁ u).tsum_sub (hsum₁ s)] at h1
      show θ s - w n * χ n s ≤ θ u - w n * χ n u
      linarith
    have h1 := hm.deriv_nonneg (x := t)
    have h2 : deriv (χ n) t = deriv expNegInvGlue (t - 1 / (n + 1)) := deriv_comp_sub_const _ _ _
    have h3 := deriv_glue_pos (sub_pos.2 hn)
    rw [deriv_fun_sub (hθ.differentiable (by simp) t)
      (((hχ n).differentiable (by simp) t).const_mul _), deriv_const_mul _
      ((hχ n).differentiable (by simp) t), h2] at h1
    have := mul_pos (hw n) h3
    linarith
  refine ⟨θ, hθ, fun t ht => ?_, hd, hf'⟩
  have (n : ℕ) : χ n t = 0 := expNegInvGlue.zero_of_nonpos (by linarith [hpos n])
  simp [θ, this]

/-- **Flat changes of values.**  A continuous function that is smooth where it is positive is smooth
everywhere after a suitable smooth change of its values, which increases on the positive numbers and
fixes `0` and `1`. -/
theorem exists_flat_comp_contMDiff {f : M → ℝ} (hf : Continuous f)
    (hs : ∀ x, 0 < f x → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ θ 0 = 0 ∧ θ 1 = 1 ∧ StrictMonoOn θ (Ici 0) ∧
      (∀ t > 0, 0 < deriv θ t) ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => θ (f x) := by
  obtain ⟨θ, hθ, h0, hd, hf'⟩ := exists_flat_comp hf hs
  have hm : StrictMonoOn θ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hθ.continuous.continuousOn fun t ht => hd t (by simpa using ht)
  have h1 : 0 < θ 1 := h0 0 le_rfl ▸ hm self_mem_Ici (mem_Ici.2 zero_le_one) one_pos
  refine ⟨fun t => θ t / θ 1, hθ.div_const _, by simp [h0 0 le_rfl], div_self h1.ne',
    fun s hs t ht h => div_lt_div_of_pos_right (hm hs ht h) h1, fun t ht => ?_,
    (contDiff_id.div_const _).contMDiff.comp hf'⟩
  rw [deriv_div_const]
  exact div_pos (hd t ht) h1

end Manifold
