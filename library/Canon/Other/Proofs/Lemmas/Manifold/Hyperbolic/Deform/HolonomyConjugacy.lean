import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspedHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Conjugate holonomies near the complete structure

Conjugate matrices whose traces are the hyperbolic cosines of small complex lengths have the same
lengths up to sign, and every small value of the trace parameter comes from small lengths. So the
lengths of the meridians parametrise the representations near the inclusion up to signs.

## Main results

* `Canon.DeformedEnd.eq_or_eq_neg_of_conj_of_trace`
* `Canon.DeformedEnd.image_traceParameter_mem_nhds`
-/

noncomputable section

open Complex Set Topology Filter
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3

/-- Small numbers with the same hyperbolic cosine, or opposite ones, differ at most by a sign. -/
theorem eq_or_eq_neg_of_exp_add_exp_neg {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (h : exp a + exp (-a) = exp b + exp (-b) ∨ exp a + exp (-a) = -(exp b + exp (-b))) :
    a = b ∨ a = -b := by
  have hpi := Real.two_le_pi
  have him : ∀ {z : ℂ}, ‖z‖ < 1 → |z.im| < 1 := fun hz => (abs_im_le_norm _).trans_lt hz
  have hre : ∀ {z : ℂ}, ‖z‖ < 1 → 0 < (exp z).re := fun {z} hz => by
    rw [exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have := abs_lt.1 (him hz)
    constructor <;> linarith
  rcases h with h | h
  · have hmul : (exp a - exp b) * (1 - exp (-a - b)) = 0 := by
      have e1 : exp a * exp (-a - b) = exp (-b) := by rw [← exp_add]; ring_nf
      have e2 : exp b * exp (-a - b) = exp (-a) := by rw [← exp_add]; ring_nf
      linear_combination h - e1 + e2
    have ha' := abs_lt.1 (him ha)
    have hb' := abs_lt.1 (him hb)
    rcases mul_eq_zero.1 hmul with h1 | h1
    · left
      rw [← log_exp (x := a) (by linarith) (by linarith), sub_eq_zero.1 h1,
        log_exp (by linarith) (by linarith)]
    · right
      have h2 := congrArg log (sub_eq_zero.1 h1).symm
      rw [log_one, log_exp (by simp; linarith) (by simp; linarith)] at h2
      linear_combination -h2
  · exfalso
    have h' := congrArg re h
    simp only [add_re, neg_re] at h'
    linarith [hre ha, hre hb, hre (z := -a) (by rwa [norm_neg]),
      hre (z := -b) (by rwa [norm_neg])]

/-- Conjugate elements with traces the hyperbolic cosines of small lengths have lengths equal up
to sign. -/
theorem eq_or_eq_neg_of_conj_of_trace {M M' C : SL(2, ℂ)} {x y : ℂ}
    (hconj : ∀ p : UpperHalfSpace3, M' • C • p = C • M • p)
    (hx : M.1.trace = 2 + (Complex.exp (x / 2) + Complex.exp (-(x / 2)) - 2))
    (hy : M'.1.trace = 2 + (Complex.exp (y / 2) + Complex.exp (-(y / 2)) - 2))
    (hxn : ‖x‖ < 1) (hyn : ‖y‖ < 1) : y = x ∨ y = -x := by
  have htr : (C * M * C⁻¹).1.trace = M.1.trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  have ht : M'.1.trace = M.1.trace ∨ M'.1.trace = -M.1.trace := by
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq (A := M' * C) (B := C * M) (IsometryEquiv.ext
      fun p => by simp only [toIsometryEquiv_apply, mul_smul, hconj]) with e | e
    · exact .inl (by rw [← htr, ← e, mul_inv_cancel_right])
    · refine .inr ?_
      rw [← mul_inv_cancel_right M' C, e, neg_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.trace_neg, htr]
  rw [hx, hy, add_sub_cancel, add_sub_cancel] at ht
  have hhalf : ∀ z : ℂ, ‖z‖ < 1 → ‖z / 2‖ < 1 := fun z hz => by
    rw [norm_div, Complex.norm_two]
    linarith [norm_nonneg z]
  rcases eq_or_eq_neg_of_exp_add_exp_neg (hhalf y hyn) (hhalf x hxn) ht with e | e
  · exact .inl (by linear_combination (2 : ℂ) * e)
  · exact .inr (by linear_combination (2 : ℂ) * e)

variable {ι : Type*}

/-- Every small value of the trace parameter comes from small lengths. -/
theorem image_traceParameter_mem_nhds [Finite ι] {N : Set (ι → ℂ)} (hN : N ∈ 𝓝 0) :
    traceParameter '' N ∈ 𝓝 0 := by
  set f : ℂ → ℂ := fun w => exp (w / 2) + exp (-(w / 2)) - 2
  have hf : AnalyticAt ℂ f 0 :=
    (((analyticAt_id.fun_div analyticAt_const two_ne_zero).cexp).fun_add
      (analyticAt_id.fun_div analyticAt_const two_ne_zero).fun_neg.cexp).fun_sub analyticAt_const
  have hf0 : f 0 = 0 := by simp [f]; norm_num
  have hopen : 𝓝 (0 : ℂ) ≤ Filter.map f (𝓝 0) := by
    rcases hf.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
      have hs : 0 < min ε 1 / 2 := by positivity
      have h1 := hball ((min ε 1 / 2 : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        linarith [min_le_left ε 1, hs])
      have h2 := congrArg re h1
      simp [f, hf0, exp_re] at h2
      nlinarith [Real.add_one_lt_exp (show (min ε 1 / 2 / 2 : ℝ) ≠ 0 by positivity),
        Real.add_one_lt_exp (show -(min ε 1 / 2 / 2 : ℝ) ≠ 0 by simp [hs.ne'])]
    · rwa [hf0] at h
  obtain ⟨I, hIfin, s, hs, hsub⟩ := mem_pi.1 (show N ∈ Filter.pi fun _ : ι => 𝓝 (0 : ℂ) by
    rwa [← nhds_pi])
  refine mem_of_superset (set_pi_mem_nhds (Set.finite_univ (α := ι))
    fun i _ => hopen (image_mem_map (hs i))) fun z hz => ?_
  choose w hw hfw using fun i => hz i (mem_univ i)
  exact ⟨w, hsub fun i _ => hw i, funext hfw⟩

end Canon.DeformedEnd

end
