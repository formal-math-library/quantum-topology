import Canon.Lemmas.AndersenKashaev.Strip
import Canon.Lemmas.RefinedNotions.StateContinuation.ShiftPieces
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Splitting the quantum dilogarithm

The reciprocal of Faddeev's quantum dilogarithm, and its reflected conjugate, are sums of three
functions of which each decays under one condition on the angles of a tetrahedron.

## Main results

* `RefinedNotions.StateContinuation.exists_dilogarithm_pieces`
* `RefinedNotions.StateContinuation.HasDecay.conj`
-/

noncomputable section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace RefinedNotions.StateContinuation

/-- The reflected conjugate of a decaying function decays at the opposite heights. -/
theorem HasDecay.conj {D : Set (ℝ × ℝ)} {g : ℂ → ℂ} (h : HasDecay D g) :
    HasDecay ((fun d => (d.1, -d.2)) ⁻¹' D) fun z => conj (g (conj z)) := by
  have e : ∀ x y : ℝ, conj ((x : ℂ) + y * I) = x + (-y : ℝ) * I := fun x y => by simp
  have hc : Continuous fun d : ℝ × ℝ => (d.1, -d.2) := by fun_prop
  refine ⟨h.isOpen.preimage hc, fun d hd x => ?_, fun d₀ hd₀ => ?_⟩
  · convert! (h.differentiableAt _ hd x).conj_conj using 1
    simp
  · obtain ⟨κ, C, hκ, hC⟩ := h.bound _ hd₀
    refine ⟨κ, C, hκ, ((hc.tendsto d₀).eventually hC).mono fun d hd x => ?_⟩
    rw [norm_conj, e]
    exact hd x

variable {b : ℂ} {Q : ℝ}

/-- **Splitting the quantum dilogarithm.** -/
theorem exists_dilogarithm_pieces (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {R : ℝ} (hR : 0 < R) :
    ∃ g : Fin 3 → ℂ → ℂ, (∀ j, HasDecay (region Q R j) (g j)) ∧
      ∀ w : ℂ, 0 < w.im → w.im < Q → w.im ≤ R →
        (faddeevPhiC b (w - Q / 2 * I))⁻¹ = ∑ j, g j w := by
  obtain ⟨hre, hw, -⟩ := AndersenKashaev.parameter_cases hQ hb
  have hre' := AndersenKashaev.inv_re_pos hre
  have hsum : b.re + b⁻¹.re = Q := hw
  have hb0 : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hre
  have him : ∀ w : ℂ, (w - Q / 2 * I).im = w.im - Q / 2 := fun w => by simp
  have hstrip : ∀ w : ℂ, 0 < w.im → w.im < Q → |(w - Q / 2 * I).im| < AndersenKashaev.width b / 2 :=
    fun w h0 h1 => by
      rw [him, hw, abs_lt]
      constructor <;> linarith
  set F : ℂ → ℂ := fun w => exp (-faddeevPhiLog b (w - Q / 2 * I)) with hF
  obtain ⟨h0, hc⟩ := AndersenKashaev.isHeight_default hre
  have hF1 : ∀ w : ℂ, 0 < w.im → w.im < Q → DifferentiableAt ℂ F w := fun w h1 h2 => by
    have h3 : DifferentiableAt ℂ (faddeevPhiLog b) (w - Q / 2 * I) :=
      (AndersenKashaev.hasDerivAt_logPhi hre hc (hstrip w h1 h2)).differentiableAt
    exact (DifferentiableAt.comp (g := faddeevPhiLog b) w h3 (by fun_prop)).fun_neg.cexp
  have hF2 : ∀ w : ℂ, 0 < w.im → w.im + b.re < Q →
      F (w + b * I) = (1 - exp (2 * π * b * w)) * F w := fun w h1 h2 => by
    set z : ℂ := w + b / 2 * I - Q / 2 * I with hz
    have h3 : |z.im| < b⁻¹.re / 2 := by
      have : z.im = w.im + b.re / 2 - Q / 2 := by simp [hz]
      rw [this, abs_lt]
      constructor <;> linarith
    have h4 := AndersenKashaev.exp_faddeevPhiLog_sub_half hre h3
    have h5 : exp (2 * π * b * z) = -exp (2 * π * b * w) := by
      have : 2 * π * b * z = 2 * π * b * w - π * I := by
        rw [hz, ← hb]
        field_simp
        ring
      rw [this, exp_sub, exp_pi_mul_I]
      ring
    have e1 : z - b / 2 * I = w - Q / 2 * I := by rw [hz]; ring
    have e2 : z + b / 2 * I = w + b * I - Q / 2 * I := by rw [hz]; ring
    rw [h5, e1, e2, ← sub_eq_add_neg] at h4
    have h6 : 1 - exp (2 * π * b * w) ≠ 0 := fun h => by
      rw [h, zero_mul] at h4
      exact exp_ne_zero _ h4
    simp only [hF, Complex.exp_neg]
    rw [h4, mul_inv, mul_inv_cancel_left₀ h6]
  have hF3 : ∀ δ > 0, HasGrowth Q F δ (Q - δ) := fun δ hδ => by
    obtain ⟨C, hC⟩ := AndersenKashaev.exists_abs_re_logPhi_add_le hre hc h0 (Y := Q / 2 - δ)
      (by rw [hw]; linarith)
    refine ⟨Real.exp C, (Real.exp_pos _).le, fun w h1 h2 => ?_⟩
    have h3 := hC (w - Q / 2 * I) (by
      rw [him, abs_le]
      constructor <;> linarith)
    rw [him] at h3
    have h4 : (w - Q / 2 * I).re = w.re := by simp
    rw [h4] at h3
    rw [hF, norm_exp, neg_re, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by
      rw [AndersenKashaev.faddeevPhiLog_eq_logPhi]
      linarith [(abs_le.1 h3).1])
  obtain ⟨g, hg, hsum'⟩ := exists_pieces hre hre' (by linarith) hF1 hF2 hF3 hR
  refine ⟨g, hg, fun w h1 h2 h3 => ?_⟩
  rw [← hsum' w h1 h2 h3, AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog hre (hstrip w h1 h2)]
  exact (Complex.exp_neg _).symm

end RefinedNotions.StateContinuation

end
