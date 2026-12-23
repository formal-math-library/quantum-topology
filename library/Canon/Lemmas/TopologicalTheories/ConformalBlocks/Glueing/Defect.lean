/-
Families with a small defect from being constant.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Families with a small defect

A curve whose derivative is a small multiple of itself moves little.  So families of such curves
with defect tending to zero have one limit at all times.  Two times are joined by a smooth
reparametrisation which stays between them.

## Main results

* `FarTopology.ConformalBlocks.tendsto_of_defect`.
* `FarTopology.ConformalBlocks.exists_reparametrisation`.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A curve whose derivative is at most `k` times itself moves at most exponentially little. -/
theorem norm_sub_le_of_defect {b : ℝ → V} {k x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ r, ∃ om : ℂ, ‖om‖ ≤ k ∧ HasDerivAt b (om • b r) r) :
    ‖b x - b 0‖ ≤ k * (‖b 0‖ * Real.exp (k * x)) * x := by
  choose om hom hd using hd
  have hk : 0 ≤ k := (norm_nonneg _).trans (hom 0)
  have hn : ∀ y, ‖om y • b y‖ ≤ k * ‖b y‖ := fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hom y) (norm_nonneg _)
  have hbound : ∀ y ∈ Icc 0 x, ‖b y‖ ≤ ‖b 0‖ * Real.exp (k * x) := fun y hy => by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖b 0‖) (K := k) (ε := 0)
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => (hd z).hasDerivWithinAt)
      le_rfl (fun z _ => by simpa using hn z) y hy
    rw [gronwallBound_ε0, sub_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 hk)) (norm_nonneg _))
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' (f := b)
    (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => (hn z).trans
      (mul_le_mul_of_nonneg_left (hbound z (Ico_subset_Icc_self hz)) hk)) x (right_mem_Icc.2 hx)

/-- **Families with defect tending to zero have one limit at all times.** -/
theorem tendsto_of_defect {T : Type*} {l : Filter T} {b : T → ℝ → V} {k : T → ℝ} {a : V} {x : ℝ}
    (hx : 0 ≤ x) (hd : ∀ᶠ t in l, ∀ r, ∃ om : ℂ, ‖om‖ ≤ k t ∧ HasDerivAt (b t) (om • b t r) r)
    (hk : Tendsto k l (𝓝 0)) (h0 : Tendsto (fun t => b t 0) l (𝓝 a)) :
    Tendsto (fun t => b t x) l (𝓝 a) := by
  have hz : Tendsto (fun t => k t * (‖b t 0‖ * Real.exp (k t * x)) * x) l (𝓝 0) := by
    simpa using (hk.mul (h0.norm.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hk.mul_const x)))).mul_const x
  simpa using (squeeze_zero_norm' (f := fun t => b t x - b t 0)
    (hd.mono fun t ht => norm_sub_le_of_defect hx ht) hz).add h0

/-- **Two times are joined** by a smooth reparametrisation between them, of bounded speed. -/
theorem exists_reparametrisation (s₀ s : ℝ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ r, σ r ∈ uIcc s₀ s) ∧ (∀ r, |deriv σ r| ≤ |s - s₀| * 2) ∧
      σ 0 = s₀ ∧ σ (Real.pi / 2) = s := by
  refine ⟨fun r => s₀ + (s - s₀) * Real.sin r ^ 2,
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.pow 2)), fun r => ?_, fun r => ?_,
    by simp, by simp⟩
  · have h2 := Real.sin_sq_le_one r
    have h3 := sq_nonneg (Real.sin r)
    rcases le_total s₀ s with h | h
    · rw [uIcc_of_le h]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith, by nlinarith⟩
  · have hd : HasDerivAt (fun r => s₀ + (s - s₀) * Real.sin r ^ 2)
        ((s - s₀) * (2 * Real.sin r * Real.cos r)) r := by
      refine ((((Real.hasDerivAt_sin r).pow 2).const_mul (s - s₀)).const_add s₀).congr_deriv ?_
      push_cast
      ring
    rw [hd.deriv, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [Real.abs_sin_le_one r, Real.abs_cos_le_one r, abs_nonneg (Real.sin r),
      abs_nonneg (Real.cos r)]

end FarTopology.ConformalBlocks

end
