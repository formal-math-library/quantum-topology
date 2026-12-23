/-
A germ of a plane curve turned into the positive axis.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Germs turned and twisted

A regular curve of the plane through the origin is, near it, turned into the positive axis by a
smooth family of curves. The curves keep off the origin apart from their point there, agree with the
given one away from it and are embedded near it. The turn may be followed by any number of full
turns.

## Main results

* `Manifold3.SeifertIsotopy.exists_end_twist`
-/

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- **A germ turned.** The family `G k` ends at the curve `z` at time `1` and begins with the
positive axis near the origin. The first curves of two families differ by the turns `m`. -/
theorem exists_end_twist {z : ℝ → ℂ} {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hz : ContDiffOn ℝ ∞ z (Ioo (-b) b)) (hz0 : z 0 = 0) (hd : deriv z 0 ≠ 0) :
    ∃ (ε : ℝ) (G : ℤ → ℝ × ℝ → ℂ) (m : ℝ → ℝ), 0 < ε ∧ ε ≤ b ∧ Continuous m ∧
      (∀ x, |x| ≤ ε / 4 → m x = 0) ∧ (∀ x, ε / 2 ≤ |x| → m x = 1) ∧
      (∀ k, ∀ x, G k (0, x) =
        Complex.exp ((m x : ℂ) * (k * (2 * Real.pi * Complex.I))) * G 0 (0, x)) ∧
      ∀ k, ContDiffOn ℝ ∞ (G k) (univ ×ˢ Ioo (-ε) ε) ∧
        (∀ s, ∀ x ∈ Ioo (-ε) ε, ‖G k (s, x)‖ < R) ∧
        (∀ s x, |x| < ε → ε / 2 ≤ |x| → G k (s, x) = z x) ∧
        (∀ x, G k (1, x) = z x) ∧ (∀ s, G k (s, 0) = 0) ∧
        (∀ s, ∀ x ∈ Ioo (-ε) ε, x ≠ 0 → G k (s, x) ≠ 0) ∧
        (∀ x, |x| ≤ ε / 4 → G k (0, x) = x) ∧
        (∀ s, InjOn (fun x => G k (s, x)) (Icc (-(ε / 4)) (ε / 4))) ∧
        ∀ s, ∀ x ∈ Ioo (-(ε / 4)) (ε / 4), deriv (fun x => G k (s, x)) x ≠ 0 := by
  set d := deriv z 0
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  set L := Complex.log d
  have hLd : Complex.exp L = d := Complex.exp_log hd
  set B := Real.exp |L.re|
  have hB : 0 < B := Real.exp_pos _
  -- near the origin the curve is nearly straight
  have h0b : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith, hb⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((hz.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
      (isOpen_Ioo.mem_nhds h0b)).eventually (Metric.ball_mem_nhds d (half_pos hdn))).and
      (isOpen_Ioo.mem_nhds h0b))
  set ε := min (min ε₀ b) (R / (2 * (B * ‖d‖)))
  have hε : 0 < ε := lt_min (lt_min hε₀ hb) (div_pos hR (by positivity))
  have hεε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hnear : ∀ x ∈ Ioo (-ε) ε, x ∈ Ioo (-b) b ∧ ‖deriv z x - d‖ ≤ ‖d‖ / 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := hball x (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hx.1, hx.2])
    rw [dist_eq_norm] at h1
    exact ⟨h2, le_of_lt h1⟩
  set g : ℝ → ℂ := fun x => z x - (x : ℂ) * d
  have hgd : ∀ x ∈ Ioo (-ε) ε, HasDerivAt g (deriv z x - d) x := fun x hx => by
    have h1 := ((hz.contDiffAt (isOpen_Ioo.mem_nhds (hnear x hx).1)).differentiableAt
      (by simp)).hasDerivAt
    have h2 := (((hasDerivAt_id x).ofReal_comp).mul_const d)
    exact h1.sub (h2.congr_deriv (by simp))
  have hlip : ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε, ‖g y - g x‖ ≤ ‖d‖ / 2 * |y - x| :=
    fun x hx y hy => by
      have h3 := (convex_Ioo (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hgd u hu).hasDerivWithinAt) (fun u hu => (hnear u hu).2) hx hy
      rwa [Real.norm_eq_abs] at h3
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hg : ∀ x ∈ Ioo (-ε) ε, ‖g x‖ ≤ ‖d‖ / 2 * |x| := fun x hx => by
    simpa [g, hz0] using hlip 0 hε0 x hx
  -- the cut
  set β : ℝ → ℝ := fun x =>
    Real.smoothTransition ((x ^ 2 - (ε / 2) ^ 2) / ((ε / 4) ^ 2 - (ε / 2) ^ 2))
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hden : (ε / 4) ^ 2 - (ε / 2) ^ 2 < 0 := by nlinarith
  have hβ1 : ∀ x, |x| ≤ ε / 4 → β x = 1 := fun x hx => Real.smoothTransition.one_of_one_le (by
    rw [one_le_div_of_neg hden]
    nlinarith [sq_abs x, abs_nonneg x])
  have hβ0 : ∀ x, ε / 2 ≤ |x| → β x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x]) hden.le)
  set μ : ℝ × ℝ → ℝ := fun p => 1 - (1 - Real.smoothTransition p.1) * β p.2
  have hμI : ∀ p, μ p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h1 := Real.smoothTransition.nonneg p.1
    have h2 := Real.smoothTransition.le_one p.1
    have h3 : 0 ≤ β p.2 ∧ β p.2 ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    constructor <;> simp only [μ] <;> nlinarith
  have hμs : ContDiff ℝ ∞ μ := contDiff_const.sub ((contDiff_const.sub
    (Real.smoothTransition.contDiff.comp contDiff_fst)).mul (hβs.comp contDiff_snd))
  set Y : ℝ × ℝ → ℂ := fun p => (p.2 : ℂ) * d + (μ p : ℂ) * g p.2
  set τ : ℂ := 2 * Real.pi * Complex.I
  set E : ℤ → ℝ → ℂ := fun k u => Complex.exp ((u : ℂ) * (k * τ) - (1 - (u : ℂ)) * L)
  have hτk : ∀ k : ℤ, Complex.exp ((k : ℂ) * τ) = 1 := fun k =>
    Complex.exp_int_mul_two_pi_mul_I k
  have hYn : ∀ s, ∀ x ∈ Ioo (-ε) ε, ‖d‖ / 2 * |x| ≤ ‖Y (s, x)‖ ∧ ‖Y (s, x)‖ ≤ 2 * ‖d‖ * |x| := by
    intro s x hx
    have h1 : ‖((μ (s, x) : ℝ) : ℂ) * g x‖ ≤ ‖d‖ / 2 * |x| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμI _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hμI _).2).trans (hg x hx)
    have h2 : ‖(x : ℂ) * d‖ = ‖d‖ * |x| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have h3 := norm_sub_le_norm_add ((x : ℂ) * d) (((μ (s, x) : ℝ) : ℂ) * g x)
    have h4 := norm_add_le ((x : ℂ) * d) (((μ (s, x) : ℝ) : ℂ) * g x)
    simp only [Y]
    constructor <;> nlinarith [abs_nonneg x, norm_nonneg d]
  refine ⟨ε, fun k p => E k (μ p) * Y p, fun x => 1 - β x, hε, hεb,
    (continuous_const.sub hβs.continuous), fun x hx => by simp [hβ1 x hx],
    fun x hx => by simp [hβ0 x hx], fun k x => ?_, fun k => ⟨?_, fun s x hx => ?_,
      fun s x hxε hx => ?_, fun x => ?_, fun s => ?_, fun s x hx hx0 => ?_, fun x hx => ?_,
      fun s => ?_, fun s x hx => ?_⟩⟩
  · have h0 : μ (0, x) = 1 - β x := by simp [μ]
    rw [← mul_assoc]
    simp only [E, h0, ← Complex.exp_add, Int.cast_zero, zero_mul, mul_zero]
    congr 1
    ring_nf
  · refine ContDiffOn.mul ?_ ?_
    · exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp ((((Complex.ofRealCLM.contDiff.comp hμs).mul
        contDiff_const)).sub ((contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hμs)).mul
          contDiff_const))).contDiffOn
    · exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).contDiffOn.add
        ((Complex.ofRealCLM.contDiff.comp hμs).contDiffOn.mul
          (((hz.comp contDiff_snd.contDiffOn fun p hp => (hnear _ hp.2).1)).sub
            ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).contDiffOn))
  · have hE : ‖E k (μ (s, x))‖ ≤ B := by
      simp only [E, Complex.norm_exp, B]
      refine Real.exp_le_exp.2 ?_
      have h1 := hμI (s, x)
      simp [τ]
      nlinarith [neg_abs_le L.re, le_abs_self L.re, abs_nonneg L.re, h1.1, h1.2]
    rw [norm_mul]
    calc ‖E k (μ (s, x))‖ * ‖Y (s, x)‖ ≤ B * (2 * ‖d‖ * |x|) :=
          mul_le_mul hE (hYn s x hx).2 (norm_nonneg _) hB.le
      _ < B * (2 * ‖d‖ * (R / (2 * (B * ‖d‖)))) := by
          gcongr
          exact (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩).trans_le (min_le_right _ _)
      _ = R := by field_simp
  · simp [μ, hβ0 x hx, E, Y, g, hτk]
  · simp [μ, E, Y, g, hτk]
  · simp [Y, g, hz0]
  · refine mul_ne_zero (Complex.exp_ne_zero _) (norm_pos_iff.1 ?_)
    exact lt_of_lt_of_le (by positivity) (hYn s x hx).1
  · simp only [μ, hβ1 x hx, Real.smoothTransition.zero, sub_zero, mul_one, sub_self, E, Y,
      Complex.ofReal_zero, zero_mul, one_mul, zero_sub, add_zero, Complex.exp_neg, hLd]
    field_simp
  · intro x hx y hy he
    have hI : ∀ u ∈ Icc (-(ε / 4)) (ε / 4), u ∈ Ioo (-ε) ε ∧ μ (s, u) = Real.smoothTransition s :=
      fun u hu => ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by
        simp [μ, hβ1 u (abs_le.2 hu)]⟩
    obtain ⟨hxI, hxμ⟩ := hI x hx
    obtain ⟨hyI, hyμ⟩ := hI y hy
    simp only [hxμ, hyμ] at he
    have hY := mul_left_cancel₀ (Complex.exp_ne_zero _) he
    simp only [Y, hxμ, hyμ] at hY
    by_contra hne
    have h1 : ((x : ℂ) - y) * d = (Real.smoothTransition s : ℂ) * (g y - g x) := by
      linear_combination hY
    have h2 : |x - y| * ‖d‖ ≤ 1 * (‖d‖ / 2 * |y - x|) := by
      have := congrArg norm h1
      rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s)] at this
      rw [this]
      exact mul_le_mul (Real.smoothTransition.le_one s) (hlip x hxI y hyI) (norm_nonneg _)
        zero_le_one
    rw [abs_sub_comm y x] at h2
    nlinarith [abs_pos.2 (sub_ne_zero.2 hne)]
  · have hxI : x ∈ Ioo (-ε) ε := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set c : ℂ := ((Real.smoothTransition s : ℝ) : ℂ)
    have hev : (fun u => E k (μ (s, u)) * Y (s, u)) =ᶠ[𝓝 x]
        fun u : ℝ => E k (Real.smoothTransition s) * ((u : ℂ) * d + c * g u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      have hμu : μ (s, u) = Real.smoothTransition s := by
        simp [μ, hβ1 u (abs_le.2 ⟨hu.1.le, hu.2.le⟩)]
      simp only [Y, hμu, c]
    have hder : HasDerivAt (fun u : ℝ => E k (Real.smoothTransition s) * ((u : ℂ) * d + c * g u))
        (E k (Real.smoothTransition s) * (d + c * (deriv z x - d))) x :=
      (((((hasDerivAt_id x).ofReal_comp).mul_const d).congr_deriv (by simp)).add
        ((hgd x hxI).const_mul c)).const_mul _
    rw [hev.deriv_eq, hder.deriv]
    refine mul_ne_zero (Complex.exp_ne_zero _) fun h0 => ?_
    have h1 : ‖c * (deriv z x - d)‖ ≤ ‖d‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans
        (hnear x hxI).2
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at h1
    linarith

end Manifold3.SeifertIsotopy
