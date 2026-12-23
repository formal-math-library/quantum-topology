import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cut-off functions on a strip

The function `1 / (1 + exp (θ w))` tends to one to the left and to zero to the right, exponentially,
on every horizontal strip that contains none of its poles.  Polynomials in it give partitions of one
into three functions, of which two are multiples of a given polynomial.

## Main definitions

* `RefinedNotions.StateContinuation.cutOff`

## Main results

* `RefinedNotions.StateContinuation.exists_norm_cutOff_le`
* `RefinedNotions.StateContinuation.exists_partition`
-/

noncomputable section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace RefinedNotions.StateContinuation

/-- The function `1 / (1 + exp (θ w))`. -/
def cutOff (θ w : ℂ) : ℂ :=
  (1 + exp (θ * w))⁻¹

theorem cutOff_sub_one {θ w : ℂ} (h : 1 + exp (θ * w) ≠ 0) :
    cutOff θ w - 1 = -exp (θ * w) * cutOff θ w := by
  rw [cutOff]
  field_simp
  ring

/-- The modulus of a sum with one is comparable to the sum of the moduli. -/
theorem exists_le_norm_one_add_exp {θ : ℂ} (hθ : 0 < θ.re) {R : ℝ}
    (h0 : ∀ w : ℂ, |w.im| ≤ R → 1 + exp (θ * w) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, |w.im| ≤ R →
      c * (1 + ‖exp (θ * w)‖) ≤ ‖1 + exp (θ * w)‖ := by
  set T : ℝ := (|θ.im| * R + 2) / θ.re with hT
  obtain ⟨c, hc, hle⟩ := ((isCompact_Icc (a := -T) (b := T)).reProdIm
    (isCompact_Icc (a := -R) (b := R))).exists_forall_le' (a := 0)
    (f := fun w => ‖1 + exp (θ * w)‖ / (1 + ‖exp (θ * w)‖))
    (Continuous.continuousOn ((by fun_prop : Continuous fun w : ℂ => ‖1 + exp (θ * w)‖).div
      (by fun_prop) fun w => by positivity)) fun w hw => by
      have := norm_pos_iff.2 (h0 w (abs_le.2 hw.2))
      positivity
  have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  refine ⟨min c (1 / 2), by positivity, fun w hw => ?_⟩
  have hn : ‖exp (θ * w)‖ = Real.exp (θ.re * w.re - θ.im * w.im) := by rw [norm_exp, mul_re]
  have him : |θ.im * w.im| ≤ |θ.im| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hx := norm_nonneg (exp (θ * w))
  have hmin : min c (1 / 2) * (1 + ‖exp (θ * w)‖) ≤ 1 / 2 * (1 + ‖exp (θ * w)‖) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  rcases le_or_gt |w.re| T with h | h
  · have := hle w ⟨abs_le.1 h, abs_le.1 hw⟩
    rw [le_div_iff₀ (by positivity)] at this
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans this
  · rw [hT, div_lt_iff₀ hθ] at h
    rcases lt_abs.1 (show T < |w.re| by rwa [hT, div_lt_iff₀ hθ]) with h' | h'
    · have h4 : 3 ≤ ‖exp (θ * w)‖ := by
        rw [hn]
        refine h3.trans (Real.exp_le_exp.2 ?_)
        rw [hT, div_lt_iff₀ hθ] at h'
        linarith [le_abs_self (θ.im * w.im)]
      have h5 : ‖exp (θ * w)‖ ≤ ‖1 + exp (θ * w)‖ + 1 := by
        simpa using norm_sub_le (1 + exp (θ * w)) 1
      linarith
    · have h4 : 3 * ‖exp (θ * w)‖ ≤ 1 := by
        rw [hn]
        have h5 : Real.exp (θ.re * w.re - θ.im * w.im) ≤ Real.exp (-2) := by
          refine Real.exp_le_exp.2 ?_
          rw [hT, div_lt_iff₀ hθ] at h'
          linarith [neg_abs_le (θ.im * w.im)]
        rw [Real.exp_neg] at h5
        calc _ ≤ 3 * (Real.exp 2)⁻¹ := by linarith
          _ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            exact h3
      have h5 : 1 ≤ ‖1 + exp (θ * w)‖ + ‖exp (θ * w)‖ := by
        simpa using norm_sub_le (1 + exp (θ * w)) (exp (θ * w))
      linarith

/-- The cut-off function decays to the right and tends to one to the left. -/
theorem exists_norm_cutOff_le {θ : ℂ} (hθ : 0 < θ.re) {R : ℝ}
    (h0 : ∀ w : ℂ, |w.im| ≤ R → 1 + exp (θ * w) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ R →
      ‖cutOff θ w‖ ≤ C * Real.exp (-θ.re * max w.re 0) ∧
        ‖cutOff θ w - 1‖ ≤ C * Real.exp (-θ.re * max (-w.re) 0) := by
  obtain ⟨c, hc, hle⟩ := exists_le_norm_one_add_exp hθ h0
  set B : ℝ := |θ.im| * R
  refine ⟨c⁻¹ * Real.exp B, by positivity, fun w hw => ?_⟩
  have hn : ‖exp (θ * w)‖ = Real.exp (θ.re * w.re - θ.im * w.im) := by rw [norm_exp, mul_re]
  have him : |θ.im * w.im| ≤ B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hB : 0 ≤ B := (abs_nonneg _).trans him
  have hx := norm_nonneg (exp (θ * w))
  have h1 : ‖cutOff θ w‖ ≤ c⁻¹ * (1 + ‖exp (θ * w)‖)⁻¹ := by
    rw [cutOff, norm_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (hle w hw)
  refine ⟨h1.trans ?_, ?_⟩
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine inv_le_of_inv_le₀ (Real.exp_pos _) ?_
    rw [← Real.exp_neg]
    rcases le_total w.re 0 with h | h
    · rw [max_eq_right h]
      calc _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := by rw [Real.exp_zero]; linarith
    · rw [max_eq_left h]
      calc _ ≤ ‖exp (θ * w)‖ := by
            rw [hn]
            exact Real.exp_le_exp.2 (by linarith [le_abs_self (θ.im * w.im)])
        _ ≤ _ := by linarith
  · rw [cutOff_sub_one (h0 w hw), norm_mul, norm_neg]
    calc _ ≤ ‖exp (θ * w)‖ * (c⁻¹ * (1 + ‖exp (θ * w)‖)⁻¹) := mul_le_mul_of_nonneg_left h1 hx
      _ = c⁻¹ * (‖exp (θ * w)‖ * (1 + ‖exp (θ * w)‖)⁻¹) := by ring
      _ ≤ c⁻¹ * (Real.exp B * Real.exp (-θ.re * max (-w.re) 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← Real.exp_add]
        rcases le_total w.re 0 with h | h
        · rw [max_eq_left (by linarith)]
          have h2 : ‖exp (θ * w)‖ ≤ Real.exp (B + -θ.re * -w.re) := by
            rw [hn]
            exact Real.exp_le_exp.2 (by linarith [neg_abs_le (θ.im * w.im)])
          nlinarith [Real.exp_pos (B + -θ.re * -w.re)]
        · rw [max_eq_right (by linarith)]
          have h2 : 1 ≤ Real.exp (B + -θ.re * 0) := Real.one_le_exp (by linarith)
          nlinarith
      _ = _ := by ring

/-- **A partition of one** by polynomials in a variable `σ`: the first function vanishes to the
order `n` at `0` and at `1`, the others are multiples of `p` that vanish to this order at `1` and at
`0`. -/
theorem exists_partition {p : Polynomial ℂ} (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) (n : ℕ) :
    ∃ a b c : Polynomial ℂ, ∀ σ : ℂ, a.eval σ * (σ ^ n * (σ - 1) ^ n) +
      (b.eval σ * (σ - 1) ^ n * p.eval σ + c.eval σ * σ ^ n * p.eval σ) = 1 := by
  have hc : ∀ (q : Polynomial ℂ) (x : ℂ), q.eval x ≠ 0 →
      IsCoprime (Polynomial.X - Polynomial.C x) q := fun q x h =>
    (Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.2
      (mt Polynomial.dvd_iff_isRoot.1 h)
  obtain ⟨a, d, had⟩ := ((hc p 0 h0).pow_left (m := n)).mul_left ((hc p 1 h1).pow_left (m := n))
  obtain ⟨b, c, hbc⟩ := (hc (Polynomial.X - Polynomial.C 0) 1 (by simp)).pow (m := n) (n := n)
  refine ⟨a, d * b, d * c, fun σ => ?_⟩
  have h2 := congrArg (Polynomial.eval σ) had
  have h3 := congrArg (Polynomial.eval σ) hbc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, sub_zero] at h2 h3 ⊢
  linear_combination h2 + d.eval σ * p.eval σ * h3

end RefinedNotions.StateContinuation

end
