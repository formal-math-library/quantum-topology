/-
Rational expressions and the roots of unity `exp (π i / 2 r)`.
-/
import Canon.Lemmas.FurtherTheory.ShadowLinkRational
import Canon.Topology.ThreeManifold.Shadow.Basic

/-!
# Rational expressions and the roots of unity `exp (π i / 2 r)`

A rational function is known from its values at the numbers `exp (π i / 2 r)`, of which there are
infinitely many.

## Main results

* `FurtherTheory.IsRationalExpr.eventually_eq_zero`: infinitely many zeros.
* `tendsto_exp_cofinite`: the roots of unity are infinitely many.
-/

noncomputable section

open Filter Topology Real FurtherTheory

/-- A rational function with infinitely many zeros vanishes. -/
theorem FurtherTheory.IsRationalExpr.eventually_eq_zero {f : ℂ → ℂ} (hf : IsRationalExpr f)
    (h : ∃ᶠ a in cofinite, f a = 0) : ∀ᶠ a in cofinite, f a = 0 := by
  obtain ⟨J, hJ⟩ := hf
  rcases eq_or_ne J 0 with rfl | h0
  · exact hJ.mono fun a ha => ha.trans (RatFunc.eval_zero _ a)
  · obtain ⟨a, h1, h2, h3, h4⟩ := (h.and_eventually (hJ.and
      ((eventually_eval₂_ne_zero (RatFunc.num_ne_zero h0)).and
        (eventually_eval₂_ne_zero J.denom_ne_zero)))).exists
    exact absurd (h2.symm.trans h1) (div_ne_zero h3 h4)

/-- The square of the variable put into a rational function. -/
theorem FurtherTheory.isRationalExpr_eval_sq (J : RatFunc ℚ) :
    IsRationalExpr fun a => J.eval (algebraMap ℚ ℂ) (a ^ 2) := by
  have h (P : Polynomial ℚ) : IsRationalExpr fun a => P.eval₂ (algebraMap ℚ ℂ) (a ^ 2) := by
    simp only [Polynomial.eval₂_eq_sum_range, eq_ratCast]
    exact .sum _ fun i _ => (IsRationalExpr.const _).mul ((IsRationalExpr.id.pow 2).pow i)
  exact (h J.num).div (h J.denom)

/-- The roots of unity `exp (π i / 2 r)` are infinitely many. -/
theorem tendsto_exp_cofinite :
    Tendsto (fun r : ℕ => Complex.exp (π * Complex.I / (2 * r))) atTop cofinite := by
  have him : ∀ r : ℕ, (π * Complex.I / (2 * r)).im = π / (2 * r) := fun r => by
    have : π * Complex.I / (2 * r) = ((π / (2 * r) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h0 : ∀ r : ℕ, 0 ≤ π / (2 * r) ∧ π / (2 * r) ≤ π := fun r => by
    refine ⟨by positivity, ?_⟩
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [pi_nonneg]
    · have : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
      exact div_le_self pi_nonneg (by linarith)
  refine Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite fun r s h => ?_
  have h1 := congrArg Complex.im (Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by rw [him]; linarith [(h0 r).1, pi_pos]) (by rw [him]; exact (h0 r).2)
    (by rw [him]; linarith [(h0 s).1, pi_pos]) (by rw [him]; exact (h0 s).2) h)
  rw [him, him] at h1
  simpa [div_eq_mul_inv, pi_ne_zero] using h1
