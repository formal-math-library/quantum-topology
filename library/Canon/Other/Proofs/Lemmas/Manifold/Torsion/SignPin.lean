import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-!
# The sign of a torsion from its values on a line

A torsion that is a sign times a positive monomial times a function `F` on a line, `F` behaving
like a positive power of the parameter near zero, has that sign fixed by the sign of the
sign-refined real torsion and that of the first order term.
-/

noncomputable section

open Filter Topology

namespace Canon.BasedChainComplex

/-- The sign times that of the real torsion, from the leading terms on the line of a component
that has linking number one with `n` others. -/
theorem sign_mul_eq_of_line {n : ℕ} {t₀ k : ℝ} {ε : ℤˣ} {τ F G : ℝ → ℝ}
    (hlim : ∀ᶠ x in 𝓝[>] 0, 0 < -(-1 : ℝ) ^ n * t₀ * τ x)
    (hτ : ∀ᶠ x in 𝓝[>] 0, τ x = ((ε : ℤ) : ℝ) * Real.exp (k * x) * F x)
    (hF : ∀ᶠ x in 𝓝[>] 0, F x * (Real.exp (x / 2) - Real.exp (-(x / 2))) =
      (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ n * G x)
    (hG : ContinuousAt G 0) (hG₀ : G 0 = 1) :
    (SignType.sign t₀ : ℤ) * (ε : ℤ) = (-1) ^ (n + 1) := by
  have hGpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < G x :=
    nhdsWithin_le_nhds (hG.eventually (eventually_gt_nhds (by rw [hG₀]; exact one_pos)))
  obtain ⟨x, h₁, h₂, h₃, hg, hx : 0 < x⟩ :=
    (hlim.and (hτ.and (hF.and (hGpos.and self_mem_nhdsWithin)))).exists
  have hs : 0 < Real.exp (x / 2) - Real.exp (-(x / 2)) :=
    sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have hFx : 0 < F x := pos_of_mul_pos_left (h₃ ▸ mul_pos (pow_pos hs n) hg) hs.le
  rw [h₂] at h₁
  have key : 0 < -(-1 : ℝ) ^ n * t₀ * ((ε : ℤ) : ℝ) := by
    have hpos := mul_pos (Real.exp_pos (k * x)) hFx
    refine pos_of_mul_pos_left (b := Real.exp (k * x) * F x) ?_ hpos.le
    linarith
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases n.even_or_odd with hn | hn <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, hn.neg_one_pow,
      pow_succ] at key ⊢
  all_goals first
    | rw [sign_pos (show 0 < t₀ by linarith)]; norm_num
    | rw [sign_neg (show t₀ < 0 by linarith)]; norm_num

end Canon.BasedChainComplex

end
