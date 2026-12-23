import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights

/-!
# Products of Weil numbers

## Main results

* `WebsterWilliamson.disjoint_isWeilNumber`
-/

open StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

/-- Numbers of weights at most `a` and `b` do not have the product `q ^ c`, if `a + b < 2 * c`. -/
theorem disjoint_isWeilNumber {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {q : ℕ}
    (hq : 1 < q) {a b : ℤ} {c : ℕ} (h : a + b < 2 * c) :
    Disjoint {α : K | ∃ u ≤ a, IsWeilNumber q u α}
      {α : K | ∃ β ∈ {β | ∃ u ≤ b, IsWeilNumber q u β}, β * α = q ^ c} := by
  refine Set.disjoint_left.2 fun α ⟨u, hu, h₁⟩ ⟨β, ⟨u', hu', h₂⟩, hβ⟩ ↦ ?_
  have hα : α ≠ 0 := right_ne_zero_of_mul (hβ.trans_ne (pow_ne_zero _ (by norm_cast; lia)))
  obtain rfl := (eq_mul_inv_iff_mul_eq₀ hα).2 hβ
  have := eq_of_isWeilNumber hq h₂ (isWeilNumber_pow_mul (by lia) (isWeilNumber_inv h₁) c)
  lia

end WebsterWilliamson
