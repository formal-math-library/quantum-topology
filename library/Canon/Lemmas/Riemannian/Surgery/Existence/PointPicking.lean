/-
Perelman's choice of an almost maximal point.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Point picking

In the contradiction arguments for canonical neighbourhoods one replaces a point of large
curvature by a point near it whose curvature is within a fixed factor of the largest one in its
own rescaled neighbourhood. The neighbourhoods are given here by costs `D i` (distance, backward
time) and radii `r i` that shrink geometrically when the curvature grows by the factor `c`.

* `Riemannian.Surgery.exists_almost_max`: such a point exists, and the total cost of reaching it
  is the geometric series of the radii.
-/

namespace Riemannian.Surgery

/-- **Point picking.** Let `Q x₀ > 0`, let each cost `D i` satisfy the triangle inequality, and let
each radius `r i q ≥ 0` shrink by the factor `θ i < 1` when `q` grows by the factor `c > 1`. If `Q`
is bounded where every cost from `x₀` is at most `r i (Q x₀) / (1 - θ i)`, then some such `y` has
`Q y ≥ Q x₀` and `Q ≤ c Q y` where every cost from `y` is at most `r i (Q y)`. -/
theorem exists_almost_max {P ι : Type*} (Q : P → ℝ) (D : ι → P → P → ℝ) (r : ι → ℝ → ℝ)
    (θ : ι → ℝ) {c B : ℝ} {x₀ : P} (hc : 1 < c)
    (htri : ∀ i x y z, D i x z ≤ D i x y + D i y z) (hrefl : ∀ i x, D i x x ≤ 0)
    (hθ : ∀ i, θ i < 1) (hr0 : ∀ i q, 0 < q → 0 ≤ r i q)
    (hr : ∀ i q q', 0 < q → c * q ≤ q' → r i q' ≤ θ i * r i q) (h₀ : 0 < Q x₀)
    (hB : ∀ y, (∀ i, D i x₀ y ≤ r i (Q x₀) / (1 - θ i)) → Q y ≤ B) :
    ∃ y, Q x₀ ≤ Q y ∧ (∀ i, D i x₀ y ≤ r i (Q x₀) / (1 - θ i)) ∧
      ∀ z, (∀ i, D i y z ≤ r i (Q y)) → Q z ≤ c * Q y := by
  set S : Set ℝ := {q | ∃ y, Q y = q ∧ Q x₀ ≤ Q y ∧
    ∀ i, D i x₀ y + r i (Q y) / (1 - θ i) ≤ r i (Q x₀) / (1 - θ i)}
  have hsum : ∀ {y}, Q x₀ ≤ Q y →
      (∀ i, D i x₀ y + r i (Q y) / (1 - θ i) ≤ r i (Q x₀) / (1 - θ i)) →
      ∀ i, D i x₀ y ≤ r i (Q x₀) / (1 - θ i) := fun {y} hy h i => by
    have := div_nonneg (hr0 i (Q y) (h₀.trans_le hy)) (sub_nonneg.2 (hθ i).le)
    linarith [h i]
  have hne : S.Nonempty := ⟨Q x₀, x₀, rfl, le_rfl, fun i => by linarith [hrefl i x₀]⟩
  have hbdd : BddAbove S := ⟨B, by
    rintro q ⟨y, rfl, hy, h⟩
    exact hB y (hsum hy h)⟩
  have hpos : 0 < sSup S := h₀.trans_le (le_csSup hbdd ⟨x₀, rfl, le_rfl,
    fun i => by linarith [hrefl i x₀]⟩)
  obtain ⟨_, ⟨y, rfl, hy, h⟩, hlt⟩ := exists_lt_of_lt_csSup hne (div_lt_self hpos hc)
  refine ⟨y, hy, hsum hy h, fun z hz => le_of_not_gt fun hgt => ?_⟩
  have hy0 := h₀.trans_le hy
  have hcy : Q y ≤ c * Q y := le_mul_of_one_le_left hy0.le hc.le
  have hzS : Q z ∈ S := by
    refine ⟨z, rfl, by linarith, fun i => ?_⟩
    have h1 : 0 < 1 - θ i := sub_pos.2 (hθ i)
    have h2 := div_le_div_of_nonneg_right (hr i (Q y) (Q z) hy0 hgt.le) h1.le
    have h3 : r i (Q y) + θ i * r i (Q y) / (1 - θ i) = r i (Q y) / (1 - θ i) := by
      field_simp
      ring
    linarith [htri i x₀ y z, hz i, h i]
  have := le_csSup hbdd hzS
  rw [div_lt_iff₀ (by linarith)] at hlt
  nlinarith

end Riemannian.Surgery
