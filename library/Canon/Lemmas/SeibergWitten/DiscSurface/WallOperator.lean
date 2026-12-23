/-
Operators of order one on strips between walls.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Operators with walls

In suitable coordinates the linearised equation along the surface of a holomorphic disc is an
equation with walls behind the edges of the page. A wall ends at a zero of a field. Before it ends
there is a barrier: a part of the wall with so large coefficients that what happens behind it is not
seen from the page.

## Main definitions

* `SeibergWitten.DiscSurface.IsWallOperator`: operators with walls behind two edges.
* `SeibergWitten.DiscSurface.IsBarrier`: barriers in the wall on the left.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The operator with the coefficients `A`, `A'`, `C` is `M (I ∂₁ + N ∂_I + S)`. Here `M` and `N`
are near `1` and the sign `τ`, and equal to them between the edges `re z = 0` and `re z = ℓ`, and
`S` has walls behind the edges. -/
structure IsWallOperator (K κ ℓ r τ : ℝ) (p q : ℂ) (V : Set ℂ) (B : Set ℝ) (m c : ℂ → ℝ)
    (A A' C : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  abs_sign : |τ| = 1
  exists_factors : ∃ (M N : ℂ → ℂ) (S : ℂ → ℂ →L[ℝ] ℂ), ContDiffOn ℝ ∞ M V ∧ ContDiffOn ℝ ∞ N V ∧
    ContDiffOn ℝ ∞ S V ∧ IsWalled K κ ℓ r p q V B m c S ∧ ∀ z ∈ V,
      ‖M z - 1‖ ≤ 1 / 8 ∧ ‖N z - τ‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N z I‖ ≤ K ∧
      (z.re ∈ Icc 0 ℓ → M z = 1 ∧ N z = τ) ∧
      ∀ b, A z b = M z * (I * b) ∧ A' z b = M z * (N z * b) ∧ C z b = M z * S z b

/-- Behind the left edge the wall with the coefficient `m` has a barrier of height `a` between `x₁`
and `x₀`, and from there on it has no layer `B`. -/
structure IsBarrier (a r : ℝ) (V : Set ℂ) (B : Set ℝ) (m : ℂ → ℝ) (x₀ x₁ : ℝ) : Prop where
  le : x₁ ≤ x₀
  nonpos : x₀ ≤ 0
  disjoint : Disjoint B (Iio x₀)
  le_integral (z : ℂ) (hz : z ∈ V) : a ≤ ∫ x in x₁..x₀, m (x + z.im * I)
  log_le_integral (z : ℂ) (hz : z ∈ V) : Real.log r⁻¹ ≤ ∫ x in x₁..0, m (x + z.im * I)

end SeibergWitten.DiscSurface
