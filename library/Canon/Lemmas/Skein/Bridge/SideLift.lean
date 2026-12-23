/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Bridge.Defs

/-!
# The core points of the bands of a crossing in the chart of its ball

Let a family of bands `b` of a manifold meet the ball of a chart `φ : ℝ³ → M` in the standard
crossing, the two bands of the crossing being lengthwise pieces of the bands `b i₁` and `b i₂`.
This file reads the cores of the bands in the chart: a core point of `b` in the ball lies on one
of the two arms of the crossing.

## Main definitions

* `Skein.Bridge.planarDet σ s`: the determinant of the two partial derivatives at `(s, 0)` of a
  map `σ` of the plane of parameters into space and of the third basis vector.

## Main results

* `Skein.Bridge.core_mem_ball_cases`: the core points of `b` in the ball.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Bridge

/-- The planar determinant of a map `σ` of the plane of parameters into space at the point
`(s, 0)`: the determinant of its two partial derivatives and of the third basis vector.  For a
map into the plane `z = 0` it is the Jacobian determinant of the map into that plane. -/
def planarDet (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![fderiv ℝ σ (s, 0) (1, 0), fderiv ℝ σ (s, 0) (0, 1), EuclideanSpace.single 2 (1 : ℝ)]

/-- A number of absolute value `1` has square `1`. -/
theorem mul_self_eq_one_of_abs_eq_one {e : ℝ} (he : |e| = 1) : e * e = 1 := by
  rcases (abs_eq (zero_le_one' ℝ)).1 he with h | h <;> rw [h] <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- **The core points of the bands in the ball.**  Let the bands `b` meet the ball of the chart
`φ` in the standard crossing, whose two bands are lengthwise pieces of `b i₁` and `b i₂`.  A
core point of `b` which is the image of a point `p` of the ball lies on the core of the upper
or of the lower band of the crossing, at the corresponding parameter. -/
theorem core_mem_ball_cases (hb : IsBandFamily J b) (hinj : InjOn φ standardBall)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {j : Fin n} {τ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (h : b j (τ, 0) = φ p) :
    (j = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ m : ℤ, τ = t₁ + c₁ * x + m ∧ p = overStrip (x, 0)) ∨
      (j = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ m : ℤ, τ = t₂ + c₂ * y + m ∧ p = underStrip (y, 0)) := by
  have hmem : b j (τ, 0) ∈ bandSet b ∩ φ '' standardBall :=
    ⟨⟨j, τ, 0, by simp, rfl⟩, ⟨p, hp, h.symm⟩⟩
  rw [hinter] at hmem
  obtain ⟨p', ⟨hp'c, hp'b⟩, hp'⟩ := hmem
  obtain rfl : p' = p := hinj hp'b hp (hp'.trans h)
  have he₁0 : e₁ ≠ 0 := fun h0 => by simp [h0] at he₁
  have he₂0 : e₂ ≠ 0 := fun h0 => by simp [h0] at he₂
  rcases hp'c with ⟨hy, hz⟩ | ⟨hx, hz⟩
  · left
    have hx3 : p' 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hp 0)
    have hs : 4 * p' 1 ∈ Icc (-1 : ℝ) 1 := by
      have := abs_le.1 hy
      constructor <;> linarith [this.1, this.2]
    have hov : overStrip (p' 0, 4 * p' 1) = p' := by
      ext k
      fin_cases k
      · simp [overStrip]
      · simp [overStrip]
      · simpa [overStrip] using hz.symm
    have h1 := hover (p' 0) hx3 (4 * p' 1) hs
    rw [hov, ← h] at h1
    obtain ⟨hij, ht, k, hk⟩ := hb.2.2.2.1 i₁ j (t₁ + c₁ * p' 0) (e₁ * (4 * p' 1)) τ 0 (by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs) (by simp) h1
    have hp1 : p' 1 = 0 := by
      rcases mul_eq_zero.1 ht with h0 | h0
      · exact absurd h0 he₁0
      · linarith
    refine ⟨hij.symm, p' 0, hx3, k, hk, ?_⟩
    conv_lhs => rw [← hov]
    rw [hp1, mul_zero]
  · right
    have hy3 : p' 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hp 1)
    have hs : 4 * p' 0 ∈ Icc (-1 : ℝ) 1 := by
      have := abs_le.1 hx
      constructor <;> linarith [this.1, this.2]
    have hun : underStrip (p' 1, 4 * p' 0) = p' := by
      ext k
      fin_cases k
      · simp [underStrip]
      · simp [underStrip]
      · simpa [underStrip] using hz.symm
    have h1 := hunder (p' 1) hy3 (4 * p' 0) hs
    rw [hun, ← h] at h1
    obtain ⟨hij, ht, k, hk⟩ := hb.2.2.2.1 i₂ j (t₂ + c₂ * p' 1) (e₂ * (4 * p' 0)) τ 0 (by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs) (by simp) h1
    have hp0 : p' 0 = 0 := by
      rcases mul_eq_zero.1 ht with h0 | h0
      · exact absurd h0 he₂0
      · linarith
    refine ⟨hij.symm, p' 1, hy3, k, hk, ?_⟩
    conv_lhs => rw [← hun]
    rw [hp0, mul_zero]

end Skein.Bridge
