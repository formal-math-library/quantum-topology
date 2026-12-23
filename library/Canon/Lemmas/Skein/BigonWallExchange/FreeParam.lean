/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.FreeRegion
import Canon.Lemmas.Skein.BigonWallExchange.Param

/-!
# The free regions of an exchange parametrisation

For an exchange parametrisation (`Skein.Bigon.IsExchangeParam`) there is a rectangle of the wall
of the picture, around the two ends of the strands, such that: the rectangle lies in the trace
of the interior of the half-ball; the box at the wall over the rectangle lies in the half-ball
of the picture, as near the wall as one likes; for all small widths no core of the collar of a
germ with the ends of the second system lies in the open box between the middle third and the
wall; and the cores of the collar of the first germ in the free region
(`Skein.Bigon.exchangeFree`) are points of the two strands.

## Main statement

* `Skein.Bigon.IsExchangeParam.exists_rect_free`
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f q : ℝ → ℝ}
  {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ} {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ w : ℝ}

/-- **The rectangle of the wall of an exchange parametrisation and its free regions.**  Let
`(c₃, a₃')` be a germ whose arcs have the end points of the arcs of the second system of an
exchange parametrisation, and `β > 0`.  There are a closed rectangle
`K = [y₀, y₁] × [h₀, h₁]` of the wall with the two ends `(ψ (0, 1), f 0)`, `(ψ (0, -1), f 1)` of
the picture in its interior, `η > 0` and `δ₀ > 0` such that: every point of `K` is a point of
the wall in the interior of the half-ball of the picture; the points of the thickened strip
over `K` at the distance at most `η` from the wall of the picture lie in the part `x₀ ≤ β` of
the half-ball; for every width `δ ≤ δ₀` no core point of the collar of `(c₃, a₃')` lies in the
open box at the wall over `K`; and every core point of the collar of the clamped first germ in
the free region over `K` is a point of one of the two strands, at the distance `τ ≤ 3/4` from
its end, in the leg or the junction (`τ ≤ 1/4`) or the squeeze of the point of the strand over
`x₀ = μ · collarParam δ 1 τ ≤ 231/100`. -/
theorem IsExchangeParam.exists_rect_free
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ w)
    {a₃' : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃')
    (hends : ∀ (j : Fin m₃) (e : Bool), a₃' j (endParam e, 0) = a₃ j (endParam e, 0))
    {β : ℝ} (hβ : 0 < β) :
    ∃ y₀ y₁ h₀ h₁ η δ₀ : ℝ,
      y₀ < min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 ∧
      max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 < y₁ ∧ h₀ < f 0 ∧ f 1 < h₁ ∧
      0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ e ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁, ∃ b h : ℝ, |b| < 3 ∧ |h| < 3 ∧
        e = ((ψ (halfPlanePt 0 b)).2, f h)) ∧
      (∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - wallX r| ≤ η →
        (p.1.2, p.2) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ →
        p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ β})) ∧
      (∀ δ ∈ Ioc 0 δ₀, ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
        core (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k s ∉
          collarWallBox r (Icc y₀ y₁ ×ˢ Icc h₀ h₁)) ∧
      ∀ δ ∈ Ioc 0 δ₀, ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k,
        core (fun i => collarClosed 1 (c₁ i)) (fun j => collarArc δ 1 (clampArc a₁ j)) k s ∈
          exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) →
        (k = Sum.inr ju ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd eu τ ∧
          (τ ≤ 1 / 4 ∨ μu * collarParam δ 1 τ ≤ 231 / 100)) ∨
        (k = Sum.inr jl ∧ ∃ τ ∈ Icc (0 : ℝ) (3 / 4), s = fromEnd el τ ∧
          (τ ≤ 1 / 4 ∨ μl * collarParam δ 1 τ ≤ 231 / 100)) := by
  have hψ := hx.strand.chart
  have hf := hx.strand.height
  obtain ⟨y₀, y₁, h₀, h₁, hy₀, hy₁, hh₀, hh₁, htrace, hnone⟩ :=
    exists_gapRect hψ hf a₃ r ∅ fun j b _ hw => hx.gap j b hw
  have hKc : IsCompact (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨η, hη, hbox⟩ := exists_wallBox_subset_image_standardHalfBall hψ hf hKc htrace hβ
  obtain ⟨δ₃, hδ₃, -, hfree₃⟩ := exists_forall_collar_core_notMem_collarWallBox hg
    hKc.isClosed r fun j e hw => by
      have hpt : endPt a₃' (j, e) = endPt a₃ (j, e) := by
        simp only [endPt, hends]
      rw [hpt]
      rw [hends] at hw
      exact hnone j e (Set.notMem_empty _) hw
  obtain ⟨δ₁, hδ₁, hδ₁1, hfree₁⟩ := exists_forall_collar_core_mem_exchangeFree₁ hx.strand r
    hKc.isClosed fun j e hju hjl hw => by
      obtain ⟨j', e', v, ε, -, hε, hsame⟩ := hx.ends₁ j e hju hjl
      have h0 := hsame 0 ⟨le_rfl, hε.le⟩ 0 (by norm_num)
      rw [mul_zero, fromEnd_zero, fromEnd_zero] at h0
      have hpt : endPt a₁ (j, e) = endPt a₃ (j', e') := by
        simp only [endPt, h0]
      rw [hpt]
      rw [h0] at hw
      exact hnone j' e' (Set.notMem_empty _) hw
  refine ⟨y₀, y₁, h₀, h₁, η, min δ₃ δ₁, hy₀, hy₁, hh₀, hh₁, hη, lt_min hδ₃ hδ₁,
    (min_le_right _ _).trans hδ₁1, htrace, fun p hp hpK => hbox p (by rwa [hx.wall]) hpK,
    fun δ hδ => hfree₃ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩,
    fun δ hδ => hfree₁ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩⟩

end Skein.Bigon
