/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Form
import Canon.Lemmas.Skein.Wall.StrandParam
import Canon.Lemmas.Skein.Wall.CapPiece
import Canon.Lemmas.Skein.Wall.Lengthwise

/-!
# The parametrised form of an exchange of states at a wall of the strip

The members of an exchange of states of the thickened strip are, up to isotopy, the stated
tangles of two parametrisations which are explicit in the half-ball of the picture of the
exchange: the first has the two standard strands there, and the second has the standard cap as
an affine window of one of its bands.  This file has the structure which records such a pair;
it is the interface between the tangles of an exchange and the germs in normal form
(`Skein.Bigon.IsWallExchangeForm`).

## Main definitions

* `Skein.Bigon.IsExchangeParam`: the parametrised form of an exchange at the wall `r`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- **The parametrised form of an exchange of states at a wall of the strip.**  The system
`(c₁, a₁)` is a parametrisation of a tangle of the strip whose part in the half-ball of the
picture `(ψ, f)`, at the wall `r`, is the two standard strands, the rectangles `ju`, `jl`
leaving their ends `eu`, `el` along the upper and the lower strand, at the speed `20`.  The
system `(c₃, a₃)` is a parametrisation which, along the window `s₀ + w x`, `0 ≤ x ≤ 1`, of its
component `k₃`, is the standard cap `capPiece ψ f q`, for the parameters `q` of `[-9/10, 9/10]`
exactly, that is as far as `x₀ = 3/2 + (9/10)² = 231/100` (the cap is on the two strands from
`x₀ = 9/4` on); it has no other core point in the part `x₀ ≤ 231/100` of the half-ball; off
this part each of the two systems runs along the other; its ends are, up to the speed,
identically ends of `(c₁, a₁)`, and the ends of `(c₁, a₁)` other than the two of the picture
are ends of it.  The ends of `(c₃, a₃)` on the wall are in order, and each of them is below and
before the two ends of the strands or above and after them. -/
structure IsExchangeParam (r : Bool) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ)
    (f q : ℝ → ℝ) {n₁ m₁ n₃ m₃ : ℕ} (c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ju jl : Fin m₁) (eu el : Bool)
    (μu μl : ℝ) (k₃ : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ) : Prop where
  /-- The first system is a parametrisation with the two standard strands in the picture. -/
  strand : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl
  /-- The upper strand is run through at the speed `20`: its part `x₀ ≤ 5/2` is the part of
  its rectangle up to the distance `1/8` from the end. -/
  speed_upper : μu = 20
  /-- The lower strand is run through at the speed `20`. -/
  speed_lower : μl = 20
  /-- The picture is at the wall `r`. -/
  wall : ((ψ 0).1 : ℝ) = wallX r
  /-- The second system is a parametrisation of a tangle of the strip. -/
  param₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃
  /-- The lengthwise parameter of the cap is smooth. -/
  smooth : ContDiff ℝ ∞ q
  /-- The lengthwise parameter of the cap increases. -/
  deriv_pos : ∀ x, 0 < deriv q x
  /-- The window starts on the upper strand, exactly at `x₀ = 231/100`. -/
  left : q 0 = -(9 / 10)
  /-- The window stops on the lower strand, exactly at `x₀ = 231/100`. -/
  right : q 1 = 9 / 10
  /-- The speed of the window does not vanish. -/
  speed : w ≠ 0
  /-- The window consists of interior parameters of the component `k₃`. -/
  window_mem : ∀ x ∈ Icc (0 : ℝ) 1, s₀ + w * x ∈ interior (coreDom (n := n₃) (m := m₃) k₃)
  /-- The cap is an affine window of the component `k₃`. -/
  window : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    Sum.elim c₃ a₃ k₃ (s₀ + w * x, t) = capPiece ψ f q (x, t)
  /-- The window holds a little beyond its two ends, where the cap runs on along the two
  strands. -/
  margin : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Icc (-ρ) (1 + ρ), ∀ t ∈ Icc (-1 : ℝ) 1,
    Sum.elim c₃ a₃ k₃ (s₀ + w * x, t) = capPiece ψ f q (x, t)
  /-- No other core point of the second system in the part `x₀ ≤ 231/100` of the half-ball. -/
  zone₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
    core c₃ a₃ k s ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
    ∃ x ∈ Icc (0 : ℝ) 1, SameParam k k₃ s (s₀ + w * x)
  /-- Off the part `x₀ ≤ 231/100` of the half-ball and off the walls, the first system runs
  along the second. -/
  runs₁ : ∀ k, ∀ s ∈ coreDom (n := n₁) (m := m₁) k,
    core c₁ a₁ k s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
    (core c₁ a₁ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
    RunsAlongAt c₁ a₁ c₃ a₃ k s
  /-- Off the part `x₀ ≤ 231/100` of the half-ball and off the walls, the second system runs
  along the first. -/
  runs₃ : ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
    core c₃ a₃ k s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
    (core c₃ a₃ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
    RunsAlongAt c₃ a₃ c₁ a₁ k s
  /-- Every end of the second system is, up to the speed, identically an end of the first. -/
  ends₃ : ∀ (j : Fin m₃) (e : Bool), ∃ (j' : Fin m₁) (e' : Bool) (v ε : ℝ), 0 < v ∧ 0 < ε ∧
    ∀ τ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a₃ j (fromEnd e τ, t) = a₁ j' (fromEnd e' (v * τ), t)
  /-- Every end of the first system, except the two of the picture, is, up to the speed,
  identically an end of the second. -/
  ends₁ : ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
    ∃ (j' : Fin m₃) (e' : Bool) (v ε : ℝ), 0 < v ∧ 0 < ε ∧
      ∀ τ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
        a₁ j (fromEnd e τ, t) = a₃ j' (fromEnd e' (v * τ), t)
  /-- The ends of the second system on the wall of the picture are in order. -/
  ordered : IsWallOrdered a₃ (wallX r)
  /-- Each end of the second system on the wall of the picture is below and before the two
  ends of the strands, or above and after them. -/
  gap : ∀ (j : Fin m₃) (b : Bool), ((a₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r →
    ((a₃ j (Skein.endParam b, 0)).2 < f 0 ∧ (a₃ j (Skein.endParam b, 0)).1.2 <
        min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2) ∨
      (f 1 < (a₃ j (Skein.endParam b, 0)).2 ∧
        max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 <
          (a₃ j (Skein.endParam b, 0)).1.2)

end Skein.Bigon
