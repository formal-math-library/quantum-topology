/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Skein.TangleRelations

/-!
# Skein triples of the strip which are standing upward in a ball

The members of a skein triple of stated tangles of the strip have parametrisations which are
standard inside the ball of the triple and run along each other outside it.  This file states
that position once, for the three parametrisations together, with all transversals in the ball
standing *upward*.

## Main definitions

* `Skein.Bigon.stdRibbon`: the ribbons of the three standard pictures of a skein triple.
* `Skein.Bigon.IsStandingTriple φ c a σ`: the parametrisations `(c k, a k)` with the states `σ k`
  are standing upward in the ball `φ`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

/-- The ribbons of the standard pictures of a skein triple. -/
def stdRibbon : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![ribbonCrossing, ribbonASmoothing, ribbonBSmoothing]

/-- The parametrisations `(c k, a k)`, `k = 0, 1, 2`, with the states `σ k`, are those of the
members of a skein triple which are STANDING UPWARD in the ball `φ`: inside the ball the bands
are the standard ribbons, every transversal which meets the ball is the standing segment
`t ↦ φ (q + (t / 4) e₃)` over a point `q` (in the plane `q₂ = 0` for the two smoothings), outside
the ball the three systems run along each other and are the same sets, and the labelled ends
agree. -/
def IsStandingTriple (φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ) {n m : Fin 3 → ℕ}
    (c : ∀ k, Fin (n k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : ∀ k, Fin (m k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (σ : ∀ k, Fin (m k) → Bool → ℤˣ) : Prop :=
  (∀ k, bandSystemSet (c k) (a k) ∩ φ '' standardBall = φ '' (stdRibbon k ∩ standardBall)) ∧
  (IsCrossStrip (c 0) φ overRibbon ∨ IsArcCrossStrip (a 0) φ overRibbon) ∧
  (IsCrossStrip (c 0) φ underRibbon ∨ IsArcCrossStrip (a 0) φ underRibbon) ∧
  (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
    Sum.elim (c k) (a k) x (s, t) ∈ φ '' standardBall →
    ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ φ '' standardBall) ∧
  (∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
    core (c k) (a k) x s ∉ φ '' standardBall →
    (core (c k) (a k) x s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      RunsAlongAt (c k) (a k) (c l) (a l) x s) ∧
  (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
    core (c k) (a k) x s ∈ φ '' standardBall →
    ∃ q ∈ standardBall, (k ≠ 0 → q 2 = 0) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (c k) (a k) x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]) ∧
  (∀ k, bandSystemSet (c 0) (a 0) \ φ '' standardBall =
    bandSystemSet (c k) (a k) \ φ '' standardBall) ∧
  ∀ k, bandEnds (a 0) (σ 0) = bandEnds (a k) (σ k)

end Bigon

end Skein
