/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Kauffman.SmoothingStrip
import Canon.Skein.TangleRelations

/-!
# Surgery on the bands of a tangle at a crossing of standing ribbons: the vocabulary

A smoothing of a crossing of a tangle is swept out by bands which are obtained from the bands of
the tangle by surgery: the bands are cut at the four ports of the crossing, and the four loose
ends are joined in pairs by the two turning ribbons of the smoothing.  This file fixes the
vocabulary of the construction.

## Main definitions

* `Skein.RibbonSurgery.portRibbon d`, `Skein.RibbonSurgery.turnRibbon d d'`: the standing ribbon
  along a half-axis, and the standing ribbon over the rounded corner joining two half-axes.
* `Skein.RibbonSurgery.IsPieceSystem J R ℓ mate ρ`: finitely many strips `R p`, of lengths
  `ℓ p`, some of whose ends are mated in pairs, which fit together to a system of bands.
* `Skein.RibbonSurgery.IsRibbonCut c a φ e k τ ε lam L π`: the four strips along which the bands
  `c`, `a` leave the crossing in the ball of the chart `φ`.
* `Skein.RibbonSurgery.IsSurgeryPieces I c a B T R ℓ mate ρ`: a system of pieces sweeping out
  the set `T`, each piece being a lengthwise piece of a band of `c`, `a` or lying in `B`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KauffmanSphere (axis)
open KRel

/-! ### The standing ribbons of the pictures -/

/-- The standing ribbon along the half-axis of direction `axis d`, parametrised outwards:
`portRibbon d (r, σ)` is the point at distance `r` on the half-axis, at height `σ / 4`.  For
`1 ≤ r` these are the four ends of the two ribbons of the standard crossing. -/
def portRibbon (d : Fin 4) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 * (axis d).1, p.1 * (axis d).2, p.2 / 4]

/-- The standing ribbon over the rounded corner which comes in along the half-axis of direction
`axis d` and goes out along the half-axis of direction `axis d'`: for `θ ≤ -√2` the point
`turnRibbon d d' (θ, σ)` is `portRibbon d (-θ, σ)`, and for `√2 ≤ θ` it is
`portRibbon d' (θ, σ)`. -/
def turnRibbon (d d' : Fin 4) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(smoothAbs p.1 - p.1) / 2 * (axis d).1 + (smoothAbs p.1 + p.1) / 2 * (axis d').1,
    (smoothAbs p.1 - p.1) / 2 * (axis d).2 + (smoothAbs p.1 + p.1) / 2 * (axis d').2, p.2 / 4]

/-! ### Systems of pieces -/

section Pieces

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {P : Type*}

/-- The lengthwise position of an end of a piece: `0` for the first end `(p, false)` and the
length `ℓ p` for the second end `(p, true)`. -/
def endPos (ℓ : P → ℝ) (e : P × Bool) : ℝ :=
  if e.2 then ℓ e.1 else 0

/-- A piece read from one of its ends, inwards: from the first end as it is, from the second end
backwards, with the same transversals. -/
def endChart (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (e : P × Bool) (q : ℝ × ℝ) : M :=
  if e.2 then R e.1 (ℓ e.1 - q.1, q.2) else R e.1 q

/-- The strips `R p : [0, ℓ p] × [-1, 1] → M` form a *system of pieces* with the mating `mate`
of their ends.  Two mated ends continue each other: read from the two ends, the two strips are
the two halves of one smooth strip, with the same transversals.  The strips are immersed, and
two points of the strips coincide only at mated ends.  A point of a strip lies on the boundary
of `M` exactly when it lies on an end without a mate.  At the other points the strips extend
smoothly beyond their long edges. -/
structure IsPieceSystem (R : P → ℝ × ℝ → M) (ℓ : P → ℝ) (mate : P × Bool → Option (P × Bool))
    (ρ : ℝ) : Prop where
  /-- The margin is positive. -/
  rho_pos : 0 < ρ
  /-- The strips are longer than the margin. -/
  rho_lt : ∀ p, ρ < ℓ p
  /-- No end is its own mate. -/
  mate_ne : ∀ e e', mate e = some e' → e' ≠ e
  /-- Mating is symmetric. -/
  mate_symm : ∀ e e', mate e = some e' → mate e' = some e
  /-- The strips are smooth. -/
  contMDiffOn : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (R p) (Icc 0 (ℓ p) ×ˢ Icc (-1) 1)
  /-- At a mated end a strip is smooth on both sides of the end. -/
  contMDiffOn_endChart : ∀ e e', mate e = some e' →
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (endChart R ℓ e) (Ioo (-ρ) ρ ×ˢ Icc (-1) 1)
  /-- Mated ends continue each other, with the same transversals. -/
  join : ∀ e e', mate e = some e' → ∀ x t, |x| < ρ → |t| ≤ 1 →
    endChart R ℓ e' (x, t) = endChart R ℓ e (-x, t)
  /-- The strips are immersed. -/
  injective_mfderivWithin : ∀ p, ∀ z ∈ Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1,
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (R p) (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) z)
  /-- Two points of the strips coincide only at mated ends. -/
  inj : ∀ p q x y t t', x ∈ Icc 0 (ℓ p) → y ∈ Icc 0 (ℓ q) → t ∈ Icc (-1 : ℝ) 1 →
    t' ∈ Icc (-1 : ℝ) 1 → R p (x, t) = R q (y, t') →
    t = t' ∧ ((p = q ∧ x = y) ∨
      ∃ β γ, mate (p, β) = some (q, γ) ∧ x = endPos ℓ (p, β) ∧ y = endPos ℓ (q, γ))
  /-- The boundary points of the strips are the points of the ends without a mate. -/
  mem_boundary_iff : ∀ p, ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1,
    (R p (x, t) ∈ J.boundary M ↔ ∃ β, mate (p, β) = none ∧ x = endPos ℓ (p, β))
  /-- Off the boundary the strips extend smoothly beyond their long edges. -/
  exists_extension : ∀ p, ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1, R p (x, t) ∉ J.boundary M →
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ R' O ∧
      ∀ q ∈ O, |q.2| ≤ 1 → R p q = R' q

end Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-! ### The outside of a crossing of standing ribbons -/

/-- **The four strips which leave a crossing.**  The bands `c`, `a` of a tangle cross in the
ball of the chart `φ`, and the strip which leaves the crossing at the port `d` (the point at
distance `9/4` on the half-axis of direction `axis d`) is the band `k d`, run through from the
parameter `τ d` in the direction `ε d = ±1` at unit speed: near the port it is the standing
ribbon along the half-axis, run through at speed `1 / lam d`, with the transverse sign `e d`.
The strip has length `L d`; it ends at an end of an arc (`π d = none`), or it comes back to the
crossing at the port `d'` (`π d = some d'`), and is then the strip of the port `d'` run through
backwards.  The strips of different ports have no common parameters, except those of a strip
and its reverse; they are outside the ball except near their ends at the ports; and they
contain all points outside the ball of the cores of the bands that pass through the ball. -/
structure IsRibbonCut (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (e : Fin 4 → ℝ) (k : Fin 4 → Fin n ⊕ Fin m)
    (τ ε lam L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)) : Prop where
  /-- The transverse signs are signs. -/
  abs_e : ∀ d, |e d| = 1
  /-- The directions are signs. -/
  abs_eps : ∀ d, |ε d| = 1
  /-- The inverse speeds at the ports are positive. -/
  lam_pos : ∀ d, 0 < lam d
  /-- Near its port a strip is the standing ribbon along the half-axis. -/
  start : ∀ d ξ t, |ξ| ≤ 3 * lam d / 4 → |t| ≤ 1 →
    Sum.elim c a (k d) (τ d + ε d * ξ, t) = φ (portRibbon d (9 / 4 + ξ / lam d, e d * t))
  /-- The parameters of a strip are parameters of its band. -/
  mem_coreDom : ∀ d ξ, -(3 * lam d / 4) ≤ ξ → ξ ≤ L d →
    τ d + ε d * ξ ∈ coreDom (n := n) (m := m) (k d)
  /-- A strip is longer than its part in the ball. -/
  lt_len : ∀ d, 3 * lam d / 4 < L d
  /-- A strip which does not come back ends at an end of an arc. -/
  terminal : ∀ d, π d = none →
    ∃ j, k d = Sum.inr j ∧ (τ d + ε d * L d = 0 ∨ τ d + ε d * L d = 1)
  /-- A strip which comes back is the strip of the port of return, run through backwards. -/
  returns : ∀ d d', π d = some d' → d' ≠ d ∧ π d' = some d ∧ k d' = k d ∧ ε d' = -ε d ∧
    L d' = L d ∧ 3 * lam d / 4 + 3 * lam d' / 4 < L d ∧
    SameParam (k d) (k d) (τ d') (τ d + ε d * L d)
  /-- Two strips have a common parameter only if they are equal or reverse to each other. -/
  sameParam : ∀ d d' ξ ξ', ξ ∈ Icc 0 (L d) → ξ' ∈ Icc 0 (L d') →
    SameParam (k d) (k d') (τ d + ε d * ξ) (τ d' + ε d' * ξ') →
    (d = d' ∧ ξ = ξ') ∨ (π d = some d' ∧ ξ' = L d - ξ)
  /-- A strip is in the ball near its port and near its port of return only. -/
  mem_ball_iff : ∀ d ξ, ξ ∈ Icc 0 (L d) →
    (core c a (k d) (τ d + ε d * ξ) ∈ φ '' standardBall ↔
      ξ ≤ 3 * lam d / 4 ∨ ∃ d', π d = some d' ∧ L d - 3 * lam d' / 4 ≤ ξ)
  /-- The cores of the bands through the ball are, outside the ball, covered by the strips. -/
  cover : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, (∃ d, k d = x) →
    core c a x s ∉ φ '' standardBall →
    ∃ d ξ, ξ ∈ Icc 0 (L d) ∧ SameParam x (k d) s (τ d + ε d * ξ)
  /-- The other bands miss the ball. -/
  spectator : ∀ x, (∀ d, k d ≠ x) → ∀ s ∈ coreDom (n := n) (m := m) x,
    core c a x s ∉ φ '' standardBall
  /-- A transversal lies in the ball or outside it. -/
  mem_ball_iff_core : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
    (Sum.elim c a x (s, t) ∈ φ '' standardBall ↔ core c a x s ∈ φ '' standardBall)

/-! ### The pieces of a surgery -/

/-- **The pieces of a surgery.**  The strips `R p` form a system of pieces of the thickened
surface which sweeps out the set `T`; every piece is a lengthwise piece, run through at speed
`±1` with the same transversals, of a band of the tangle `c`, `a`, or it lies in the set `B`;
every point outside `B` of the cores of the tangle lies on a piece; and the ends without mates
of the pieces are the ends of the arcs of the tangle, with the same transversal variable. -/
structure IsSurgeryPieces (I : ModelWithCorners ℝ E H)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (B T : Set (S × ℝ)) {P : Type*}
    (R : P → ℝ × ℝ → S × ℝ) (ℓ : P → ℝ) (mate : P × Bool → Option (P × Bool)) (ρ : ℝ) :
    Prop where
  /-- The strips form a system of pieces. -/
  isPieceSystem : IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) R ℓ mate ρ
  /-- The pieces sweep out the set `T`. -/
  iUnion_image : ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) = T
  /-- A piece is a lengthwise piece of a band of the tangle, or lies in `B`. -/
  old_or_mem : ∀ p, (∃ (k : Fin n ⊕ Fin m) (τ ε : ℝ), |ε| = 1 ∧
      (∀ x ∈ Icc 0 (ℓ p), τ + ε * x ∈ coreDom (n := n) (m := m) k) ∧
      ∀ x t, R p (x, t) = Sum.elim c a k (τ + ε * x, t)) ∨
    ∀ x ∈ Icc 0 (ℓ p), ∀ t ∈ Icc (-1 : ℝ) 1, R p (x, t) ∈ B
  /-- Every point outside `B` of the cores of the tangle lies on a piece. -/
  cover : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∉ B →
    ∃ p, ∃ x ∈ Icc 0 (ℓ p), IsLengthwisePieceAt (Sum.elim c a k) (R p) s x
  /-- An end without a mate is an end of an arc of the tangle. -/
  free_end : ∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
    R e.1 (endPos ℓ e, t) = a j (if η then 1 else 0, t)
  /-- Every end of an arc of the tangle is an end without a mate of a piece. -/
  end_free : ∀ (j : Fin m) (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
    R e.1 (endPos ℓ e, t) = a j (if η then 1 else 0, t)

end RibbonSurgery

end Skein
