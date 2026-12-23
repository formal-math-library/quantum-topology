/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Steps

/-!
# Tangency points of a family of cores with the wall

The part of a tangency event of a family of germs of tangles (`Skein.KRel.IsWallTangency`) which
is read on the shadows of the cores near the point of tangency, together with the slope of the
core there.  It is what general position of the shadows delivers; the two remaining clauses of
`Skein.KRel.IsWallTangency`, on the heights of the wall points, are obtained afterwards by
vertical motions, which do not change it.

## Main definitions

* `Skein.KRel.IsWallTangencyPoint`: at the time `u₀` the cores of the family have one
  nondegenerate tangency with the wall, at the parameter `s₀` of the component `k`.

## Main results

* `Skein.KRel.IsWallTangency.isWallTangencyPoint`,
  `Skein.KRel.IsWallTangencyPoint.isWallTangency`: a tangency event is a tangency point with
  good position at the other times and distinct heights at the time of the event.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- At the time `u₀` the cores of the family have one nondegenerate tangency with the wall, at
the interior parameter `s₀` of the component `k`, where the core is neither horizontal nor
vertical and crosses the wall with nonzero speed in time, and no other tangency. -/
structure IsWallTangencyPoint (o : Manifold.Orientation I S) (W : Set S)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    {n m : ℕ} (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (u₀ : ℝ) (k : Fin n ⊕ Fin m) (s₀ : ℝ) : Prop where
  /-- The time is strictly inside the family. -/
  mem : u₀ ∈ Ioo (0 : ℝ) 1
  /-- The parameter of the tangency is an interior parameter of the core. -/
  mem_dom : s₀ ∈ interior (coreDom (n := n) (m := m) k)
  /-- The tangency lies over the chart. -/
  mem_source : (core (C u₀) (A u₀) k s₀).1 ∈ e.source
  /-- The point of tangency is a wall point. -/
  wall : e (core (C u₀) (A u₀) k s₀).1 0 = 0
  /-- The core is tangent to the wall there. -/
  tangent : deriv (fun s => e (core (C u₀) (A u₀) k s).1 0) s₀ = 0
  /-- The tangency is nondegenerate along the core. -/
  deriv2 : deriv (deriv fun s => e (core (C u₀) (A u₀) k s).1 0) s₀ ≠ 0
  /-- The core is not horizontal at the tangency. -/
  slope : deriv (fun s => (core (C u₀) (A u₀) k s).2) s₀ ≠ 0
  /-- The core is not vertical at the tangency: its shadow moves along the wall. -/
  shadow : deriv (fun s => e (core (C u₀) (A u₀) k s).1 1) s₀ ≠ 0
  /-- The core crosses the wall with nonzero speed in time. -/
  speed : deriv (fun u => e (core (C u) (A u) k s₀).1 0) u₀ ≠ 0
  /-- There is no other tangency at this time. -/
  unique : ∀ e' ψ', IsWallChart o W e' ψ' → ∀ k', ∀ s ∈ coreDom (n := n) (m := m) k',
    (core (C u₀) (A u₀) k' s).1 ∈ e'.source → e' (core (C u₀) (A u₀) k' s).1 0 = 0 →
    deriv (fun s' => e' (core (C u₀) (A u₀) k' s').1 0) s = 0 → SameParam k k' s₀ s

variable {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {n m : ℕ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} {u₀ : ℝ}
  {k : Fin n ⊕ Fin m} {s₀ : ℝ}

/-- The point of a tangency event is a tangency point. -/
theorem IsWallTangency.isWallTangencyPoint (h : IsWallTangency o W e C A u₀ k s₀) :
    IsWallTangencyPoint o W e C A u₀ k s₀ :=
  ⟨h.mem, h.mem_dom, h.mem_source, h.wall, h.tangent, h.deriv2, h.slope, h.shadow, h.speed,
    h.unique⟩

/-- A tangency point of a family whose cores are in good position at the other times and have
distinct heights on the wall at the time of the tangency is a tangency event. -/
theorem IsWallTangencyPoint.isWallTangency (h : IsWallTangencyPoint o W e C A u₀ k s₀)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → IsCoreGood o W (C u) (A u))
    (hheights : HasDistinctWallHeights W (C u₀) (A u₀)) : IsWallTangency o W e C A u₀ k s₀ :=
  ⟨h.mem, h.mem_dom, hgood, hheights, h.mem_source, h.wall, h.tangent, h.deriv2, h.slope,
    h.shadow, h.speed, h.unique⟩

end Skein.KRel
