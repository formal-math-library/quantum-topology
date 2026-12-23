/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.Basic

/-!
# Collapses of boundary intervals to points

For a set `P` on the boundary of a surface and a subset `P₀` with one point in each component of
`P` a collapse is a smooth family `Φ w` of self-maps of the surface, from the identity, which
keeps each component of `P`, is injective and orientation-preserving off `P`, sends directions
transverse to the boundary to transverse directions, and at `w = 1` carries `P` into `P₀` and the
complement of `P` bijectively onto the complement of `P₀`.

## Main definitions

* `Skein.IsIntervalCollapse o P P₀ Φ`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The family `Φ` collapses the set `P` of the boundary to the subset `P₀` of its points. -/
structure IsIntervalCollapse (o : Manifold.Orientation (𝓡∂ 2) S) (P P₀ : Set S)
    (Φ : ℝ → S → S) : Prop where
  /-- The family is smooth in the time and the point. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S => Φ p.1 p.2
  /-- It starts at the identity. -/
  map_zero : ∀ x, Φ 0 x = x
  /-- The marked set lies on the boundary. -/
  subset_boundary : P ⊆ (𝓡∂ 2).boundary S
  /-- The points to which it collapses are marked. -/
  subset : P₀ ⊆ P
  /-- There is at most one of them in a component of the marked set. -/
  eq_of_mem_component : ∀ p ∈ P₀, ∀ q ∈ P₀, q ∈ connectedComponentIn P p → q = p
  /-- They stay. -/
  map_eq_self : ∀ w, ∀ p ∈ P₀, Φ w p = p
  /-- Marked points stay in their components. -/
  mapsTo_component : ∀ w, ∀ x ∈ P, Φ w x ∈ connectedComponentIn P x
  /-- The boundary and the interior are kept. -/
  mem_boundary_iff : ∀ w x, Φ w x ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary S
  /-- Off the marked set the maps are injective. -/
  injOn : ∀ w, InjOn (Φ w) Pᶜ
  /-- Off the marked set they preserve the orientation. -/
  preservesAt : ∀ w, ∀ x ∉ P, o.PreservesAt o (Φ w) x
  /-- Directions transverse to the boundary go to transverse directions. -/
  transverse : ∀ w, ∀ x ∈ (𝓡∂ 2).boundary S, ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ≠ 0 →
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) (Φ w) x v) 0 ≠ 0
  /-- At the end the marked set has gone into the points. -/
  map_one_mem : ∀ x ∈ P, Φ 1 x ∈ P₀
  /-- At the end the complement of the marked set covers that of the points. -/
  bijOn : BijOn (Φ 1) Pᶜ P₀ᶜ

namespace IsIntervalCollapse

variable {o : Manifold.Orientation (𝓡∂ 2) S} {P P₀ : Set S} {Φ : ℝ → S → S}

/-- Each map of a collapse is smooth. -/
theorem contMDiff_left (h : IsIntervalCollapse o P P₀ Φ) (w : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Φ w) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- Marked points go to marked points. -/
theorem mapsTo (h : IsIntervalCollapse o P P₀ Φ) (w : ℝ) : MapsTo (Φ w) P P :=
  fun x hx => connectedComponentIn_subset _ _ (h.mapsTo_component w x hx)

end IsIntervalCollapse

end Skein
