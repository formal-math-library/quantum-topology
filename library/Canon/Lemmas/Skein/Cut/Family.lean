/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleLift

/-!
# Cutting a surface into a family of pieces: lifts and labellings

A surface `S` is cut along a wall curve `c` into pieces `S₀ f`, which come with maps
`χ f : S₀ f → S`; the pieces form a dependent family, so that one surface cut open along an arc,
the faces of a triangulation and the two halves of a bigon are all instances.  A stated tangle of
`S` that crosses the wall `c × ℝ` vertically and transversally is cut into stated tangles of the
pieces, one for every choice of states on the segments in which it meets the wall.  This file
contains the definitions.

## Main definitions

* `Skein.StatedTangle.IsCutLift χ T T₀`: the stated tangles `T₀ f` of the pieces are a lift of
  the stated tangle `T`.
* `Skein.wallEnds c T`: the points of a stated tangle over the wall.
* `Skein.wallLabels χ c T₀`: the states of the ends on the wall of stated tangles of the pieces.
* `Skein.IsWallLabelling W Λ`: `Λ` gives every point of `W` one state, constant on segments.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
  {F : Type*} {S₀ : F → Type u} [∀ f, TopologicalSpace (S₀ f)] [∀ f, ChartedSpace H (S₀ f)]

variable [IsManifold I ∞ S] [∀ f, IsManifold I ∞ (S₀ f)]

/-- The family `T₀` of stated tangles of the pieces is a *lift* of the stated tangle `T` of `S`
along the maps `χ f`: `Skein.StatedTangle.IsFaceLift` for pieces that need not be copies of one
surface.  The band set of each `T₀ f` is the preimage of that of `T`, the ends over the boundary
of `S` keep their states, and two ends glued to each other carry the same state. -/
def StatedTangle.IsCutLift (χ : ∀ f, S₀ f → S) (T : StatedSurfaceTangle I S)
    (T₀ : ∀ f, StatedSurfaceTangle I (S₀ f)) : Prop :=
  (∀ f, (T₀ f).1.1 = Prod.map (χ f) id ⁻¹' T.1.1) ∧
  (∀ f l, ∀ p : S₀ f × ℝ, χ f p.1 ∈ I.boundary S →
    (p ∈ (T₀ f).1.2 l ↔ (χ f p.1, p.2) ∈ T.1.2 l)) ∧
  ∀ f g l, ∀ (p : S₀ f × ℝ) (q : S₀ g × ℝ), χ f p.1 = χ g q.1 → p.2 = q.2 →
    (p ∈ (T₀ f).1.2 l ↔ q ∈ (T₀ g).1.2 l)

/-- The *wall ends* of a stated tangle: its points over the wall. -/
def wallEnds (c : Set S) (T : StatedSurfaceTangle I S) : Set (S × ℝ) :=
  {p | p ∈ T.1.1 ∧ p.1 ∈ c}

/-- The states of the ends on the wall of a family of pieces, read in `S × ℝ`: the points over
the wall that come from an end with the state `l` of one of the pieces. -/
def wallLabels (χ : ∀ f, S₀ f → S) (c : Set S) (T₀ : ∀ f, StatedSurfaceTangle I (S₀ f)) :
    ℤˣ → Set (S × ℝ) :=
  fun l => {q | q.1 ∈ c ∧ ∃ f, ∃ y : S₀ f, χ f y = q.1 ∧ (y, q.2) ∈ (T₀ f).1.2 l}

/-- `Λ` is a *labelling* of the set `W`: every point of `W` has exactly one state, and the sets
of the states are closed (so that a state is constant on every segment of `W`). -/
def IsWallLabelling (W : Set (S × ℝ)) (Λ : ℤˣ → Set (S × ℝ)) : Prop :=
  (∀ l, Λ l ⊆ W) ∧ (∀ p ∈ W, ∃! l, p ∈ Λ l) ∧ ∀ l, IsClosed (Λ l)

end Skein
