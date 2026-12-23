/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface

/-!
# Tiles of a marked surface

## Main definitions

* `FurtherTheory.GraphHQFT.Tiles`: disjoint squares around the marked points of a surface.
-/

open HQFT FurtherTheorems.GraphHQFT
open scoped Manifold

universe v'

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **Tiles** around the marked points of a surface: their second coordinate runs in the direction
of the marked point, and they reverse the orientation at a point of sign `+`. -/
structure Tiles (M : MarkedSurface X x) where
  /-- The tile around a marked point. -/
  tile : M.marks → ℝ × ℝ → M.M
  isTile : ∀ a, IsTile M.toPointedClosedManifold (M.sign a) (tile a)
  tile_mark : ∀ a, tile a (1 / 2, 0) = a
  tile_direction : ∀ a, SameRay ℝ
    (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (tile a) (1 / 2, 0) ((0, 1) : ℝ × ℝ))
    (show EuclideanSpace ℝ (Fin 2) from (M.direction a).someVector)
  tile_disjoint : Pairwise fun a b => Disjoint (tile a '' unitTile) (tile b '' unitTile)
  tile_basepoints : ∀ a, Disjoint (tile a '' unitTile) M.basepoints

end FurtherTheory.GraphHQFT
