/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Bands over a disc with sides glued in thirds

When boundary circles of the disc with bands `Surface.BandModel.loneCarrier` are glued
(`Surface.IsCircleGluing`), the image of the model in the glued space is a disc `D₀` with maps
`b j` of the unit square, the images of the bands, which are no longer embedded bands: the side
`s = 0` of a *glued* band is divided into three thirds; its middle third lies on the disc, and
its last third is the first third of the side `s = 0` of the glued band `σ j`, which may be the
same band.  This file fixes that configuration; cutting every band into three thirds turns it
into a disc with embedded bands again.

This file contains the definition only.

## Main definitions

* `Surface.IsBandGluing D₀ b G σ`: the maps `b j` of the unit square are embedded bands over the
  compact simply connected set `D₀`, attached along their sides `t = 0` and `t = 1`, except that
  the sides `s = 0` of the bands `j ∈ G` are glued in thirds as above.
-/

open Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {J : Type*}

/-- **Bands over a disc with sides glued in thirds.**  The set `D₀` is compact and simply
connected; two points `b j (s, t)` and `b j' (s', t')` of the bands coincide exactly when they
have the same index and coordinates, or `j ∈ G`, `j' = σ j`, `s = s' = 0` and `t`, `t'` differ
by `2 / 3`; the point `b j (s, t)` lies in `D₀` exactly when `t = 0` or `t = 1`, or `j ∈ G`,
`s = 0` and `1 / 3 ≤ t ≤ 2 / 3`.  The map `σ` is an involution of `G`. -/
structure IsBandGluing (D₀ : Set X) (b : J → C(unitInterval × unitInterval, X)) (G : Set J)
    (σ : J → J) : Prop where
  isCompact : IsCompact D₀
  isSimplyConnected : IsSimplyConnected D₀
  mapsTo : ∀ j ∈ G, σ j ∈ G
  involutive : ∀ j ∈ G, σ (σ j) = j
  apply_eq_apply_iff : ∀ (j j' : J) (p p' : unitInterval × unitInterval), b j p = b j' p' ↔
    (j = j' ∧ p = p') ∨
    (j ∈ G ∧ j' = σ j ∧ p.1 = 0 ∧ p'.1 = 0 ∧
      ((p'.2 : ℝ) = p.2 + 2 / 3 ∨ (p.2 : ℝ) = p'.2 + 2 / 3))
  apply_mem_iff : ∀ (j : J) (p : unitInterval × unitInterval), b j p ∈ D₀ ↔ p.2 = 0 ∨ p.2 = 1 ∨
    (j ∈ G ∧ p.1 = 0 ∧ 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3)

end Surface
