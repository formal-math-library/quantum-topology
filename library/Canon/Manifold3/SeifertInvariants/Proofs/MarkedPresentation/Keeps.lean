/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.NormalSurfaces.SeifertClass.DirectionSigns
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures
import Canon.Surface.Basic

/-!
# Which generators keep the direction of the fibres

A class carried from the punctured plane by a chart keeps the direction of the fibres, and over an
orientable base every class does.

## Main results

* `NormalSurfaces.SeifertClass.keepsDirection_mapOfEq`: the loops of the chart.
* `NormalSurfaces.SeifertClass.keepsDirection_of_isOfType`: the orientable base.
-/

open Set Topology Manifold3 FundamentalGroup
open Canon.AxisPunctures (complement)
open scoped Manifold ContDiff

namespace NormalSurfaces.SeifertClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {S : SeifertFibration M} {T : Set (ℂ × Circle → M)}
  {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}

/-- A class of a chart keeps the direction. -/
theorem keepsDirection_mapOfEq (o : Manifold.Orientation (𝓡 3) M) (hs : IsRoundSection S T R s)
    {J : ℂ → Quotient S.fibres} (hJ : IsOpenEmbedding J) {n : ℕ} (Jc : C(complement n, R))
    (hJc : ∀ z, (Jc z : Quotient S.fibres) = J z) {z₀ : complement n} {x₀ : directions S T R s}
    (hx₀ : Jc z₀ = directionMap x₀) (a : FundamentalGroup (complement n) z₀) :
    KeepsDirection hs x₀ (mapOfEq Jc hx₀ a) := by
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (toPath a)
  obtain ⟨c, hc⟩ := exists_circleMap q
  have hrep : RepresentsLoop a c := by
    have h := representsLoop_fromPath q c hc
    rwa [show fromPath (Path.Homotopic.Quotient.mk q) = a from congrArg fromPath hq] at h
  exact hs.keepsDirection_of_chart o hJ (hrep.map_of_eq Jc hx₀) fun u => ⟨_, (hJc (c u)).symm⟩

/-- Over an orientable base every class keeps the direction. -/
theorem keepsDirection_of_isOfType (o : Manifold.Orientation (𝓡 3) M)
    (hs : IsRoundSection S T R s) {g : ℕ} (hT : Surface.IsOfType (Quotient S.fibres) g 0 0)
    {x₀ : directions S T R s} (a : FundamentalGroup R (directionMap x₀)) :
    KeepsDirection hs x₀ a := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hT
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  have hU : IsOpen ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ := by
    simp [hP']
  have : IsManifold (𝓡 2) 1 (Surface.standard g) := IsManifold.of_le (n := ∞) (by simp)
  exact hs.keepsDirection_of_orientation o (Surface.standardOrientation g)
    (hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding) a

end NormalSurfaces.SeifertClass
