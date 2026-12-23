/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.DividedArc
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartIso
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Elements
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# The points of a graph that isotopies fix

Isotopies of a part of a composite are chosen to fix the base points, the points above the middles
of the strata and the coupons.

## Main definitions

* `Supplements.GraphHQFT.core`: the points in the interior.
* `Supplements.GraphHQFT.posts`: the points above the middles of the strata and on the coupons.
* `Supplements.GraphHQFT.anchors`: all such points that isotopies fix.
-/

open Set Topology Function HQFT Manifold RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : GGraph X x)

/-- The points above the middles of the strata. -/
def middles : Set P.space.W :=
  ⋃ s, P.graph.rise s (1 / 2, 1 / 2) '' Icc 0 1

/-- The points of the interior that isotopies fix: the base points, the points above the middles of
the strata and the thickened coupons. -/
def core : Set P.space.W :=
  P.points ∪ middles P ∪ ⋃ c, P.graph.coupon c '' box

theorem isClosed_middles : IsClosed (middles P) :=
  isClosed_iUnion_of_finite fun s => (isCompact_Icc.image_of_continuousOn
    ((P.graph.continuousOn_thick s).comp (by fun_prop)
      fun z hz => ⟨by norm_num, by norm_num, by linarith [hz.1], hz.2⟩)).isClosed

theorem isClosed_core : IsClosed (core P) := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact (P.finite_points.isClosed.union (isClosed_middles P)).union (isClosed_iUnion_of_finite
    fun c => (hb.image_of_continuousOn (P.graph.continuousOn_thick (.inr c))).isClosed)

theorem core_notMem_boundary {w : P.space.W} (hw : w ∈ core P) :
    w ∉ (𝓡∂ (2 + 1)).boundary P.space.W := by
  have key : ∀ s, ∀ p ∈ box, (∀ r, s = .inl r → p.2.1 = 1 / 2) →
      P.graph.thick s p ∉ (𝓡∂ (2 + 1)).boundary P.space.W := fun s p hp hs h => by
    cases s with
    | inl r =>
      obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_arc r
      obtain ⟨e, -, he⟩ := (H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1.1 h
      rw [hs r rfl] at he
      cases e <;> norm_num [level] at he
    | inr c =>
      obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon c
      obtain ⟨e, he, -⟩ := (H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1.1 h
      exact he
  obtain (hw | hw) | hw := hw
  · exact (GGraph.disjoint_points hw subset_rfl).1
  · obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hw
    exact key s _ ⟨by norm_num, by norm_num, by linarith [hz.1], hz.2⟩ fun _ _ => rfl
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hw
    exact key (.inr c) p hp fun _ h => (Sum.inr_ne_inl h).elim

/-- The points above the middles of the strata and the points of the coupons. -/
def posts : Set P.space.W :=
  middles P ∪ ⋃ c, P.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})

theorem isClosed_posts : IsClosed (posts P) := by
  refine (isClosed_middles P).union (isClosed_iUnion_of_finite fun c => ?_)
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)).image_of_continuousOn
    ((P.graph.continuousOn_thick (.inr c)).mono RibbonGraph.square_subset)).isClosed

/-- The base points, the points above the middles of the strata, the points of the coupons and those
of the graph on the boundary. -/
def anchors : Set P.space.W :=
  basePoints P ∪ posts P ∪ P.graph.support ∩ (𝓡∂ (2 + 1)).boundary P.space.W

theorem anchors_subset : anchors P ⊆ core P ∪ (𝓡∂ (2 + 1)).boundary P.space.W := by
  rintro w (((h | h) | h | h) | ⟨-, h⟩)
  · exact .inr (P.space.range_union.subset
      (h.imp (fun ⟨m, _, h⟩ => ⟨m, h⟩) fun ⟨m, _, h⟩ => ⟨m, h⟩))
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · obtain ⟨c, h⟩ := mem_iUnion.1 h
    exact .inl (.inr (mem_iUnion.2 ⟨c, image_mono RibbonGraph.square_subset h⟩))
  · exact .inr h

end Supplements.GraphHQFT
