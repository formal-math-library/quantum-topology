/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.GSpace.SmallObject

/-!
# Points of free `G`-cell complexes are closed

## Main results

* `Supplements.isClosedT1Inclusion_of_transfiniteCompositions`: relative cell complexes of closed
  embeddings into Hausdorff spaces are closed embeddings, with closed points outside their images.
* `TopGSpace.IsFreeCellComplex.t1Space`: the points of a free `G`-cell complex are closed.
-/

universe u w

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty DeltaGeneratedQuillen Topology

namespace Supplements

/-- In a chain of spaces that takes colimits at limit steps, and whose successor steps are closed T1
inclusions, every transition is one. -/
theorem isClosedT1Inclusion_map_of_succ {J : Type u} [LinearOrder J] [SuccOrder J] [OrderBot J]
    [WellFoundedLT J] {F : J ⥤ TopCat.{u}} [F.IsWellOrderContinuous]
    (hF : ∀ j, ¬IsMax j → IsClosedT1Inclusion (F.map (homOfLE (Order.le_succ j))).hom) (j i : J)
    (hij : i ≤ j) : IsClosedT1Inclusion (F.map (homOfLE hij)).hom := by
  induction j using SuccOrder.limitRecOn generalizing i with
  | isMin j hj =>
    obtain rfl := hj.eq_of_le hij
    rw [show F.map (homOfLE hij) = 𝟙 _ from F.map_id _]
    exact isClosedT1Inclusion_id
  | succ j hj ih =>
    rcases Order.le_succ_iff_eq_or_le.1 hij with rfl | h
    · rw [show F.map (homOfLE hij) = 𝟙 _ from F.map_id _]
      exact isClosedT1Inclusion_id
    · rw [show F.map (homOfLE hij) = F.map (homOfLE h) ≫ F.map (homOfLE (Order.le_succ j)) from
        F.map_comp _ _]
      exact (hF j hj).comp (ih i h)
  | isSuccLimit j hj ih =>
    rcases eq_or_lt_of_le hij with rfl | h
    · rw [show F.map (homOfLE hij) = 𝟙 _ from F.map_id _]
      exact isClosedT1Inclusion_id
    · have : Nonempty (Set.Iio j) := ⟨⟨i, h⟩⟩
      exact isClosedT1Inclusion_ι_of_chain (F.isColimitOfIsWellOrderContinuous j hj)
        (fun a b hab => ih b.1 b.2 a.1 hab) ⟨i, h⟩

/-- **A relative cell complex** of closed embeddings into Hausdorff spaces is a closed embedding,
and the points outside its image are closed. -/
theorem isClosedT1Inclusion_of_transfiniteCompositions {α : Type w} {A B : α → TopCat.{u}}
    {g : ∀ a, A a ⟶ B a} (hg : ∀ a, IsClosedEmbedding (g a).hom) [∀ a, T2Space (B a)]
    {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : (coproducts.{u} (ofHoms g)).pushouts.transfiniteCompositions.{u} f) :
    IsClosedT1Inclusion f.hom := by
  rw [transfiniteCompositions_iff] at hf
  obtain ⟨J, _, _, _, _, ⟨h⟩⟩ := hf
  have := h.isWellOrderContinuous
  have hF := isClosedT1Inclusion_map_of_succ (F := h.F) fun j hj =>
    isClosedT1Inclusion_of_attachCells hg ((nonempty_attachCells_iff _ _).2 (h.map_mem j hj)).some
  have hι := isClosedT1Inclusion_ι_of_chain h.isColimit (fun a b hab => hF b a hab) ⊥
  rw [← h.fac]
  exact hι.comp (isClosedT1Inclusion_homeomorph (TopCat.homeoOfIso h.isoBot.symm))

end Supplements

open Supplements in
/-- **The points of a free `G`-cell complex are closed**, for a compact Hausdorff group. -/
theorem TopGSpace.IsFreeCellComplex.t1Space {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {E : TopGSpace G}
    (h : IsFreeCellComplex G E) : T1Space E.obj.V := by
  have (n : ℕ) : T2Space ((toSpace G).obj ((translation G).obj
      (TopCat.of (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))))) :=
    inferInstanceAs (T2Space (G × ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
  refine ⟨fun x => (isClosedT1Inclusion_of_transfiniteCompositions isClosedEmbedding_freeCell
    (transfiniteCompositions_pushouts_coproducts_map (fun n => freeCell G n)
      (fun n => (toSpace G).map (freeCell G n)) (toSpace G) id (fun _ => Iso.refl _) _
        ((exists_relativeCellComplex_iff (fun n => freeCell G n) _).1 h))).2 x ?_⟩
  rintro ⟨y, -⟩
  exact PEmpty.elim y
