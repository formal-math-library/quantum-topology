/-
The parts of a stack on the plane annulus.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertionNode
import Canon.Lemmas.Links5.Proofs.StringNet.NearImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStackGraph

/-!
# The parts of a stack on the plane annulus

The stack of two topological graphs on the plane annulus consists of the two graphs, pushed inwards
and outwards, and of nodes between them.

## Main results

* `Links5.StringNet.planeStack_near_inner`, `Links5.StringNet.planeStack_near_node`,
  `Links5.StringNet.planeStack_near_outer`: the parts of a stack.
* `Links5.StringNet.exists_of_mem_planeStack`, `Links5.StringNet.norm_planeStack_vertex`: the points
  where the parts meet.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNets (mapData)
open FurtherNotions.StringNetUnion Published5.StringNet
open Canon.StringNet (BoundaryValue annulusValue annulus closedAnnulus innerRadius outerRadius
  radialMap annulusPoint)

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W X : BoundaryValue Circle C}

/-- A graph on the plane annulus lies in the open annulus, apart from the ends of its legs. -/
theorem support_close_annulus (G : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane
    annulus (annulusValue V W)) :
    (closeData G.toGraphData).support ⊆ annulus ∪ range (annulusValue V W).point := by
  rintro z (⟨v, rfl⟩ | hz)
  · induction v using Fin.addCases with
    | left v => exact .inl (by simpa using G.vertex_mem_annulus v)
    | right b => exact .inr ⟨b, (Fin.append_right _ _ b).symm⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hz
    rcases ht.2.lt_or_eq with h | rfl
    · exact .inl (G.edge_mem_annulus e ⟨ht.1, h⟩)
    · change G.edge e 1 ∈ _
      rw [G.edge_one]
      rcases G.target e with v | b
      · exact .inl (G.vertex_mem_annulus v)
      · exact .inr ⟨b, rfl⟩

theorem support_close_closedAnnulus (G : Canon.StringNet.ColouredGraph
    Canon.SurfaceOrientation.plane annulus (annulusValue V W)) :
    (closeData G.toGraphData).support ⊆ closedAnnulus := fun z hz => by
  rcases support_close_annulus G hz with h | ⟨b, rfl⟩
  · exact ⟨h.1.le, h.2.le⟩
  · change 1 ≤ ‖_‖ ∧ ‖_‖ ≤ 2
    rcases Canon.StringNet.norm_annulusValue_point b with ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num [h]

variable [PivotalCategoryB C]
  (G : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue V W))
  (F : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane annulus (annulusValue W X))

attribute [local instance] PivotalCategoryB.toOther

/-- Part of a graph on the plane annulus. -/
theorem isOpen_ring (a b : ℝ) : IsOpen {z : ℂ | ‖z‖ ∈ Ioo a b} :=
  isOpen_Ioo.preimage continuous_norm

/-- The first graph in a stack. -/
theorem planeStack_near_inner {z : ℂ} (hz : ‖z‖ ∈ Ioo (1 : ℝ) (3 / 2)) :
    AgreeNear z (closeData (Canon.StringNet.stackGraph G F).toGraphData)
      (mapData (radialMap innerRadius) (closeData G.toGraphData)) := by
  have h := insertion_agreeOutside_inner (c := fun _ : Unit => id)
    (pos := Canon.StringNet.stackEnds V W)
    (hpos := fun x => Canon.StringNet.annulusValue_colour V W (.inr x.2))
    (pos' := Canon.StringNet.stackEnds V X) (G := G) (F := fun _ => F)
    (N := {z : ℂ | ‖z‖ ∈ Ioo (1 : ℝ) (3 / 2)}) (fun _ z hz h => h.2.not_ge hz.1)
    (fun b h => by
      have hb := Canon.StringNet.norm_annulusValue_point b
      rw [mem_ofPred_eq, Canon.StringNet.collarShrink_id
        (by rcases hb with ⟨h, -⟩ | ⟨h, -⟩ <;> norm_num [h]),
        Canon.StringNet.norm_radialMap Canon.StringNet.isRadiusChange_innerRadius] at h
      rcases hb with ⟨hn, -⟩ | ⟨hn, -⟩ <;> norm_num [hn, innerRadius] at h)
    (fun b h => by
      rcases Canon.StringNet.norm_annulusValue_point b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
        norm_num [hn] at h)
  refine (AgreeNear.of_agreeOutside (isOpen_ring _ _).isClosed_compl h
    (not_not_intro hz)).symm.trans (.of_agreeOutside isClosed_empty
      (agreeOutside_mapData_congr _ (fun z hz => ?_) ∅) (notMem_empty z))
  exact Canon.StringNet.collarShrink_id (support_close_closedAnnulus G hz).2

/-- The second graph in a stack. -/
theorem planeStack_near_outer {z : ℂ} (hz : ‖z‖ ∈ Ioo (7 / 4 : ℝ) 2) :
    AgreeNear z (closeData (Canon.StringNet.stackGraph G F).toGraphData)
      (mapData (radialMap outerRadius) (closeData F.toGraphData)) := by
  have h := insertion_agreeOutside_outer (c := fun _ : Unit => id)
    (pos := Canon.StringNet.stackEnds V W)
    (hpos := fun x => Canon.StringNet.annulusValue_colour V W (.inr x.2))
    (pos' := Canon.StringNet.stackEnds V X) (G := G) (F := fun _ => F)
    (fun _ _ _ _ h => Prod.ext rfl h) () (fun b h => by
      rw [image_id] at h
      rcases Canon.StringNet.norm_annulusValue_point b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
        norm_num [hn] at h)
  rw [image_id] at h
  exact (AgreeNear.of_agreeOutside (isOpen_ring _ _).isClosed_compl h (not_not_intro hz)).symm

/-- The nodes in a stack. -/
theorem planeStack_near_node {P : CircleValue C} (hP : IsListed W P) {z : ℂ}
    (hz : ‖z‖ ∈ Ioo (3 / 2 : ℝ) (7 / 4)) :
    AgreeNear z (closeData (Canon.StringNet.stackGraph G F).toGraphData)
      (mapData planeMap (nodeDrawing false P.points (-1 / 4) (1 / 8) (1 / 2)).toData) := by
  have h := insertion_agreeOutside_node (c := fun _ : Unit => id)
    (pos := Canon.StringNet.stackEnds V W)
    (hpos := fun x => Canon.StringNet.annulusValue_colour V W (.inr x.2))
    (pos' := Canon.StringNet.stackEnds V X) (G := G) (F := fun _ => F)
    (fun _ _ _ _ h => Prod.ext rfl h) () hP
    (fun i => Canon.StringNet.annulusValue_point V W (.inr i)) (fun b h => by
      rw [image_id] at h
      rcases Canon.StringNet.norm_annulusValue_point b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
        norm_num [hn] at h)
  rw [image_id] at h
  exact (AgreeNear.of_agreeOutside (isOpen_ring _ _).isClosed_compl h (not_not_intro hz)).symm

/-- The points where the parts of a stack meet. -/
theorem exists_of_mem_planeStack {z : ℂ} (hz : ‖z‖ = 3 / 2 ∨ ‖z‖ = 7 / 4)
    (h : z ∈ (closeData (Canon.StringNet.stackGraph G F).toGraphData).support) :
    ∃ i, annulusPoint (W.point i) (2 - ‖z‖) = z := by
  refine exists_of_mem_insertion (c := fun _ : Unit => id)
    (pos := Canon.StringNet.stackEnds V W)
    (hpos := fun x => Canon.StringNet.annulusValue_colour V W (.inr x.2))
    (pos' := Canon.StringNet.stackEnds V X) (G := G) (F := fun _ => F)
    (fun _ _ _ _ h => Prod.ext rfl h) (fun _ z hz h => h.2.ne hz) (fun b a z hz hb => ?_)
    (a := ()) hz (fun b hb => ?_) h
  · rcases Canon.StringNet.norm_annulusValue_point b with ⟨hn, -⟩ | ⟨-, i, rfl⟩
    · rw [hb, id, hz] at hn
      norm_num at hn
    · exact ⟨i, (Canon.StringNet.annulusValue_point V W (.inr i)).symm.trans hb⟩
  · have := congrArg norm hb
    rcases Canon.StringNet.norm_annulusValue_point b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
      rcases hz with hz | hz <;> norm_num [hn, hz] at this

omit [Preadditive C] in
/-- A stack has no vertices where its parts meet. -/
theorem norm_planeStack_vertex (v : Fin (Canon.StringNet.stackGraph G F).numVertices) :
    ‖(Canon.StringNet.stackGraph G F).vertex v‖ ≠ 3 / 2 ∧
      ‖(Canon.StringNet.stackGraph G F).vertex v‖ ≠ 7 / 4 := by
  have h := fun hz => insertion_vertex_ne (c := fun _ : Unit => id)
    (pos := Canon.StringNet.stackEnds V W)
    (hpos := fun x => Canon.StringNet.annulusValue_colour V W (.inr x.2))
    (pos' := Canon.StringNet.stackEnds V X) (G := G) (F := fun _ => F)
    (fun _ _ _ _ h => Prod.ext rfl h) (fun _ z hz h => h.2.ne hz) v (a := ())
    (z := (Canon.StringNet.stackGraph G F).vertex v) hz rfl
  exact ⟨fun hz => h (.inl hz), fun hz => h (.inr hz)⟩

end Links5.StringNet

end
