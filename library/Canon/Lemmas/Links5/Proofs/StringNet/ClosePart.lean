/-
A graph with legs as a part of the graph that is closed up along the legs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Ends

/-!
# A graph with legs as a part of its closure

A graph is pushed back along given strands, its legs are continued along the strands and get a
vertex at their ends. The image of the graph makes up all of the new graph in the image of the
surface.

## Main definitions

* `Links5.StringNet.IsSqueeze.closePart`: the graph as a part of the closed graph.

## Main results

* `Links5.StringNet.closeData_halfEdges_left`, `Links5.StringNet.closeData_halfEdges_right`: the
  half-edges at the old vertices and at the ends of the legs.
* `Links5.StringNet.extendData_edge_of_inl`: the edges that end at vertices are moved.
* `Links5.StringNet.extendData_edge_half`, `Links5.StringNet.IsSqueeze.extendData_edge_leg`: the two
  halves of a continued leg.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation)
open Canon.StringNet (BoundaryValue ColouredGraph GraphData)
open Published5.StringNet (LegFamily)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Close

variable [Preadditive C] {S : Type s} {B : BoundaryValue S C}

/-- At an old vertex the half-edges are the old ones. -/
theorem closeData_halfEdges_left (G : GraphData B) (v : Fin G.numVertices) :
    (closeData G).halfEdges (Fin.castAdd _ v) = G.halfEdges v := by
  simp only [closeData, Fin.append_left]

/-- At the end of a leg the half-edges are the ends of the edges that end there. -/
theorem closeData_halfEdges_right (G : GraphData B) (b : Fin B.size) :
    (closeData G).halfEdges (Fin.natAdd _ b) =
      ((List.finRange G.numEdges).filter fun e => G.target e = .inr b).map fun e => (e, false) := by
  simp only [closeData, Fin.append_right]

/-- An old vertex keeps its colour. -/
theorem closeData_vertexColour_left [TopologicalSpace S] (G : GraphData B)
    (v : Fin G.numVertices) :
    ∃ he : G.ends v = (topData (closeData G)).ends (Fin.castAdd _ v),
      G.vertexColour v ≫ eqToHom (congrArg (Canon.endsObject id) he) =
        (topData (closeData G)).vertexColour (Fin.castAdd _ v) := by
  refine ⟨congrArg (List.map fun a : Fin G.numEdges × Bool => (G.colour a.1, a.2))
    (closeData_halfEdges_left G v).symm, ?_⟩
  simp only [topData, closeData, Fin.addCases_left, toEnds, Category.assoc, eqToHom_trans]

end Close

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {V : LegFamily C U} {R F F' O : Set S} {φ : ℝ → S → S}

/-- An edge that ends at a vertex is moved. -/
theorem extendData_edge_of_inl (G : GraphData (endValue V)) {e : Fin G.numEdges}
    {v : Fin G.numVertices} (he : G.target e = .inl v) (s t : ℝ) :
    (extendData G φ s).edge e t = φ s (G.edge e t) := by
  simp [he]

/-- The first half of a continued leg is the moved leg. -/
theorem extendData_edge_half (G : GraphData (endValue V)) {e : Fin G.numEdges}
    {b : Fin (endValue V).size} (he : G.target e = .inr b) {t : ℝ} (ht : t ≤ 1) :
    (extendData G φ 1).edge e (1 / 2 * t) = φ 1 (G.edge e t) := by
  have h1 : 1 / 2 * t ≤ 1 - 1 / 2 := by linarith
  have h2 : 1 / 2 * t / (1 - 1 / 2) = t := by ring
  simp only [he, Sum.elim_inr, h1, if_true, h2]

namespace IsSqueeze

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The maps move the ends of the legs to the starts of the strands. -/
theorem apply_point (h : IsSqueeze σ V R F F' O φ) (b : Fin (endValue V).size) :
    φ 1 ((endValue V).point b) = V.1[b].1 0 :=
  (h.apply_end _ (List.getElem_mem b.2) 1 (right_mem_Icc.2 zero_le_one)).trans
    (congrArg V.1[b].1 (sub_self 1))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The strands without their starts are outside the moved surface. -/
theorem strand_notMem (h : IsSqueeze σ V R F F' O φ) (b : Fin (endValue V).size) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : V.1[b].1 t ∉ φ 1 '' R :=
  h.leg_notMem _ (List.getElem_mem b.2) 1 (right_mem_Icc.2 zero_le_one) t (by simpa using ht)

/-- The second half of a continued leg is the strand. -/
theorem extendData_edge_leg (h : IsSqueeze σ V R F F' O φ)
    (G : ColouredGraph (topOrientation σ) R (endValue V)) {e : Fin G.numEdges}
    {b : Fin (endValue V).size} (he : G.target e = .inr b) {t : ℝ} (ht : 1 / 2 ≤ t) :
    (extendData G.toGraphData φ 1).edge e t = V.1[b].1 (2 * t - 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · have h1 := extendData_edge_half (φ := φ) G.toGraphData he le_rfl
    rw [mul_one] at h1
    rw [h1, G.edge_one, he]
    exact (h.apply_point b).trans (by norm_num)
  · have h1 : ¬ t ≤ 1 - 1 / 2 := by linarith
    simp only [he, Sum.elim_inr, h1, if_false]

variable [Preadditive C]

/-- The graph is a part of the closed graph. -/
@[reducible]
def closePart (h : IsSqueeze σ V R F F' O φ)
    (G : ColouredGraph (topOrientation σ) R (endValue V)) :
    G.toGraphData.PartMap (topData (closeData (extendData G.toGraphData φ 1))) (φ 1) R where
  vertexMap := Fin.castAdd _
  edgeMap := id
  scale e := (G.target e).elim (fun _ => 1) fun _ => 1 / 2
  scale_mem e := by cases G.target e <;> norm_num
  scale_end e v he := by simp [he]
  vertex_eq v := Fin.append_left _ _ v
  edge_eq e t ht := by
    show (extendData G.toGraphData φ 1).edge e _ = _
    rcases he : G.target e with v | b
    · exact (extendData_edge_of_inl _ he 1 _).trans (by simp)
    · exact extendData_edge_half _ he ht.2
  colour_eq _ := rfl
  halfEdges_eq v := (closeData_halfEdges_left _ v).trans (List.map_id _).symm
  vertexColour_eq v := closeData_vertexColour_left (extendData G.toGraphData φ 1) v
  vertex_cover v' hv := by
    induction v' using Fin.addCases with
    | left v => exact ⟨v, rfl⟩
    | right b =>
      refine absurd hv ?_
      rw [show (topData (closeData (extendData G.toGraphData φ 1))).vertex (Fin.natAdd _ b) =
        V.1[b].1 1 from Fin.append_right _ _ b]
      exact h.strand_notMem b (right_mem_Ioc.2 one_pos)
  edge_cover e t ht hm := by
    rcases he : G.target e with v | b
    · exact ⟨e, t, ht, extendData_edge_of_inl _ he 1 t⟩
    rcases le_or_gt t (1 / 2) with h1 | h1
    · refine ⟨e, 2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      have h2 := extendData_edge_half (φ := φ) G.toGraphData he (t := 2 * t) (by linarith)
      rwa [show 1 / 2 * (2 * t) = t by ring] at h2
    · refine absurd hm ?_
      rw [show (topData (closeData (extendData G.toGraphData φ 1))).edge e t =
        V.1[b].1 (2 * t - 1) from h.extendData_edge_leg G he h1.le]
      exact h.strand_notMem b ⟨by linarith, by linarith [ht.2]⟩

end IsSqueeze

end Links5.StringNet

end
