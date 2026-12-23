/-
A vertex, a strand and nothing in a piece of a disc are pictured.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Cone
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Radial
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SliceValue

/-!
# Pictures with one event

Where a piecewise-linear graph is a star, one strand or empty in a piece of a disc, it is the
picture of a vertex, of a turn or of nothing, with the value that the evaluation of coloured graphs
gives it. The map of the square onto the piece is linear on the segments from the event to the legs.

## Main results

* `Links5.StringNet.exists_presents_eqOn_of_isStar`: the picture of a star with given boundary
  values.
* `Links5.StringNet.isPictured_of_isStar`: a star is pictured.
* `Links5.StringNet.isPictured_of_disjoint`: nothing is pictured.
* `Links5.StringNet.isPictured_of_strand`: a strand with at most one bend is pictured.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (Leg GraphData castLine turnOn)
open BordismPresentation.StringNets (IsPiece IsCcwList isCompact_unitSquare isPiece_unitSquare
  interior_unitSquare bottomPoint_mem_frontier isCcwList_bottom)
open Canon.StringNet (SlicedNet unitSquare openUnitSquare)
open Canon.StringNet.SlicedNet (bottomPoint eventPoint)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {Q : Set ℂ} {D : GraphData C S} {h : ℂ → S}

/-- The vertex of the picture of one vertex is inside the square. -/
theorem eventPoint_mem_interior (n : ℕ) : eventPoint 0 0 0 n ∈ interior unitSquare := by
  rw [Canon.StringNet.eventPoint_single]
  exact interior_unitSquare.symm.subset ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- A map of the square onto a piece carries the segments of the picture of one vertex to the
segments from a point inside to given points of the frontier. -/
theorem exists_starMap (hQ : IsPiece Q) {z : ℂ} (hz : z ∈ interior Q) {q : List ℂ} {n : ℕ}
    (hn : q.length = n) (hq : ∀ x ∈ q, x ∈ frontier Q) (hnd : q.Nodup) (hccw : IsCcwList z id q) :
    ∃ F : ℂ → ℂ, IsPlateMap F unitSquare Q ∧ F (eventPoint 0 0 0 n) = z ∧
      ∀ (i : ℕ) x, q[i]? = some x → ∀ t ∈ Icc (0 : ℝ) 1,
        F ((1 - t : ℝ) * eventPoint 0 0 0 n + (t : ℝ) * bottomPoint n i) =
          (1 - t : ℝ) * z + (t : ℝ) * x := by
  have hfr : ∀ x ∈ (List.range n).map (bottomPoint n), x ∈ frontier unitSquare := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact bottomPoint_mem_frontier (List.mem_range.1 hi)
  have hb : ((List.range n).map (bottomPoint n)).Nodup := by
    refine List.nodup_range.map fun i j hij => ?_
    simpa [bottomPoint, SlicedNet.abscissa, Nat.cast_add_one_ne_zero] using hij
  obtain ⟨F, hF, hl, hi, -⟩ := exists_radialMap isCompact_unitSquare isPiece_unitSquare.convex
    hQ.isCompact hQ.convex (eventPoint_mem_interior n) hz hfr hq hb hnd
    ((isCcwList_bottom n).of_interior isPiece_unitSquare.convex
      BordismPresentation.StringNets.squareCentre_mem_interior (eventPoint_mem_interior n) hfr
      ((List.map_id _).symm ▸ hb)) hccw
  refine ⟨F, hF, ?_, fun i x hx t ht => ?_⟩
  · simpa using hl _ (bottomPoint_mem_frontier one_pos) 0 (left_mem_Icc.2 zero_le_one)
  · have hi' : i < n := hn ▸ (List.getElem?_eq_some_iff.1 hx).1
    rw [← hi i (bottomPoint n i) x (by simp [hi']) hx]
    exact hl _ (bottomPoint_mem_frontier hi') t ht

/-- **A star is the picture of one vertex** with any boundary values of the square. -/
theorem exists_presents_eqOn_of_isStar (hQ : IsPiece Q) {L : List (Leg C)} {v : Fin D.numVertices}
    {z : ℂ} (hs : D.IsStar h Q v z (L.map Leg.point)) {F₀ : ℂ → ℂ}
    (h₀ : IsPlateMap F₀ unitSquare Q)
    (hF₀ : ∀ (i : ℕ) x, L[i]? = some x → F₀ (bottomPoint L.length i) = x.point) :
    ∃ F : ℂ → ℂ, IsPlateMap F unitSquare Q ∧ EqOn F F₀ (unitSquare \ openUnitSquare) ∧
      (topData D).Presents (h ∘ F) (.vertex [] [] .empty ((topData D).ends v)
        ((topData D).vertexColour v)) := by
  obtain ⟨F, hF, he, hl⟩ := exists_coneExtension isCompact_unitSquare isPiece_unitSquare.convex
    hQ.isCompact hQ.convex h₀ (eventPoint_mem_interior L.length) hs.1
  refine ⟨F, hF, ?_, presents_comp_of_isStar D hs (List.length_map _) hF.image_eq ?_ ?_⟩
  · rwa [isPiece_unitSquare.isClosed.frontier_eq, interior_unitSquare] at he
  · simpa using hl _ (bottomPoint_mem_frontier one_pos) 0 (left_mem_Icc.2 zero_le_one)
  · intro i x hx t ht
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ hx)
    rw [← hF₀ i y hy]
    exact hl _ (bottomPoint_mem_frontier (List.getElem?_eq_some_iff.1 hy).1) t ht

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

/-- **A star is pictured**, with the colour of the vertex as value. -/
theorem isPictured_of_isStar (hQ : IsPiece Q) {L : List (Leg C)} {v : Fin D.numVertices} {z : ℂ}
    (e : D.ends v = L.map Leg.colour) (hs : D.IsStar h Q v z (L.map Leg.point))
    (hnd : (L.map Leg.point).Nodup) (hccw : IsCcwList z id (L.map Leg.point)) :
    IsPictured D h Q L (D.vertexColour v ≫ castLine e) := by
  obtain ⟨F, hF, hz, hl⟩ := exists_starMap hQ hs.1 (List.length_map _) hs.2.1 hnd hccw
  obtain ⟨N, hN, hv⟩ := exists_presents_value (φ := D.vertexColour v)
    (presents_comp_of_isStar D hs (List.length_map _) hF.image_eq hz hl) e
  refine ⟨F, N, hF, fun i x hx => ?_, hN, hv⟩
  simpa using hl i x.point (by simp [hx]) 1 (right_mem_Icc.2 zero_le_one)

/-- **Nothing is pictured**, by the empty picture. -/
theorem isPictured_of_disjoint (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (hd : Disjoint D.support (h '' Q)) : IsPictured D h Q [] (𝟙 (𝟙_ C)) := by
  obtain ⟨z, hz⟩ := hi
  obtain ⟨F, hF, -⟩ := exists_starMap hQ hz (q := []) rfl (by simp) .nil .nil
  have himg : (h ∘ F) '' unitSquare = h '' Q := by rw [image_comp, hF.image_eq]
  refine ⟨F, .empty, hF, by simp, ⟨by simp [SlicedNet.segments], fun e t ht he => ?_,
    by simp [SlicedNet.vertices], fun v hv => ?_⟩, (Category.comp_id _).symm⟩
  · exact absurd (himg ▸ he) (disjoint_left.1 hd (.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩)))
  · exact absurd (himg ▸ hv) (disjoint_left.1 hd (.inl ⟨v, rfl⟩))

/-- **A strand is pictured** by a turn, whose value is the coevaluation. -/
theorem isPictured_of_strand (hQ : IsPiece Q) (e : Fin D.numEdges)
    (p m q : ℂ) (φ χ : ℝ → ℝ) (hm : m ∈ interior Q) (hp : p ∈ frontier Q) (hq : q ∈ frontier Q)
    (hpq : p ≠ q) (hφ : StrictMonoOn φ (Icc 0 1))
    (hφc : ContinuousOn φ (Icc 0 1)) (hφm : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hχ : StrictMonoOn χ (Icc 0 1)) (hχc : ContinuousOn χ (Icc 0 1))
    (hχm : MapsTo χ (Icc 0 1) (Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, D.edge e (φ t) = h ((1 - t : ℝ) * p + (t : ℝ) * m) ∧
      D.edge e (χ t) = h ((1 - t : ℝ) * m + (t : ℝ) * q))
    (hsub : D.support ∩ h '' Q ⊆ h '' (segment ℝ p m ∪ segment ℝ m q))
    (hv : Disjoint (range D.vertex) (h '' Q)) :
    IsPictured D h Q [⟨q, (D.colour e, true)⟩, ⟨p, (D.colour e, false)⟩]
      (turnOn (D.colour e, true)) := by
  obtain ⟨F, hF, -, hl⟩ := exists_starMap hQ hm (q := [q, p]) (n := 2) rfl (by simp [hp, hq])
    (by simpa using hpq.symm) (by simp [IsCcwList])
  have h0 := hl 0 q rfl
  have h1 := hl 1 p rfl
  have himg : (h ∘ F) '' unitSquare = h '' Q := by rw [image_comp, hF.image_eq]
  have hseg : (SlicedNet.birth [] [] .empty (D.colour e, true)).segments =
      [⟨eventPoint 0 0 0 2, bottomPoint 2 0, D.colour e⟩,
        ⟨bottomPoint 2 1, eventPoint 0 0 0 2, D.colour e⟩] := by
    simp [SlicedNet.segments, SlicedNet.passing, List.ofFn_succ, SlicedNet.outgoing,
      SlicedNet.endSegment, Canon.TangleEnd.flip]
  have hp0 : ∀ t ∈ Icc (0 : ℝ) 1, F (SlicedNet.Segment.path
      (⟨eventPoint 0 0 0 2, bottomPoint 2 0, D.colour e⟩ : SlicedNet.Segment C) t) =
        (1 - t : ℝ) * m + (t : ℝ) * q := h0
  have hp1 : ∀ t ∈ Icc (0 : ℝ) 1, F (SlicedNet.Segment.path
      (⟨bottomPoint 2 1, eventPoint 0 0 0 2, D.colour e⟩ : SlicedNet.Segment C) t) =
        (1 - t : ℝ) * p + (t : ℝ) * m := fun t ht => by
    simpa [SlicedNet.Segment.path, add_comm] using
      h1 (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hpr : (topData D).Presents (h ∘ F) (.birth [] [] .empty (D.colour e, true)) := by
    refine ⟨?_, fun e' t ht het => ?_, by simp [SlicedNet.vertices], fun v hv' =>
      absurd (himg ▸ hv') (disjoint_left.1 hv ⟨v, rfl⟩)⟩
    · rw [hseg, List.forall_mem_cons, List.forall_mem_singleton]
      exact ⟨⟨e, χ, rfl, hχ, hχc, hχm, fun t ht =>
        (he t ht).2.trans (congrArg h (hp0 t ht).symm)⟩, e, φ, rfl, hφ, hφc, hφm, fun t ht =>
          (he t ht).1.trans (congrArg h (hp1 t ht).symm)⟩
    · obtain ⟨w, hw, hwe⟩ := hsub ⟨.inr (mem_iUnion.2 ⟨e', t, ht, rfl⟩), himg ▸ het⟩
      rw [hseg]
      rcases hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := BordismPresentation.StringNets.mem_segment_iff_exists.1 hw
        exact ⟨_, .tail _ (.head _), u, hu, hwe.symm.trans (congrArg h (hp1 u hu).symm)⟩
      · obtain ⟨u, hu, rfl⟩ := BordismPresentation.StringNets.mem_segment_iff_exists.1 hw
        exact ⟨_, .head _, u, hu, hwe.symm.trans (congrArg h (hp0 u hu).symm)⟩
  refine ⟨F, .birth [] [] .empty (D.colour e, true), hF, ?_, hpr, ?_⟩
  · rintro (_ | _ | i) x hx
    · obtain rfl := Option.some_injective _ hx
      simpa using h0 1 (right_mem_Icc.2 zero_le_one)
    · obtain rfl := Option.some_injective _ hx
      simpa using h1 1 (right_mem_Icc.2 zero_le_one)
    · simp at hx
  · refine (value_birth [] [] .empty (D.colour e, true) (f := 𝟙 (𝟙_ C))
      (Category.comp_id _).symm).trans ?_
    rw [Category.id_comp, insertLine_nil]
    exact congrArg (· ≫ toEnds _) (Category.comp_id _)

end Links5.StringNet

end
