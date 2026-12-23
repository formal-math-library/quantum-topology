/-
Nodes of the split graph beside the darts of the complex cut along the surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutCell
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftPoints

/-!
# Anchors of the cut complex

A dart of the complex cut along a two-sided surface starts at a vertex or at one of the two
copies of a point of the surface, that on the side of the dart. This node of the split graph is
its anchor. Going on along a rim, to the other end of an edge or to a glued region, the anchor
moves by at most two steps of the split graph, inside one cell.

## Main definitions

* `PatternedComplex.Pattern.anchor`: the node at the tail of a dart of the cut complex.
* `PatternedComplex.Pattern.edgeEnds`, `PatternedComplex.Pattern.chordEnds`: what the darts of
  one edge of the cut complex share.

## Main results

* `PatternedComplex.Pattern.isShortcut_anchor_of_sameRegion`: along the rim of a region.
* `PatternedComplex.Pattern.isShortcut_anchor_cutFlip`,
  `PatternedComplex.Pattern.isShortcut_anchor_cutGlue`: across an edge.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- The node of the split graph at the tail of a dart of the cut complex. -/
def anchor (s : Point P.count → Bool) : P.CutDart → P.SplitNode
  | .seg x => segTail s x
  | .along p => .inl (p, !s p)
  | .beside p => .inl (P.arc p, !s p)

/-- The vertices of the complex at the ends of the edge of a dart of the cut complex, or at the
ends of the edges of its chord. -/
def edgeEnds : P.CutDart → Set C.Vertex
  | .seg x => {C.vertexOf x.1, C.vertexOf (C.flip x.1)}
  | .along p | .beside p =>
    {C.vertexOf p.1, C.vertexOf (C.flip p.1), C.vertexOf (P.arc p).1,
      C.vertexOf (C.flip (P.arc p).1)}

/-- The point at the chord of a dart on a cut, with its copy in the glued region. -/
def chordEnds : P.CutDart → Set (Point P.count)
  | .seg _ => ∅
  | .along p | .beside p => {p, P.gluePoint (P.arc p)}

/-- The head of a glued dart is the tail of its partner, said from the partner. -/
theorem vertexOf_flip_glue {d : Fin C.size} (h : C.kind d = .glued) :
    C.vertexOf (C.flip (C.glue d)) = C.vertexOf d := by
  rw [← vertexOf_glue ((C.kind_glue d).trans h), C.glue_glue]

/-- The tail of the dart of a point is a vertex of its cell. -/
theorem pointVertex_mem_cellVertices (p : Point P.count) :
    pointVertex p ∈ C.cellVertices p.1 :=
  vertexOf_mem_cellVertices (Setoid.refl' _ _)

/-- Cells of one class have the same vertices. -/
theorem cellVertices_eq {d e : Fin C.size} (h : C.cellSetoid d e) :
    C.cellVertices e = C.cellVertices d := by
  ext v
  exact ⟨fun ⟨x, hx, hv⟩ => ⟨x, Setoid.trans' _ h hx, hv⟩,
    fun ⟨x, hx, hv⟩ => ⟨x, Setoid.trans' _ (Setoid.symm' _ h) hx, hv⟩⟩

/-- Along a rim the cell stays. -/
theorem cellSetoid_origin_cutNext (u : P.CutDart) :
    C.cellSetoid (P.origin u) (P.origin (P.cutNext u)) :=
  (sameCutCell_cutNext u).cellSetoid_origin

/-- Across an edge the cell stays. -/
theorem cellSetoid_origin_cutFlip (u : P.CutDart) :
    C.cellSetoid (P.origin u) (P.origin (P.cutFlip u)) :=
  (sameCutCell_cutFlip u).cellSetoid_origin

/-- The tail of the old dart is among the ends. -/
theorem vertexOf_origin_mem_edgeEnds (u : P.CutDart) :
    C.vertexOf (P.origin u) ∈ edgeEnds u := by
  rcases u with x | p | p <;> simp [edgeEnds, origin]

/-- The ends are vertices of the cell. -/
theorem edgeEnds_subset (u : P.CutDart) : edgeEnds u ⊆ C.cellVertices (P.origin u) := by
  have h : ∀ d e, C.cellSetoid d e → C.vertexOf e ∈ C.cellVertices d ∧
      C.vertexOf (C.flip e) ∈ C.cellVertices d := fun d e he =>
    ⟨vertexOf_mem_cellVertices he, vertexOf_flip_mem_cellVertices he⟩
  rcases u with x | p | p <;> intro v hv <;>
    simp only [edgeEnds, Set.mem_insert_iff, Set.mem_singleton_iff] at hv <;>
    simp only [origin]
  · rcases hv with rfl | rfl
    exacts [(h _ _ (Setoid.refl' _ _)).1, (h _ _ (Setoid.refl' _ _)).2]
  all_goals
    rcases hv with rfl | rfl | rfl | rfl
    exacts [(h _ _ (Setoid.refl' _ _)).1, (h _ _ (Setoid.refl' _ _)).2,
      (h _ _ (cellSetoid_of_sameRegion (P.sameRegion_arc p))).1,
      (h _ _ (cellSetoid_of_sameRegion (P.sameRegion_arc p))).2]

/-- Across an edge the ends stay. -/
theorem edgeEnds_cutFlip (u : P.CutDart) : edgeEnds (P.cutFlip u) = edgeEnds u := by
  rcases u with x | p | p
  · simp [edgeEnds, cutFlip, C.flip_flip, Set.pair_comm]
  · rfl
  · rfl

/-- In the glued region the ends stay. -/
theorem edgeEnds_cutGlue (u : P.CutDart) : edgeEnds (P.cutGlue u) = edgeEnds u := by
  rcases u with x | p | p
  · by_cases hk : C.kind x.1 = .glued
    · simp only [cutGlue, if_pos hk, edgeEnds, vertexOf_glue hk, vertexOf_flip_glue hk]
      exact Set.pair_comm _ _
    · rw [cutGlue, if_neg hk]
  · by_cases hk : C.kind p.1 = .glued
    · have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
      simp only [cutGlue, if_pos hk, edgeEnds, P.arc_gluePoint, P.arc_arc, fst_gluePoint,
        vertexOf_glue hk, vertexOf_flip_glue hk, vertexOf_glue hk', vertexOf_flip_glue hk']
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · rw [cutGlue, if_neg hk]
  · rfl

/-- Across an edge the chord stays. -/
theorem chordEnds_cutFlip (u : P.CutDart) : chordEnds (P.cutFlip u) = chordEnds u := by
  rcases u with x | p | p <;> rfl

/-- In the glued region the chord stays. -/
theorem chordEnds_cutGlue (u : P.CutDart) : chordEnds (P.cutGlue u) = chordEnds u := by
  rcases u with x | p | p
  · by_cases hk : C.kind x.1 = .glued
    · rw [cutGlue, if_pos hk]
      rfl
    · rw [cutGlue, if_neg hk]
  · by_cases hk : C.kind p.1 = .glued
    · simp only [cutGlue, if_pos hk, chordEnds, P.arc_gluePoint, P.arc_arc,
        P.gluePoint_gluePoint]
      exact Set.pair_comm _ _
    · rw [cutGlue, if_neg hk]
  · rfl

/-- Off the new lakes the anchor is at the tail of the old dart. -/
theorem nodeVertex_anchor_seg (x : Place P.count) :
    P.nodeVertex (anchor s (.seg x)) = C.vertexOf x.1 := by
  show P.nodeVertex (segTail s x) = _
  unfold segTail
  split_ifs <;> rfl

/-- The vertex of an anchor is among the ends. -/
theorem nodeVertex_anchor_mem_edgeEnds (u : P.CutDart) :
    P.nodeVertex (anchor s u) ∈ edgeEnds u := by
  rcases u with x | p | p
  · simp [nodeVertex_anchor_seg, edgeEnds]
  · simp [anchor, nodeVertex, pointVertex, edgeEnds]
  · simp [anchor, nodeVertex, pointVertex, edgeEnds]

/-- An anchor is a vertex of the cell of its dart. -/
theorem nodeVertex_anchor_mem (u : P.CutDart) :
    P.nodeVertex (anchor s u) ∈ C.cellVertices (P.origin u) :=
  edgeEnds_subset u (nodeVertex_anchor_mem_edgeEnds u)

variable (hs : P.IsCoorientation s)
include hs

/-- Beyond an arc one is at its other end on the same side. -/
theorem segTail_place_arc (p : Point P.count) :
    segTail s (P.arc p).place = .inl (P.arc p, !s p) := by
  rw [segTail, dif_neg (by simp [Point.place])]
  have : (⟨(P.arc p).place.1, ⟨(P.arc p).place.2.1 - 1, by
      have := (P.arc p).2.2
      show (P.arc p).2.1 + 1 - 1 < P.count (P.arc p).1
      omega⟩⟩ : Point P.count) = P.arc p :=
    Point.ext_val rfl (show (P.arc p).2.1 + 1 - 1 = (P.arc p).2.1 by omega)
  simp only [this, hs.arc]

/-- **The step along a rim.** -/
theorem exists_anchor_cutNext (u : P.CutDart) :
    ∃ l : List P.SplitNode, l.head? = some (anchor s u) ∧
      l.getLast? = some (anchor s (P.cutNext u)) ∧ l.IsChain (P.SplitStep s) ∧ l.length ≤ 3 ∧
      ∀ a ∈ l, P.nodeVertex a ∈ C.cellVertices (P.origin u) := by
  have hnext : P.nodeVertex (anchor s (P.cutNext u)) ∈ C.cellVertices (P.origin u) :=
    cellVertices_eq (cellSetoid_origin_cutNext u) ▸ nodeVertex_anchor_mem (P.cutNext u)
  rcases u with x | p | p
  · refine ⟨[anchor s (.seg x), anchor s (P.cutNext (.seg x))], rfl, rfl,
      List.isChain_pair.2 (Or.inr ⟨x, Or.inl ⟨rfl, ?_⟩⟩), by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨nodeVertex_anchor_mem _, hnext⟩⟩
    by_cases h : x.2.1 < P.count x.1
    · rw [cutNext, dif_pos h, segHead, dif_pos h]
      rfl
    · rw [cutNext, dif_neg h, segHead, dif_neg h]
      show segTail s _ = _
      exact (dif_pos (show ((0 : Fin (P.count (C.next x.1) + 1)) : ℕ) = 0 from rfl)).trans
        (congrArg Sum.inr (Quotient.sound (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))))
  · refine ⟨[anchor s (.along p), anchor s (P.cutNext (.along p))], rfl, rfl,
      List.isChain_pair.2 (Or.inl ⟨p, P.arc p, !s p, Or.inl rfl, rfl, segTail_place_arc hs p⟩),
      by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨nodeVertex_anchor_mem _, hnext⟩⟩
  · have hside : s (P.arc (P.flipPoint p)) = s p := by rw [hs.arc, hs.flip, Bool.not_not]
    refine ⟨[anchor s (.beside p), .inl (p, !s p), anchor s (P.cutNext (.beside p))], rfl, rfl,
      List.isChain_cons_cons.2 ⟨Or.inl ⟨P.arc p, p, !s p, Or.inl (P.arc_arc p).symm, rfl, rfl⟩,
        List.isChain_pair.2 (Or.inl ⟨p, P.flipPoint p, !s p, Or.inr (Or.inl rfl), rfl, ?_⟩)⟩,
      by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨nodeVertex_anchor_mem _, pointVertex_mem_cellVertices p, hnext⟩⟩
    simp only [cutNext, anchor, hside, P.arc_arc]

/-- **Across an edge**: the anchor of the flipped dart is beyond the dart. -/
theorem isShortcut_anchor_cutFlip (u : P.CutDart) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex 3
      [P.nodeVertex (anchor s u), P.nodeVertex (anchor s (P.cutFlip u))]
      (anchor s u) (anchor s (P.cutFlip u)) := by
  have hflip : P.nodeVertex (anchor s (P.cutFlip u)) ∈ C.cellVertices (P.origin u) :=
    cellVertices_eq (cellSetoid_origin_cutFlip u) ▸ nodeVertex_anchor_mem (P.cutFlip u)
  refine (?_ : ∃ l : List P.SplitNode, l.head? = some (anchor s u) ∧
      l.getLast? = some (anchor s (P.cutFlip u)) ∧ l.IsChain (P.SplitStep s) ∧ l.length ≤ 3 ∧
      ∀ a ∈ l, P.nodeVertex a ∈ C.cellVertices (P.origin u)).elim fun l ⟨h₀, h₁, h, hlen, hmem⟩ =>
    IsShortcut.of_filled (cellFill_of_mem _) h₀ h₁ h hlen hmem
  rcases u with x | p | p
  · by_cases h : x.2.1 < P.count x.1
    · refine ⟨[segTail s x, segHead s x, anchor s (P.cutFlip (.seg x))], rfl, rfl,
        List.isChain_cons_cons.2 ⟨Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩, List.isChain_pair.2
          (Or.inl ⟨⟨x.1, ⟨x.2.1, h⟩⟩, P.flipPoint ⟨x.1, ⟨x.2.1, h⟩⟩,
            !s ⟨x.1, ⟨x.2.1, h⟩⟩, Or.inr (Or.inl rfl), by rw [segHead, dif_pos h], ?_⟩)⟩,
        by simp, by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨(nodeVertex_seg_mem s x).1, (nodeVertex_seg_mem s x).2, hflip⟩⟩
      show segTail s _ = _
      rw [segTail, dif_neg (by simp only; omega), ← hs.flip]
      refine congrArg (fun q => Sum.inl (q, s q)) (Point.ext_val ?_ ?_)
      · exact (P.fst_flipPoint ⟨x.1, ⟨x.2.1, h⟩⟩).symm
      · rw [val_flipPoint]
        show P.count x.1 - x.2.1 - 1 = P.count x.1 - 1 - x.2.1
        omega
    · refine ⟨[segTail s x, segHead s x], rfl, ?_,
        List.isChain_pair.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩), by simp, by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨(nodeVertex_seg_mem s x).1, (nodeVertex_seg_mem s x).2⟩⟩
      have := x.2.2
      show some (segHead s x) = some (segTail s _)
      rw [segHead, dif_neg h, segTail, dif_pos (by simp only; omega)]
  · exact ⟨[anchor s (.along p), anchor s (.beside p)], rfl, rfl, List.isChain_pair.2
      (Or.inl ⟨p, P.arc p, !s p, Or.inl rfl, rfl, rfl⟩), by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨nodeVertex_anchor_mem _, hflip⟩⟩
  · exact ⟨[anchor s (.beside p), anchor s (.along p)], rfl, rfl, List.isChain_pair.2
      (Or.inl ⟨P.arc p, p, !s p, Or.inl (P.arc_arc p).symm, rfl, rfl⟩), by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨nodeVertex_anchor_mem _, hflip⟩⟩

/-- **Into the glued region**: the anchor of the glued dart is beyond the dart. -/
theorem isShortcut_anchor_cutGlue (u : P.CutDart) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex 3
      [P.nodeVertex (anchor s u), P.nodeVertex (anchor s (P.cutGlue u))]
      (anchor s u) (anchor s (P.cutGlue u)) := by
  refine (?_ : ∃ l : List P.SplitNode, l.head? = some (anchor s u) ∧
      l.getLast? = some (anchor s (P.cutGlue u)) ∧ l.IsChain (P.SplitStep s) ∧ l.length ≤ 3 ∧
      ∀ a ∈ l, P.nodeVertex a ∈ C.cellVertices (P.origin u)).elim fun l ⟨h₀, h₁, h, hlen, hmem⟩ =>
    IsShortcut.of_filled (cellFill_of_mem _) h₀ h₁ h hlen hmem
  by_cases hfix : P.cutGlue u = u
  · exact ⟨[anchor s u], rfl, by rw [hfix]; rfl, List.isChain_singleton _, by simp, by
      simp only [List.mem_singleton, forall_eq]
      exact nodeVertex_anchor_mem _⟩
  have hk : P.cutKind u = .glued := (P.cutGlue_ne_iff u).1 hfix
  have hend : P.nodeVertex (anchor s (P.cutGlue u)) ∈ C.cellVertices (P.origin u) :=
    edgeEnds_subset u (edgeEnds_cutGlue u ▸ nodeVertex_anchor_mem_edgeEnds (P.cutGlue u))
  rcases u with x | p | p
  · replace hk : C.kind x.1 = .glued := hk
    by_cases h : x.2.1 < P.count x.1
    · refine ⟨[segTail s x, segHead s x, anchor s (P.cutGlue (.seg x))], rfl, rfl,
        List.isChain_cons_cons.2 ⟨Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩, List.isChain_pair.2
          (Or.inl ⟨⟨x.1, ⟨x.2.1, h⟩⟩, P.gluePoint ⟨x.1, ⟨x.2.1, h⟩⟩,
            !s ⟨x.1, ⟨x.2.1, h⟩⟩, Or.inr (Or.inr rfl), by rw [segHead, dif_pos h], ?_⟩)⟩,
        by simp, by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨(nodeVertex_seg_mem s x).1, (nodeVertex_seg_mem s x).2, hend⟩⟩
      rw [cutGlue, if_pos hk]
      show segTail s _ = _
      rw [segTail, dif_neg (by simp only; omega), ← hs.glue _ hk]
      refine congrArg (fun q => Sum.inl (q, s q)) (Point.ext_val ?_ ?_)
      · exact (P.fst_gluePoint ⟨x.1, ⟨x.2.1, h⟩⟩).symm
      · rw [val_gluePoint _ (p := ⟨x.1, ⟨x.2.1, h⟩⟩) hk]
        show P.count x.1 - x.2.1 - 1 = P.count x.1 - 1 - x.2.1
        omega
    · refine ⟨[segTail s x, segHead s x], rfl, ?_,
        List.isChain_pair.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩), by simp, by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨(nodeVertex_seg_mem s x).1, (nodeVertex_seg_mem s x).2⟩⟩
      have := x.2.2
      rw [cutGlue, if_pos hk]
      show some (segHead s x) = some (segTail s _)
      rw [segHead, dif_neg h, segTail, dif_pos (by simp only; omega), vertexOf_glue hk]
  · replace hk : C.kind p.1 = .glued := hk
    have hk' : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hk
    refine ⟨[anchor s (.along p), .inl (P.arc p, !s p), anchor s (P.cutGlue (.along p))], rfl, rfl,
      List.isChain_cons_cons.2 ⟨Or.inl ⟨p, P.arc p, !s p, Or.inl rfl, rfl, rfl⟩,
        List.isChain_pair.2 (Or.inl ⟨P.arc p, P.gluePoint (P.arc p), !s p, Or.inr (Or.inr rfl),
          rfl, ?_⟩)⟩,
      by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨nodeVertex_anchor_mem _,
          vertexOf_mem_cellVertices (cellSetoid_of_sameRegion (P.sameRegion_arc p)), hend⟩⟩
    simp only [cutGlue, if_pos hk, anchor, hs.glue _ hk', hs.arc, Bool.not_not]
  · cases hk

/-- **Along the rim of a region of the cut complex**, within one cell. -/
theorem isShortcut_anchor_of_sameRegion {u v : P.CutDart}
    (h : (C.cut P).SameRegion (cutEquiv P u) (cutEquiv P v)) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (3 * Fintype.card P.CutDart)
      [P.nodeVertex (anchor s u), P.nodeVertex (anchor s v)] (anchor s u) (anchor s v) := by
  let R : P.CutDart → P.CutDart → Prop := fun a b => b = P.cutNext a ∨ a = P.cutNext b
  have hR : Relation.EqvGen R u v := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow, iterate_cut_next] at hn
    rw [← (cutEquiv P).injective hn]
    clear hn h v
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  obtain ⟨l, h₀, h₁, hl, hlen⟩ := exists_chain_length_le_card (fun _ _ => Or.symm) hR
  suffices key : ∀ (l : List P.CutDart), l.IsChain R → ∀ a b, l.head? = some a →
      l.getLast? = some b → ∃ m : List P.SplitNode, m.head? = some (anchor s a) ∧
        m.getLast? = some (anchor s b) ∧ m.IsChain (P.SplitStep s) ∧ m.length ≤ 3 * l.length ∧
        ∀ x ∈ m, P.nodeVertex x ∈ C.cellVertices (P.origin a) by
    obtain ⟨m, hm₀, hm₁, hm, hmlen, hmem⟩ := key l hl u v h₀ h₁
    exact IsShortcut.of_filled (cellFill_of_mem _) hm₀ hm₁ hm
      (hmlen.trans (Nat.mul_le_mul_left 3 hlen)) hmem
  intro l hl
  induction l with
  | nil => simp
  | cons c l ih =>
    intro a b ha hb
    obtain rfl : c = a := by simpa using ha
    cases l with
    | nil =>
      obtain rfl : c = b := by simpa using hb
      exact ⟨[anchor s c], rfl, rfl, List.isChain_singleton _, by simp, by
        simp only [List.mem_singleton, forall_eq]
        exact nodeVertex_anchor_mem c⟩
    | cons c' l =>
      obtain ⟨hcc, hl'⟩ := List.isChain_cons_cons.1 hl
      obtain ⟨m, hm₀, hm₁, hm, hmlen, hmem⟩ :=
        ih hl' c' b rfl (by simpa [List.getLast?_cons_cons] using hb)
      obtain ⟨k, hk₀, hk₁, hk, hklen, hkmem, hcell⟩ : ∃ k : List P.SplitNode,
          k.head? = some (anchor s c) ∧ k.getLast? = some (anchor s c') ∧
          k.IsChain (P.SplitStep s) ∧ k.length ≤ 3 ∧
          (∀ x ∈ k, P.nodeVertex x ∈ C.cellVertices (P.origin c)) ∧
          C.cellSetoid (P.origin c) (P.origin c') := by
        rcases hcc with rfl | rfl
        · obtain ⟨k, hk₀, hk₁, hk, hklen, hkmem⟩ := exists_anchor_cutNext hs c
          exact ⟨k, hk₀, hk₁, hk, hklen, hkmem, cellSetoid_origin_cutNext c⟩
        · obtain ⟨k, hk₀, hk₁, hk, hklen, hkmem⟩ := exists_anchor_cutNext hs c'
          refine ⟨k.reverse, by rwa [List.head?_reverse], by rwa [List.getLast?_reverse],
            List.isChain_reverse.2 (hk.imp fun _ _ e => e.symm), by simpa using hklen,
            fun x hx => ?_, Setoid.symm' _ (cellSetoid_origin_cutNext c')⟩
          rw [cellVertices_eq (cellSetoid_origin_cutNext c')]
          exact hkmem x (List.mem_reverse.1 hx)
      obtain ⟨t, rfl⟩ : ∃ t, m = anchor s c' :: t := by
        cases m with
        | nil => simp at hm₀
        | cons z t => exact ⟨t, by simp at hm₀; rw [hm₀]⟩
      refine ⟨k ++ t, by rw [List.head?_append, hk₀]; rfl, ?_, ?_, ?_, fun x hx => ?_⟩
      · cases t with
        | nil => simpa using hk₁.trans (by simpa using hm₁)
        | cons z t =>
          rw [List.getLast?_append, show (z :: t).getLast? = some (anchor s b) by
            simpa [List.getLast?_cons_cons] using hm₁]
          rfl
      · refine hk.append (List.IsChain.of_cons hm) fun x hx z hz => ?_
        rw [hk₁, Option.mem_def, Option.some.injEq] at hx
        subst hx
        cases t with
        | nil => simp at hz
        | cons z' t =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          exact hz ▸ (List.isChain_cons_cons.1 hm).1
      · simp only [List.length_append, List.length_cons] at hmlen ⊢
        omega
      · rcases List.mem_append.1 hx with hx | hx
        · exact hkmem x hx
        · rw [← cellVertices_eq hcell]
          exact hmem x (List.mem_cons_of_mem _ hx)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
