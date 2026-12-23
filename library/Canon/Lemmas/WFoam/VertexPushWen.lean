import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.Renumber
import Canon.Lemmas.WFoam.VertexOnto

/-!
# Pushing arrow ends off the stem of a vertex, with wens

The injectivity in Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*, for the w-tangled foams, whose skeleta carry wens: there is a linear map from the
formal combinations of arrow diagrams to the algebra of arrow diagrams on two strands that
vanishes on all the relations of arrow diagrams on skeleta with wens, the relations FR, W², CW
and TV among them, and sends a diagram on two strands, placed on the two edges that merge at a
vertex, to its class (`WFoamB.ArrowSpace.exists_vertexPush_wen`). So the placing of the arrow
diagrams on two strands on these two edges is injective
(`WFoamB.ArrowSpace.injective_of_place_vertex_wen`). The orientable case is in
`Canon.Lemmas.WFoam.VertexPushMap`, the surjectivity in `Canon.Lemmas.WFoam.VertexOntoWen`.

The map is the map `WFoamB.VertexPush.pushLin` of the orientable case, which pushes the arrow
ends off the stem and leaves out the wens, with a sign (`WFoamB.VertexPush.wenTerm`): a
diagram with one vertex gets `-1` for every pair of an arrow tail and a wen between this tail
and the vertex on the same edge, where a vertex of the second type counts as a vertex of the
first type with one more wen on each of its three edges (`WFoamB.VertexPush.wenExp`). The
relation FR for a tail changes the number of these pairs by one
(`WFoamB.VertexPush.wenTerm_swapAdj_over`), the relations FR for a head, W² and TV change it
by an even number, and each relation without wens is a relation of the orientable case times
one sign.
-/

namespace WFoamB

open Diagram

namespace VertexPush

open ArrowWord StrandDiagram

/-! ### Tails and wens along a word -/

/-- The tail or the wen that a mark carries: `[false]` for the tail of an arrow, `[true]` for
a wen and nothing for the head of an arrow. -/
def tailWen : Mark → List Bool
  | Mark.over _ => [false]
  | Mark.under _ => []
  | Mark.wen => [true]

/-- The tails and the wens of a word, in order: `false` for a tail, `true` for a wen. -/
def tailsWens (w : List Mark) : List Bool :=
  w.flatMap tailWen

theorem tailsWens_cons (m : Mark) (w : List Mark) :
    tailsWens (m :: w) = tailWen m ++ tailsWens w :=
  List.flatMap_cons

theorem tailsWens_append (u v : List Mark) : tailsWens (u ++ v) = tailsWens u ++ tailsWens v :=
  List.flatMap_append

/-- The number of pairs of a `false` and a `true` further on in a list: for the tails and wens
of a word, the number of pairs of a tail and a wen after it. -/
def wenPairs : List Bool → ℕ
  | [] => 0
  | b :: p => (if b then 0 else p.count true) + wenPairs p

/-- The pairs of a concatenation: those of the two parts, and one for every `false` of the
first part with every `true` of the second. -/
theorem wenPairs_append (p q : List Bool) :
    wenPairs (p ++ q) = wenPairs p + wenPairs q + p.count false * q.count true := by
  induction p with
  | nil => simp [wenPairs]
  | cons b p ih =>
    cases b
    · simp only [List.cons_append, wenPairs, ih, List.count_append, List.count_cons_self,
        Bool.false_eq_true, if_false]
      ring
    · simp only [List.cons_append, wenPairs, ih, if_true, zero_add]
      rw [List.count_cons_of_ne (by decide)]

/-- The exponent of the sign of an edge at the vertex: the number of pairs of a tail of the
edge and a wen between it and the vertex, where `p` lists the tails and wens of the edge read
towards the vertex; at a vertex of the second type (`t = false`) one more wen is counted,
next to the vertex. -/
def edgeExp (t : Bool) (p : List Bool) : ℕ :=
  wenPairs (p ++ if t then [] else [true])

theorem edgeExp_true (p : List Bool) : edgeExp true p = wenPairs p := by
  simp [edgeExp]

theorem edgeExp_false (p : List Bool) : edgeExp false p = wenPairs p + p.count false := by
  simp [edgeExp, wenPairs_append, wenPairs]

/-- Moving a wen past a tail, away from the vertex, adds one pair. -/
theorem edgeExp_swap (t : Bool) (p q : List Bool) :
    edgeExp t (p ++ [false, true] ++ q) = edgeExp t (p ++ [true, false] ++ q) + 1 := by
  cases t
  · simp [edgeExp_false, wenPairs_append, wenPairs, List.count_append]
    ring
  · simp [edgeExp_true, wenPairs_append, wenPairs]
    ring

/-- Removing two neighbouring wens changes the number of pairs by an even number. -/
theorem edgeExp_drop (t : Bool) (p q : List Bool) :
    edgeExp t (p ++ [true, true] ++ q) = edgeExp t (p ++ q) + 2 * p.count false := by
  cases t
  · simp [edgeExp_false, wenPairs_append, wenPairs, List.count_append]
    ring
  · simp [edgeExp_true, wenPairs_append, wenPairs]
    ring

/-- A tail next to the vertex adds a pair at a vertex of the second type only. -/
theorem edgeExp_concat_false (t : Bool) (p : List Bool) :
    edgeExp t (p ++ [false]) = edgeExp t p + if t then 0 else 1 := by
  cases t
  · simp [edgeExp_false, wenPairs_append, wenPairs, List.count_append]
    ring
  · simp [edgeExp_true, wenPairs_append, wenPairs]

/-- A wen next to a vertex of the first type counts as the wen of a vertex of the second
type. -/
theorem edgeExp_true_concat_true (p : List Bool) :
    edgeExp true (p ++ [true]) = edgeExp false p := by
  simp [edgeExp]

/-- A wen next to a vertex of the second type cancels, up to an even number of pairs, with the
wen of this vertex. -/
theorem edgeExp_false_concat_true (p : List Bool) :
    edgeExp false (p ++ [true]) = edgeExp true p + 2 * p.count false := by
  simp [edgeExp_true, edgeExp_false, wenPairs_append, wenPairs, List.count_append]
  ring

/-! ### The tails and wens of the words of the relations -/

/-- Renumbering the arrows keeps the tails and the wens of a word. -/
theorem tailsWens_map (σ : ℕ → ℕ) (w : List Mark) :
    tailsWens (w.map (Mark.map σ)) = tailsWens w := by
  unfold tailsWens
  rw [List.flatMap_map]
  refine List.flatMap_congr fun m _ => ?_
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases m <;> rfl

/-- Moving a wen past the head of an arrow keeps the tails and the wens of a word. -/
theorem tailsWens_swapAdj_under (c : ℕ) :
    ∀ w : List Mark, tailsWens (swapAdj Mark.wen (Mark.under c) w) = tailsWens w
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold swapAdj
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [tailsWens_cons, tailsWens_swapAdj_under c (b :: t), ← tailsWens_cons]

/-- Moving a wen past the tail of an arrow, where the wen stands immediately before the tail,
exchanges the two in the list of the tails and wens of the word. -/
theorem exists_tailsWens_swapAdj_over (c : ℕ) :
    ∀ w : List Mark, [Mark.wen, Mark.over c] <:+: w → ∃ p q : List Bool,
      tailsWens w = p ++ [true, false] ++ q ∧
        tailsWens (swapAdj Mark.wen (Mark.over c) w) = p ++ [false, true] ++ q
  | [], h => by simp at h
  | [_], h => by
    have := h.length_le
    simp at this
  | a :: b :: t, h => by
    unfold swapAdj
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact ⟨[], tailsWens t, rfl, rfl⟩
    · have h2 : [Mark.wen, Mark.over c] <:+: b :: t := by
        rcases List.infix_cons_iff.1 h with h3 | h3
        · obtain ⟨rfl, rfl⟩ : Mark.wen = a ∧ Mark.over c = b := by simpa using h3
          exact absurd ⟨rfl, rfl⟩ h'
        · exact h3
      obtain ⟨p, q, e1, e2⟩ := exists_tailsWens_swapAdj_over c (b :: t) h2
      refine ⟨tailWen a ++ p, q, ?_, ?_⟩
      · rw [tailsWens_cons, e1, List.append_assoc, List.append_assoc, List.append_assoc]
      · rw [tailsWens_cons, e2, List.append_assoc, List.append_assoc, List.append_assoc]

/-- Removing the first two neighbouring wens of a word removes two neighbouring wens from the
list of its tails and wens, or changes nothing. -/
theorem tailsWens_dropWens : ∀ w : List Mark, tailsWens (dropWens w) = tailsWens w ∨
    ∃ p q : List Bool, tailsWens w = p ++ [true, true] ++ q ∧ tailsWens (dropWens w) = p ++ q
  | [] => Or.inl rfl
  | [_] => Or.inl rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨[], tailsWens t, rfl, rfl⟩
    · rcases tailsWens_dropWens (b :: t) with e | ⟨p, q, e1, e2⟩
      · exact Or.inl (by rw [tailsWens_cons, e, ← tailsWens_cons])
      · refine Or.inr ⟨tailWen a ++ p, q, ?_, ?_⟩
        · rw [tailsWens_cons, e1, List.append_assoc, List.append_assoc, List.append_assoc]
        · rw [tailsWens_cons, e2, List.append_assoc]

/-- The two diagrams of a relation that moves an arrow end next to another one have the same
tails and wens along every word, when the moved end is a head or both ends are tails. -/
theorem tailsWens_flatMap_reF {m m' : Mark}
    (h : tailWen m ++ tailWen m' = tailWen m' ++ tailWen m) (w : List Mark) :
    tailsWens (w.flatMap (ArrowFlow.reF m m' true)) =
      tailsWens (w.flatMap (ArrowFlow.reF m m' false)) := by
  unfold tailsWens
  rw [List.flatMap_assoc, List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  unfold ArrowFlow.reF
  by_cases h1 : e = m
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : e = m'
    · rw [if_pos h2, if_pos h2]
      simp only [if_true, Bool.false_eq_true, if_false, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact h
    · rw [if_neg h2, if_neg h2]

/-- Moving the head of an arrow next to another arrow end keeps the tails and the wens of a
word. -/
theorem tailsWens_flatMap_reF_under (a : ℕ) (m' : Mark) (β : Bool) (w : List Mark) :
    tailsWens (w.flatMap (ArrowFlow.reF (Mark.under a) m' β)) = tailsWens w := by
  unfold tailsWens
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  unfold ArrowFlow.reF
  by_cases h1 : e = Mark.under a
  · rw [if_pos h1, h1]
    rfl
  · rw [if_neg h1]
    by_cases h2 : e = m'
    · rw [if_pos h2, h2]
      cases β
      · exact List.append_nil _
      · exact List.append_nil _
    · rw [if_neg h2]
      exact List.flatMap_singleton ..

/-- The number of wens among the tails and wens of a word. -/
theorem count_true_tailsWens (w : List Mark) : (tailsWens w).count true = w.count Mark.wen := by
  induction w with
  | nil => rfl
  | cons m w ih =>
    rw [tailsWens_cons, List.count_append, ih]
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases m
    · rw [List.count_cons_of_ne (over_ne_wen k)]
      exact Nat.zero_add _
    · rw [List.count_cons_of_ne (under_ne_wen k)]
      exact Nat.zero_add _
    · rw [List.count_cons_self]
      exact Nat.add_comm _ _

/-- A list without `true` has no pairs. -/
theorem wenPairs_eq_zero : ∀ {p : List Bool}, p.count true = 0 → wenPairs p = 0
  | [], _ => rfl
  | b :: p, h => by
    have hp : p.count true = 0 := by
      have := List.count_le_count_cons (a := true) (b := b) (l := p)
      omega
    cases b
    · simp [wenPairs, hp, wenPairs_eq_zero hp]
    · simp at h

/-- The tail or the wen of a mark, read backwards. -/
theorem reverse_tailWen (m : Mark) : (tailWen m).reverse = tailWen m := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases m <;> rfl

/-- The tails and the wens of a word with one more mark at its end. -/
theorem tailsWens_concat (w : List Mark) (m : Mark) :
    tailsWens (w ++ [m]) = tailsWens w ++ tailWen m := by
  rw [tailsWens_append]
  exact congrArg _ (List.flatMap_singleton ..)

/-- An arrow end next to the vertex adds a pair when it is a tail and the vertex is of the
second type. -/
theorem edgeExp_append_tailWen (t : Bool) (p : List Bool) {m : Mark} (hm : m ≠ Mark.wen) :
    edgeExp t (p ++ tailWen m) = edgeExp t p + if t then 0 else (tailWen m).length := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl := ArrowFlow.mark_cases m
  · exact edgeExp_concat_false t p
  · change edgeExp t (p ++ []) = edgeExp t p + if t then 0 else 0
    rw [List.append_nil, ite_self, Nat.add_zero]
  · exact absurd rfl hm

/-! ### The sign of a diagram on the vertex -/

/-- The exponent of the sign of a diagram on the vertex of type `t` with the words `wo` on the
outer edge, `wi` on the inner edge and `ws` on the stem: the number of pairs of an arrow tail
and a wen between this tail and the vertex, a vertex of the second type counting as one more
wen on each edge. -/
def wenExpOf (t : Bool) (wo wi ws : List Mark) : ℕ :=
  edgeExp t (tailsWens wo) + edgeExp t (tailsWens wi) + edgeExp t (tailsWens ws).reverse

/-- The exponent of the sign of a diagram with one vertex, read on the edges that start at the
tangle ends `0` and `1` and at the stem of the vertex. -/
def wenExp (d : Diagram Unit) : ℕ :=
  wenExpOf (decide (d.vertices = [true])) (wordFrom d (End.tangle 0))
    (wordFrom d (End.tangle 1)) (wordFrom d (End.leg 0 0))

/-- An arrow end put on the stem, next to the vertex, adds a pair when it is a tail and the
vertex is of the second type. -/
theorem wenExpOf_cons_stem (t : Bool) (wo wi ws : List Mark) {m : Mark} (hm : m ≠ Mark.wen) :
    wenExpOf t wo wi (m :: ws) = wenExpOf t wo wi ws + if t then 0 else (tailWen m).length := by
  unfold wenExpOf
  rw [tailsWens_cons, List.reverse_append, reverse_tailWen, edgeExp_append_tailWen t _ hm]
  omega

/-- An arrow end put on the inner edge, next to the vertex, adds a pair when it is a tail and
the vertex is of the second type. -/
theorem wenExpOf_concat_inner (t : Bool) (wo wi ws : List Mark) {m : Mark} (hm : m ≠ Mark.wen) :
    wenExpOf t wo (wi ++ [m]) ws = wenExpOf t wo wi ws + if t then 0 else (tailWen m).length := by
  unfold wenExpOf
  rw [tailsWens_concat, edgeExp_append_tailWen t _ hm]
  omega

/-- An arrow end put on the outer edge, next to the vertex, adds a pair when it is a tail and
the vertex is of the second type. -/
theorem wenExpOf_concat_outer (t : Bool) (wo wi ws : List Mark) {m : Mark} (hm : m ≠ Mark.wen) :
    wenExpOf t (wo ++ [m]) wi ws = wenExpOf t wo wi ws + if t then 0 else (tailWen m).length := by
  unfold wenExpOf
  rw [tailsWens_concat, edgeExp_append_tailWen t _ hm]
  omega

variable {d d' : Diagram Unit} {wo wi ws : List Mark}

/-- The word of an edge of a diagram whose edges are those of `d` with their words changed by
a map that fixes the empty word. -/
theorem wordFrom_of_strands (g : List Mark → List Mark) (hg : g [] = [])
    (hs : d'.strands = d.strands.map fun s => (s.1, g s.2.1, s.2.2)) (ε : End) :
    wordFrom d' ε = g (wordFrom d ε) := by
  unfold wordFrom strandFrom
  rw [hs, List.find?_map]
  have hc : ((fun s : Strand => decide (s.1 = ε)) ∘ fun s : Strand => (s.1, g s.2.1, s.2.2)) =
      fun s : Strand => decide (s.1 = ε) := rfl
  rw [hc]
  cases d.strands.find? fun s => decide (s.1 = ε) with
  | none => exact hg.symm
  | some s => rfl

/-- The exponent of the sign of a diagram on the vertex, from its words. -/
theorem wenExp_of_onVertex {t : Bool} (hv : d.vertices = [t])
    (h : OnVertex (d.setVertices [true]) wo wi ws) : wenExp d = wenExpOf t wo wi ws := by
  obtain ⟨h0, h1, h2⟩ := wordFrom_of_onVertex h
  have e : decide (d.vertices = [true]) = t := by
    rw [hv]
    cases t <;> rfl
  have h0' : wordFrom d (End.tangle 0) = wo := h0
  have h1' : wordFrom d (End.tangle 1) = wi := h1
  have h2' : wordFrom d (End.leg 0 0) = ws := h2
  unfold wenExp
  rw [e, h0', h1', h2']

/-- A valid diagram with one vertex stays valid when the vertex is given the first type. -/
theorem valid_setVertices_true (hd : d.Valid) (hl : d.vertices.length = 1) :
    (d.setVertices [true]).Valid :=
  (valid_setVertices d [true] hl.symm).2 hd

/-- A map of the words that keeps the arrow ends of every word, in order, keeps validity. -/
theorem valid_mapWords_iff {g : List Mark → List Mark}
    (hg : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen) :
    (d.mapWords g).Valid ↔ d.Valid := by
  have h1 : (d.mapWords g).strandEnds = d.strandEnds := by
    unfold strandEnds
    change (d.strands.map _).flatMap _ = _
    rw [List.flatMap_map]
  have h2 : (d.mapWords g).marks.filter (fun x => x ≠ Mark.wen) =
      d.marks.filter fun x => x ≠ Mark.wen := by
    rw [marks_mapWords]
    unfold marks
    induction d.words with
    | nil => rfl
    | cons w L ih =>
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.filter_append,
        List.filter_append, hg, ih]
  unfold Valid
  rw [h1, h2]
  exact Iff.rfl

/-- A map of the words keeps the shape of a diagram on the vertex. -/
theorem OnVertex.mapWords (h : OnVertex d wo wi ws) (g : List Mark → List Mark) :
    OnVertex (d.mapWords g) (g wo) (g wi) (g ws) := by
  obtain ⟨he, hv, hc, hl, hp⟩ := h
  refine ⟨he, hv, hc, ?_, hp.map fun s : Strand => (s.1, g s.2.1, s.2.2)⟩
  change d.loops.map _ = []
  rw [hl]
  rfl

/-- A map of the words keeps the skeleton. -/
theorem framed_mapWords (g : List Mark → List Mark) (d : Diagram Unit) :
    Framed (d.mapWords g) ↔ Framed d :=
  framed_of_strands (g := fun s => (s.1, g s.2.1, s.2.2)) rfl rfl rfl
    (List.map_eq_nil_iff (f := g)) rfl fun _ => ⟨rfl, rfl⟩

/-- Removing the mark next to an end keeps the skeleton. -/
theorem framed_dropAt (ε : End) (d : Diagram Unit) : Framed (dropAt ε d) ↔ Framed d := by
  refine framed_of_strands (g := fun s => if s.1 = ε then (s.1, s.2.1.tail, s.2.2)
    else if s.2.2 = ε then (s.1, s.2.1.dropLast, s.2.2) else s) rfl rfl rfl Iff.rfl rfl
    fun s => ?_
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- The edges of a diagram on the vertex. -/
theorem OnVertex.eq_of_mem_strands (h : OnVertex d wo wi ws) {s : Strand} (hs : s ∈ d.strands) :
    s = (End.tangle 0, wo, End.leg 0 2) ∨ s = (End.tangle 1, wi, End.leg 0 1) ∨
      s = (End.leg 0 0, ws, End.tangle 2) := by
  have hs' := h.2.2.2.2.subset hs
  simpa only [edges, List.mem_cons, List.not_mem_nil, or_false] using hs'

/-- The mark next to the vertex on the stem of a diagram on the vertex is the first mark of
the stem. -/
theorem OnVertex.head?_of_nextTo (h : OnVertex d wo wi ws) {m : Mark}
    (hn : NextTo m (End.leg 0 0) d) : ws.head? = some m := by
  obtain ⟨s, hs, h1⟩ := hn
  rcases h.eq_of_mem_strands hs with rfl | rfl | rfl
  · rcases h1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact ((by decide : ¬End.tangle 0 = End.leg 0 0) e).elim
    · exact ((by decide : ¬End.leg 0 2 = End.leg 0 0) e).elim
  · rcases h1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact ((by decide : ¬End.tangle 1 = End.leg 0 0) e).elim
    · exact ((by decide : ¬End.leg 0 1 = End.leg 0 0) e).elim
  · rcases h1 with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact ((by decide : ¬End.tangle 2 = End.leg 0 0) e).elim

/-- The mark next to the vertex on the inner edge of a diagram on the vertex is the last mark
of the inner edge. -/
theorem OnVertex.getLast?_inner_of_nextTo (h : OnVertex d wo wi ws) {m : Mark}
    (hn : NextTo m (End.leg 0 1) d) : wi.getLast? = some m := by
  obtain ⟨s, hs, h1⟩ := hn
  rcases h.eq_of_mem_strands hs with rfl | rfl | rfl
  · rcases h1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact ((by decide : ¬End.tangle 0 = End.leg 0 1) e).elim
    · exact ((by decide : ¬End.leg 0 2 = End.leg 0 1) e).elim
  · rcases h1 with ⟨e, -⟩ | ⟨-, e⟩
    · exact ((by decide : ¬End.tangle 1 = End.leg 0 1) e).elim
    · exact e
  · rcases h1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact ((by decide : ¬End.leg 0 0 = End.leg 0 1) e).elim
    · exact ((by decide : ¬End.tangle 2 = End.leg 0 1) e).elim

/-- The mark next to the vertex on the outer edge of a diagram on the vertex is the last mark
of the outer edge. -/
theorem OnVertex.getLast?_outer_of_nextTo (h : OnVertex d wo wi ws) {m : Mark}
    (hn : NextTo m (End.leg 0 2) d) : wo.getLast? = some m := by
  obtain ⟨s, hs, h1⟩ := hn
  rcases h.eq_of_mem_strands hs with rfl | rfl | rfl
  · rcases h1 with ⟨e, -⟩ | ⟨-, e⟩
    · exact ((by decide : ¬End.tangle 0 = End.leg 0 2) e).elim
    · exact e
  · rcases h1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact ((by decide : ¬End.tangle 1 = End.leg 0 2) e).elim
    · exact ((by decide : ¬End.leg 0 1 = End.leg 0 2) e).elim
  · rcases h1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact ((by decide : ¬End.leg 0 0 = End.leg 0 2) e).elim
    · exact ((by decide : ¬End.tangle 2 = End.leg 0 2) e).elim

/-- Removing the mark next to the vertex on the stem of a diagram on the vertex. -/
theorem OnVertex.dropAt_stem (h : OnVertex d wo wi ws) :
    OnVertex (dropAt (End.leg 0 0) d) wo wi ws.tail :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun s : Strand =>
    if s.1 = End.leg 0 0 then (s.1, s.2.1.tail, s.2.2)
    else if s.2.2 = End.leg 0 0 then (s.1, s.2.1.dropLast, s.2.2) else s⟩

/-- Removing the mark next to the vertex on the inner edge of a diagram on the vertex. -/
theorem OnVertex.dropAt_inner (h : OnVertex d wo wi ws) :
    OnVertex (dropAt (End.leg 0 1) d) wo wi.dropLast ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun s : Strand =>
    if s.1 = End.leg 0 1 then (s.1, s.2.1.tail, s.2.2)
    else if s.2.2 = End.leg 0 1 then (s.1, s.2.1.dropLast, s.2.2) else s⟩

/-- Removing the mark next to the vertex on the outer edge of a diagram on the vertex. -/
theorem OnVertex.dropAt_outer (h : OnVertex d wo wi ws) :
    OnVertex (dropAt (End.leg 0 2) d) wo.dropLast wi ws :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun s : Strand =>
    if s.1 = End.leg 0 2 then (s.1, s.2.1.tail, s.2.2)
    else if s.2.2 = End.leg 0 2 then (s.1, s.2.1.dropLast, s.2.2) else s⟩

/-! ### Signs -/

section Sign

variable {R : Type*} [Ring R]

/-- Powers of `-1` whose exponents have an even sum are equal. -/
theorem neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) : (-1 : R) ^ a = (-1) ^ b := by
  have h1 : (-1 : R) ^ b * (-1) ^ b = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow (Even.add_self b)
  calc (-1 : R) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [h1, mul_one]
    _ = (-1) ^ (a + b) * (-1) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1) ^ b := by rw [h.neg_one_pow, one_mul]

/-- Powers of `-1` whose exponents have an odd sum are opposite. -/
theorem neg_one_pow_eq_neg_of_odd_add {a b : ℕ} (h : Odd (a + b)) :
    (-1 : R) ^ a = -1 * (-1) ^ b := by
  have h1 : (-1 : R) ^ b * (-1) ^ b = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow (Even.add_self b)
  calc (-1 : R) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [h1, mul_one]
    _ = (-1) ^ (a + b) * (-1) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = -1 * (-1) ^ b := by rw [h.neg_one_pow]

end Sign

/-! ### The signed map -/

variable (K : Type*) [Field K]

/-- The image of a diagram under the signed map that pushes the arrow ends off the stem: a
diagram with one vertex is sent to the image of the diagram with a vertex of the first type and
the same words, its wens left out, with the sign of the pairs of a tail and a wen between this
tail and the vertex. Every other diagram is sent to zero. -/
noncomputable def wenTerm (d : Diagram Unit) : ArrowAlgebra K 2 :=
  if d.vertices.length = 1 then (-1 : K) ^ wenExp d • pushTerm K (d.setVertices [true]) else 0

/-- The linear map from the formal combinations of arrow diagrams to the algebra of arrow
diagrams on two strands that pushes the arrow ends off the stem of the vertex, with the signs
of the wens. -/
noncomputable def wenLin : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 2 :=
  Finsupp.linearCombination K (wenTerm K)

variable {K}

/-- The image of a diagram with one vertex. -/
theorem wenTerm_of_length (h : d.vertices.length = 1) :
    wenTerm K d = (-1 : K) ^ wenExp d • pushTerm K (d.setVertices [true]) :=
  if_pos h

/-- A diagram that does not have one vertex is sent to zero. -/
theorem wenTerm_of_length_ne (h : d.vertices.length ≠ 1) : wenTerm K d = 0 :=
  if_neg h

/-- A diagram that does not have the skeleton of the vertex, up to the type of its vertex, is
sent to zero. -/
theorem wenTerm_of_not_framed (h : ¬Framed (d.setVertices [true])) : wenTerm K d = 0 := by
  unfold wenTerm
  split_ifs
  · rw [pushTerm_of_not_framed h, smul_zero]
  · rfl

/-- A diagram with a cap is sent to zero. -/
theorem wenTerm_of_caps_ne (h : d.caps ≠ 0) : wenTerm K d = 0 :=
  wenTerm_of_not_framed fun hF => h hF.2.2.1

/-- The image of a valid diagram on the vertex, from its words. -/
theorem wenTerm_of_onVertex {t : Bool} (hd : d.Valid) (hv : d.vertices = [t])
    (h : OnVertex (d.setVertices [true]) wo wi ws) :
    wenTerm K d =
      (-1 : K) ^ wenExpOf t wo wi ws • pushSum K (arrows wo) (arrows wi) (arrows ws) := by
  have hl : d.vertices.length = 1 := by
    rw [hv]
    rfl
  rw [wenTerm_of_length hl, wenExp_of_onVertex hv h,
    pushTerm_of_onVertex (valid_setVertices_true hd hl) h]

/-- The image of a multiple of a diagram. -/
theorem wenLin_single (d : Diagram Unit) (r : K) :
    wenLin K (Finsupp.single d r) = r • wenTerm K d :=
  Finsupp.linearCombination_single K r d

/-- The image of a formal sum of diagrams with integer coefficients. -/
theorem wenLin_formalSum (ts : List (ℤ × Diagram Unit)) :
    wenLin K (ArrowRel.formalSum K ts) = (ts.map fun t => (t.1 : K) • wenTerm K t.2).sum := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => wenLin_single t.2 _

/-- The image of a formal sum of diagrams that all have the same sign: this sign times the
image, under the map without signs, of the sum of the diagrams with a vertex of the first
type. -/
theorem wenLin_formalSum_of (ts : List (ℤ × Diagram Unit)) (c : K)
    (h : ∀ t ∈ ts, wenTerm K t.2 = c • pushTerm K (t.2.setVertices [true])) :
    wenLin K (ArrowRel.formalSum K ts) =
      c • pushLin K (ArrowRel.formalSum K (ts.map fun t => (t.1, t.2.setVertices [true]))) := by
  rw [wenLin_formalSum, pushLin_formalSum, List.map_map, List.smul_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  change (t.1 : K) • wenTerm K t.2 = c • ((t.1 : K) • pushTerm K (t.2.setVertices [true]))
  rw [h t ht, smul_comm]

/-- Two valid diagrams with one vertex each have images that differ by the factor `ε` as soon
as, whenever the first is a diagram on the vertex, so is the second, with the same arrow ends
on each edge and signs that differ by `ε`. -/
theorem wenTerm_eq_smul_of_words (ε : K) (hd : d.Valid) (hd' : d'.Valid)
    (hl : d'.vertices.length = d.vertices.length)
    (hF : Framed (d'.setVertices [true]) → Framed (d.setVertices [true]))
    (h : ∀ (t : Bool) (wo wi ws : List Mark), d.vertices = [t] →
      OnVertex (d.setVertices [true]) wo wi ws →
      ∃ (t' : Bool) (wo' wi' ws' : List Mark), d'.vertices = [t'] ∧
        OnVertex (d'.setVertices [true]) wo' wi' ws' ∧ arrows wo' = arrows wo ∧
        arrows wi' = arrows wi ∧ arrows ws' = arrows ws ∧
        (-1 : K) ^ wenExpOf t' wo' wi' ws' = ε * (-1) ^ wenExpOf t wo wi ws) :
    wenTerm K d' = ε • wenTerm K d := by
  by_cases h1 : d.vertices.length = 1
  · by_cases hFd : Framed (d.setVertices [true])
    · obtain ⟨wo, wi, ws, hon⟩ := hFd.exists_onVertex
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 h1
      obtain ⟨t', wo', wi', ws', ht', hon', eo, ei, es, hsign⟩ := h t wo wi ws ht hon
      rw [wenTerm_of_onVertex hd ht hon, wenTerm_of_onVertex hd' ht' hon', eo, ei, es, hsign,
        mul_smul]
    · rw [wenTerm_of_not_framed hFd, wenTerm_of_not_framed fun h' => hFd (hF h'), smul_zero]
  · rw [wenTerm_of_length_ne h1, wenTerm_of_length_ne (by rw [hl]; exact h1), smul_zero]

/-- Diagrams that are equal as diagrams on a skeleton have the same image. -/
theorem wenTerm_eq_of_same (hd : d.Valid) (hd' : d'.Valid) (h : Same d d') :
    wenTerm K d = wenTerm K d' := by
  have hs := Diagram.Same.setVertices [true] h
  rw [wenTerm_eq_smul_of_words (1 : K) hd hd' (congrArg List.length h.2.1)
    (framed_of_same hs).1 fun t wo wi ws ht hon =>
      ⟨t, wo, wi, ws, h.2.1.trans ht, hon.of_same hs, rfl, rfl, rfl, (one_mul _).symm⟩, one_smul]

/-- The exponent of the sign of a diagram whose edges are those of `d` with their words
changed by a map that fixes the empty word. -/
theorem wenExp_of_strands (g : List Mark → List Mark) (hg : g [] = [])
    (hs : d'.strands = d.strands.map fun s => (s.1, g s.2.1, s.2.2))
    (hv : d'.vertices = d.vertices) :
    wenExp d' = wenExpOf (decide (d.vertices = [true])) (g (wordFrom d (End.tangle 0)))
      (g (wordFrom d (End.tangle 1))) (g (wordFrom d (End.leg 0 0))) := by
  unfold wenExp
  rw [hv, wordFrom_of_strands g hg hs, wordFrom_of_strands g hg hs, wordFrom_of_strands g hg hs]

/-- Renumbering the arrows of a diagram does not change its image. -/
theorem wenTerm_mapMarks (hd : d.Valid) (σ : ℕ → ℕ) (hd' : (d.mapMarks (Mark.map σ)).Valid) :
    wenTerm K (d.mapMarks (Mark.map σ)) = wenTerm K d := by
  by_cases h1 : d.vertices.length = 1
  · have e : wenExp (d.mapMarks (Mark.map σ)) = wenExp d := by
      rw [wenExp_of_strands (d := d) (d' := d.mapMarks (Mark.map σ)) (List.map (Mark.map σ)) rfl
        rfl rfl]
      unfold wenExpOf wenExp
      rw [tailsWens_map, tailsWens_map, tailsWens_map]
      rfl
    rw [wenTerm_of_length h1, wenTerm_of_length (d := d.mapMarks (Mark.map σ)) h1, e]
    exact congrArg _ (pushTerm_mapMarks (valid_setVertices_true hd h1) σ
      (valid_setVertices_true hd' h1))
  · rw [wenTerm_of_length_ne h1, wenTerm_of_length_ne (d := d.mapMarks (Mark.map σ)) h1]

/-! ### The relations without wens -/

/-- A formal sum of diagrams that do not have one vertex is sent to zero. -/
theorem wenLin_formalSum_of_length_ne (ts : List (ℤ × Diagram Unit))
    (h : ∀ t ∈ ts, t.2.vertices.length ≠ 1) : wenLin K (ArrowRel.formalSum K ts) = 0 := by
  rw [wenLin_formalSum]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  rw [wenTerm_of_length_ne (h t ht), smul_zero]

/-- The two diagrams of a relation that moves an arrow end next to another one have the same
sign, when the moved end is a head or both ends are tails. -/
theorem wenExp_reattach_congr {m m' : Mark}
    (h : tailWen m ++ tailWen m' = tailWen m' ++ tailWen m) (d : Diagram Unit) :
    wenExp (ArrowRel.reattach d m m' false) = wenExp (ArrowRel.reattach d m m' true) := by
  rw [wenExp_of_strands (d := d) (d' := ArrowRel.reattach d m m' false)
      (fun w => w.flatMap (ArrowFlow.reF m m' false)) rfl rfl rfl,
    wenExp_of_strands (d := d) (d' := ArrowRel.reattach d m m' true)
      (fun w => w.flatMap (ArrowFlow.reF m m' true)) rfl rfl rfl]
  unfold wenExpOf
  rw [tailsWens_flatMap_reF h, tailsWens_flatMap_reF h, tailsWens_flatMap_reF h]

/-- Moving the head of an arrow next to another arrow end does not change the sign. -/
theorem wenExp_reattach_under (a : ℕ) (m' : Mark) (β : Bool) (d : Diagram Unit) :
    wenExp (ArrowRel.reattach d (Mark.under a) m' β) = wenExp d := by
  rw [wenExp_of_strands (d := d) (d' := ArrowRel.reattach d (Mark.under a) m' β)
      (fun w => w.flatMap (ArrowFlow.reF (Mark.under a) m' β)) rfl rfl rfl]
  unfold wenExpOf wenExp
  rw [tailsWens_flatMap_reF_under, tailsWens_flatMap_reF_under, tailsWens_flatMap_reF_under]
  rfl

/-- The signed map kills the relation TC. -/
theorem wenLin_tc (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    wenLin K (ArrowRel.formalSum K (ArrowRel.tcTerms d i j)) = 0 := by
  by_cases h1 : d.vertices.length = 1
  · rw [wenLin_formalSum_of _
      ((-1 : K) ^ wenExp (ArrowRel.reattach d (Mark.over i) (Mark.over j) true)) fun t ht => ?_]
    · exact (congrArg (_ • ·) (pushLin_tc (d := d.setVertices [true])
        (valid_setVertices_true hd h1) hi hj hij)).trans (smul_zero _)
    · simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact wenTerm_of_length (d := ArrowRel.reattach d _ _ true) h1
      · exact (wenTerm_of_length (d := ArrowRel.reattach d _ _ false) h1).trans
          (by rw [wenExp_reattach_congr (m := Mark.over i) (m' := Mark.over j) rfl])
  · refine wenLin_formalSum_of_length_ne _ fun t ht => ?_
    simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact h1

/-- The signed map kills the relation RI. -/
theorem wenLin_ri (hd : d.Valid) {i : ℕ} (hi : i < d.chords.length) :
    wenLin K (ArrowRel.formalSum K (ArrowRel.riTerms d i)) = 0 := by
  by_cases h1 : d.vertices.length = 1
  · rw [wenLin_formalSum_of _ ((-1 : K) ^ wenExp d) fun t ht => ?_]
    · exact (congrArg (_ • ·) (pushLin_ri (d := d.setVertices [true])
        (valid_setVertices_true hd h1) hi)).trans (smul_zero _)
    · simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;>
        exact (wenTerm_of_length (d := ArrowRel.reattach d _ _ _) h1).trans
          (by rw [wenExp_reattach_under])
  · refine wenLin_formalSum_of_length_ne _ fun t ht => ?_
    simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact h1

/-- The signed map kills the relation 4T. -/
theorem wenLin_fourT (hd : d.Valid) {i j : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hij : i ≠ j) :
    wenLin K (ArrowRel.formalSum K (ArrowRel.fourTTerms d i j)) = 0 := by
  by_cases h1 : d.vertices.length = 1
  · rw [wenLin_formalSum_of _ ((-1 : K) ^ wenExp d) fun t ht => ?_]
    · exact (congrArg (_ • ·) (pushLin_fourT (d := d.setVertices [true])
        (valid_setVertices_true hd h1) hi hj hij)).trans (smul_zero _)
    · simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact (wenTerm_of_length (d := ArrowRel.reattach d _ _ _) h1).trans
          (by rw [wenExp_reattach_under])
  · refine wenLin_formalSum_of_length_ne _ fun t ht => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact h1

/-- The signed map kills the relation CP. -/
theorem wenLin_cp {k : ℕ} (hk : k < d.caps) (i : ℕ) :
    wenLin K (Finsupp.single (ArrowRel.cpTerm d k i) 1) = 0 := by
  rw [wenLin_single, wenTerm_of_caps_ne, smul_zero]
  have hc : (ArrowRel.cpTerm d k i).caps = d.caps := rfl
  omega

/-- The signed map kills the relation VI. -/
theorem wenLin_vi (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length) {m : Mark}
    (hm : m ∈ d.marks) (hw : m ≠ Mark.wen) :
    wenLin K (ArrowRel.formalSum K (ArrowRel.viTerms d v m)) = 0 := by
  by_cases h1 : d.vertices.length = 1
  · have hpush : pushLin K (ArrowRel.formalSum K
        ((ArrowRel.viTerms d v m).map fun t => (t.1, t.2.setVertices [true]))) = 0 := by
      have e : ((ArrowRel.viTerms d v m).map fun t => (t.1, t.2.setVertices [true])) =
          ArrowRel.viTerms (d.setVertices [true]) v m := by
        unfold ArrowRel.viTerms
        rw [List.map_map]
        rfl
      rw [e]
      exact pushLin_vi (d := d.setVertices [true]) (valid_setVertices_true hd h1)
        (Nat.lt_of_lt_of_eq hv h1) hm hw
    by_cases hF : Framed (d.setVertices [true])
    · obtain ⟨wo, wi, ws, hon⟩ := hF.exists_onVertex
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 h1
      have hv0 : v = 0 := by omega
      subst hv0
      have hon' := hon.bindMarks (ArrowFlow.rmF m)
      rw [wenLin_formalSum_of _ ((-1 : K) ^ (wenExpOf t (wo.flatMap (ArrowFlow.rmF m))
        (wi.flatMap (ArrowFlow.rmF m)) (ws.flatMap (ArrowFlow.rmF m)) +
          if t then 0 else (tailWen m).length)) fun y hy => ?_, hpush, smul_zero]
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      rw [wenTerm_of_length (d := insertAt (End.leg 0 l) m (d.bindMarks _)) h1]
      congr 2
      fin_cases l
      · exact (wenExp_of_onVertex (d := insertAt (End.leg 0 0) m (d.bindMarks (ArrowFlow.rmF m)))
          ht (hon'.insertAt_stem m)).trans (wenExpOf_cons_stem t _ _ _ hw)
      · exact (wenExp_of_onVertex (d := insertAt (End.leg 0 1) m (d.bindMarks (ArrowFlow.rmF m)))
          ht (hon'.insertAt_inner m)).trans (wenExpOf_concat_inner t _ _ _ hw)
      · exact (wenExp_of_onVertex (d := insertAt (End.leg 0 2) m (d.bindMarks (ArrowFlow.rmF m)))
          ht (hon'.insertAt_outer m)).trans (wenExpOf_concat_outer t _ _ _ hw)
    · rw [wenLin_formalSum_of _ 0 fun y hy => ?_, zero_smul]
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      rw [zero_smul]
      exact wenTerm_of_not_framed fun h' =>
        hF ((framed_bindMarks _ _).1 ((framed_insertAt _ _ _).1 h'))
  · refine wenLin_formalSum_of_length_ne _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    exact h1

/-! ### The relations of wens -/

/-- A map of words that keeps the arrow ends of every word, in order, keeps the ends of its
arrows. -/
theorem arrows_of_filter {g : List Mark → List Mark}
    (hf : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (w : List Mark) : arrows (g w) = arrows w := by
  rw [← arrows_filter (g w), hf, arrows_filter]

/-- The image of a valid diagram whose words are changed by a map that keeps the arrow ends of
every word, in order: the image of the diagram, up to the factor `ε` by which the signs
differ. -/
theorem wenTerm_mapWords (ε : K) {g : List Mark → List Mark} (hd : d.Valid)
    (hf : ∀ w, (g w).filter (fun x => x ≠ Mark.wen) = w.filter fun x => x ≠ Mark.wen)
    (hs : ∀ (t : Bool) (wo wi ws : List Mark), d.vertices = [t] →
      OnVertex (d.setVertices [true]) wo wi ws →
      (-1 : K) ^ wenExpOf t (g wo) (g wi) (g ws) = ε * (-1) ^ wenExpOf t wo wi ws) :
    wenTerm K (d.mapWords g) = ε • wenTerm K d :=
  wenTerm_eq_smul_of_words ε hd ((valid_mapWords_iff hf).2 hd) rfl
    (framed_mapWords g (d.setVertices [true])).1 fun t wo wi ws ht hon =>
      ⟨t, g wo, g wi, g ws, ht, hon.mapWords g, arrows_of_filter hf wo, arrows_of_filter hf wi,
        arrows_of_filter hf ws, hs t wo wi ws ht hon⟩

/-- Diagrams on the vertex whose three edges have exponents of the same parities have the same
sign. -/
theorem neg_one_pow_wenExpOf_congr (K : Type*) [Field K] (t : Bool)
    {wo wi ws wo' wi' ws' : List Mark}
    (ho : Even (edgeExp t (tailsWens wo') + edgeExp t (tailsWens wo)))
    (hi : Even (edgeExp t (tailsWens wi') + edgeExp t (tailsWens wi)))
    (hs : Even (edgeExp t (tailsWens ws').reverse + edgeExp t (tailsWens ws).reverse)) :
    (-1 : K) ^ wenExpOf t wo' wi' ws' = (-1) ^ wenExpOf t wo wi ws := by
  refine neg_one_pow_eq_of_even_add ?_
  unfold wenExpOf
  rw [Nat.even_iff] at ho hi hs ⊢
  omega

/-- A wen moved past the head of an arrow does not change the image. -/
theorem wenTerm_swapAdj_under (hd : d.Valid) (c : ℕ) :
    wenTerm K (d.mapWords (swapAdj Mark.wen (Mark.under c))) = wenTerm K d := by
  rw [wenTerm_mapWords (1 : K) hd (filter_swapAdj_wen _) fun t wo wi ws _ _ => ?_, one_smul]
  unfold wenExpOf
  rw [tailsWens_swapAdj_under, tailsWens_swapAdj_under, tailsWens_swapAdj_under, one_mul]

/-- Removing two neighbouring wens from a word changes the exponents of its edge, read in either
direction, by even numbers. -/
theorem even_edgeExp_dropWens (t : Bool) (w : List Mark) :
    Even (edgeExp t (tailsWens (dropWens w)) + edgeExp t (tailsWens w)) ∧
      Even (edgeExp t (tailsWens (dropWens w)).reverse + edgeExp t (tailsWens w).reverse) := by
  rcases tailsWens_dropWens w with e | ⟨p, q, e1, e2⟩
  · rw [e]
    exact ⟨Even.add_self _, Even.add_self _⟩
  · have r : (p ++ [true, true] ++ q).reverse = q.reverse ++ [true, true] ++ p.reverse := by
      simp
    rw [e1, e2, r, List.reverse_append, edgeExp_drop, edgeExp_drop, Nat.even_iff, Nat.even_iff]
    omega

/-- Removing two neighbouring wens from every word does not change the image. -/
theorem wenTerm_dropWens (hd : d.Valid) : wenTerm K (d.mapWords dropWens) = wenTerm K d := by
  rw [wenTerm_mapWords (1 : K) hd filter_dropWens fun t wo wi ws _ _ => ?_, one_smul]
  rw [one_mul]
  exact neg_one_pow_wenExpOf_congr K t (even_edgeExp_dropWens t wo).1
    (even_edgeExp_dropWens t wi).1 (even_edgeExp_dropWens t ws).2

/-- A word that does not contain `x` immediately before `y` is not changed by `swapAdj x y`. -/
theorem swapAdj_of_not_infix (x y : Mark) : ∀ w : List Mark, ¬[x, y] <:+: w → swapAdj x y w = w
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    unfold swapAdj
    have h1 : ¬(a = x ∧ b = y) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨[], t, rfl⟩
    rw [if_neg h1, swapAdj_of_not_infix x y (b :: t) fun hh => h (List.infix_cons hh)]

/-- Moving a wen past the tail that follows it adds one to the exponent of an outer or inner
edge and takes one from the exponent of the stem. -/
theorem edgeExp_swapAdj_over (t : Bool) (c : ℕ) (w : List Mark) :
    edgeExp t (tailsWens (swapAdj Mark.wen (Mark.over c) w)) =
        edgeExp t (tailsWens w) + (if [Mark.wen, Mark.over c] <:+: w then 1 else 0) ∧
      edgeExp t (tailsWens w).reverse =
        edgeExp t (tailsWens (swapAdj Mark.wen (Mark.over c) w)).reverse +
          if [Mark.wen, Mark.over c] <:+: w then 1 else 0 := by
  by_cases h : [Mark.wen, Mark.over c] <:+: w
  · obtain ⟨p, q, e1, e2⟩ := exists_tailsWens_swapAdj_over c w h
    have r1 : (p ++ [true, false] ++ q).reverse = q.reverse ++ [false, true] ++ p.reverse := by
      simp
    have r2 : (p ++ [false, true] ++ q).reverse = q.reverse ++ [true, false] ++ p.reverse := by
      simp
    rw [if_pos h, e1, e2, r1, r2]
    exact ⟨edgeExp_swap t p q, edgeExp_swap t _ _⟩
  · rw [if_neg h, swapAdj_of_not_infix _ _ w h]
    exact ⟨rfl, rfl⟩

/-- A word that contains a wen immediately before the tail of the arrow `c` contains this
tail. -/
theorem ite_infix_le_count (c : ℕ) (w : List Mark) :
    (if [Mark.wen, Mark.over c] <:+: w then 1 else 0) ≤ w.count (Mark.over c) := by
  split_ifs with h
  · have h1 := h.sublist.count_le (Mark.over c)
    have h2 : [Mark.wen, Mark.over c].count (Mark.over c) = 1 := by
      rw [List.count_cons_of_ne (over_ne_wen c).symm, List.count_cons_self]
      rfl
    omega
  · exact Nat.zero_le _

/-- A wen moved past the tail of the arrow after it changes the sign of the image. -/
theorem wenTerm_swapAdj_over (hd : d.Valid) {c : ℕ} (hc : c < d.chords.length)
    (hb : Before Mark.wen (Mark.over c) d) :
    wenTerm K (d.mapWords (swapAdj Mark.wen (Mark.over c))) = -wenTerm K d := by
  rw [wenTerm_mapWords (-1 : K) hd (filter_swapAdj_wen _) fun t wo wi ws _ hon => ?_,
    neg_one_smul]
  refine neg_one_pow_eq_neg_of_odd_add ?_
  obtain ⟨eo, -⟩ := edgeExp_swapAdj_over t c wo
  obtain ⟨ei, -⟩ := edgeExp_swapAdj_over t c wi
  obtain ⟨-, es⟩ := edgeExp_swapAdj_over t c ws
  have b1 := ite_infix_le_count c wo
  have b2 := ite_infix_le_count c wi
  have b3 := ite_infix_le_count c ws
  have hcount : wo.count (Mark.over c) + wi.count (Mark.over c) + ws.count (Mark.over c) = 1 := by
    have h1 : d.marks.count (Mark.over c) = 1 := hd.count_over hc
    have h2 : d.marks.Perm (wo ++ (wi ++ ws)) := hon.marks_perm
    rw [h2.count_eq, List.count_append, List.count_append] at h1
    omega
  have hex : 1 ≤ (if [Mark.wen, Mark.over c] <:+: wo then 1 else 0) +
      (if [Mark.wen, Mark.over c] <:+: wi then 1 else 0) +
        if [Mark.wen, Mark.over c] <:+: ws then 1 else 0 := by
    obtain ⟨w, hw, hinf⟩ := hb
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      rcases hon.eq_of_mem_strands hs with rfl | rfl | rfl
      · rw [if_pos hinf]
        omega
      · rw [if_pos hinf]
        omega
      · rw [if_pos hinf]
        omega
    · have hl : d.loops = [] := hon.2.2.2.1
      rw [hl] at hw
      exact absurd hw List.not_mem_nil
  unfold wenExpOf
  rw [Nat.odd_iff]
  omega

/-- Three wens next to the vertex, one on each edge, change the type of the vertex: the two
diagrams have the same sign. -/
theorem neg_one_pow_wenExpOf_wens (K : Type*) [Field K] (t : Bool) (wo wi ws : List Mark) :
    (-1 : K) ^ wenExpOf (!t) wo wi ws =
      (-1) ^ wenExpOf t (wo ++ [Mark.wen]) (wi ++ [Mark.wen]) (Mark.wen :: ws) := by
  refine neg_one_pow_eq_of_even_add ?_
  unfold wenExpOf
  rw [tailsWens_concat, tailsWens_concat, tailsWens_cons, List.reverse_append]
  change Even (_ + (edgeExp t (tailsWens wo ++ [true]) + edgeExp t (tailsWens wi ++ [true]) +
    edgeExp t ((tailsWens ws).reverse ++ [true])))
  cases t
  · rw [edgeExp_false_concat_true, edgeExp_false_concat_true, edgeExp_false_concat_true,
      Bool.not_false, Nat.even_iff]
    omega
  · rw [edgeExp_true_concat_true, edgeExp_true_concat_true, edgeExp_true_concat_true,
      Bool.not_true]
    exact Even.add_self _

/-- Removing three wens next to the vertex, one on each edge, and changing the type of the
vertex does not change the image. -/
theorem wenTerm_dropAt_legs (hd : d.Valid) {v : ℕ} (hv : v < d.vertices.length)
    (h0 : NextTo Mark.wen (End.leg v 0) d)
    (h1 : NextTo Mark.wen (End.leg v 1) (dropAt (End.leg v 0) d))
    (h2 : NextTo Mark.wen (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)))
    (hd' : ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)).Valid) :
    wenTerm K ((dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).setVertices
      (d.vertices.modify v not)) = wenTerm K d := by
  by_cases hl : d.vertices.length = 1
  · have hv0 : v = 0 := by omega
    subst hv0
    rw [wenTerm_eq_smul_of_words (1 : K) hd hd' (List.length_modify ..) ?_ ?_, one_smul]
    · intro hF
      exact (framed_dropAt _ _).1 ((framed_dropAt _ _).1 ((framed_dropAt _ _).1 hF))
    · intro t wo wi ws ht hon
      have hon1 := hon.dropAt_stem
      have hon2 := hon1.dropAt_inner
      have hs : Mark.wen :: ws.tail = ws := List.cons_head?_tail (hon.head?_of_nextTo h0)
      have hi : wi.dropLast ++ [Mark.wen] = wi :=
        List.dropLast_append_getLast? _ (hon1.getLast?_inner_of_nextTo h1)
      have ho : wo.dropLast ++ [Mark.wen] = wo :=
        List.dropLast_append_getLast? _ (hon2.getLast?_outer_of_nextTo h2)
      refine ⟨!t, wo.dropLast, wi.dropLast, ws.tail, ?_, hon2.dropAt_outer, ?_, ?_, ?_, ?_⟩
      · change d.vertices.modify 0 not = [!t]
        rw [ht]
        rfl
      · conv_rhs => rw [← ho, arrows_append]
        exact (List.append_nil _).symm
      · conv_rhs => rw [← hi, arrows_append]
        exact (List.append_nil _).symm
      · conv_rhs => rw [← hs, arrows_cons_wen]
      · rw [one_mul, neg_one_pow_wenExpOf_wens K t, ho, hi, hs]
  · rw [wenTerm_of_length_ne hl, wenTerm_of_length_ne]
    change (d.vertices.modify v not).length ≠ 1
    rwa [List.length_modify]

/-! ### Diagrams on two strands, placed on the vertex -/

/-- A diagram on two strands placed on the two edges that merge at the vertex is sent to its
class. -/
theorem wenTerm_place (D : StrandDiagram 2) :
    wenTerm K (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D) =
      ArrowAlgebra.of K D := by
  have hon : OnVertex
      ((StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D).setVertices [true])
      ((D.1 0).map ofEnd) ((D.1 1).map ofEnd) [] := by
    rw [place_vertex]
    exact onVertex_diagram _ _ _ _
  have hz : ∀ w : List (ℕ ⊕ ℕ), edgeExp true (tailsWens (w.map ofEnd)) = 0 := by
    intro w
    rw [edgeExp_true]
    refine wenPairs_eq_zero ?_
    rw [count_true_tailsWens]
    exact List.count_eq_zero.2 fun h => by
      obtain ⟨y, -, hy⟩ := List.mem_map.1 h
      exact ofEnd_ne_wen y hy
  have he : wenExp (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D) = 0 := by
    rw [wenExp_of_onVertex (t := true) rfl hon]
    unfold wenExpOf
    rw [hz, hz]
    rfl
  rw [wenTerm_of_length (d := StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D)
    rfl, he, pow_zero, one_smul]
  exact pushTerm_place D

end VertexPush

namespace ArrowSpace

/-- The injectivity in Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*, for the relations of arrow diagrams on skeleta with wens: there is a linear map
from the formal combinations of arrow diagrams to the algebra of arrow diagrams on two strands
that vanishes on these relations, the relations FR, W², CW and TV of wens among them, and sends
every combination of diagrams on two strands, placed on the two edges that merge at a vertex,
to its class. The map pushes the arrow ends off the stem of the vertex, leaves out the wens and
gives a diagram the sign `-1` for every pair of an arrow tail and a wen between this tail and
the vertex, a vertex of the second type counting as a vertex of the first type with a wen on
each of its edges. So placing on these two edges adds no relation between arrow diagrams on two
strands. -/
theorem exists_vertexPush_wen (K : Type*) [Field K] :
    ∃ Φ : (Diagram Unit →₀ K) →ₗ[K] ArrowAlgebra K 2,
      (∀ r ∈ ArrowRel K false, Φ r = 0) ∧
      ∀ x : MonoidAlgebra K (StrandDiagram 2),
        Φ (Finsupp.mapDomain
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff) =
            ArrowAlgebra.mk K 2 x := by
  refine ⟨VertexPush.wenLin K, fun r hr => ?_, fun x => ?_⟩
  · refine forall_mem_arrowRel K false (P := fun r => VertexPush.wenLin K r = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
    · intro d d' hd hd' h
      rw [map_sub, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_eq_of_same hd hd' h, sub_self]
    · intro d σ hd hd'
      rw [map_sub, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_mapMarks hd σ hd', sub_self]
    · exact fun d a b hd ha hb hab => VertexPush.wenLin_tc hd ha hb hab
    · exact fun d a b hd ha hb hab => VertexPush.wenLin_fourT hd ha hb hab
    · exact fun d a hd ha => VertexPush.wenLin_ri hd ha
    · exact fun d v m hd hv hm hw => VertexPush.wenLin_vi hd hv hm hw
    · exact fun d k a _ hk _ => VertexPush.wenLin_cp hk a
    · intro _ d c hd _ _
      rw [map_sub, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_swapAdj_under hd c, sub_self]
    · intro _ d hd _
      rw [map_sub, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_dropWens hd, sub_self]
    · intro _ d k _ hk _ _
      rw [map_sub, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_of_caps_ne (d := d) (by omega),
        VertexPush.wenTerm_of_caps_ne (d := dropAt (End.cap k) d)
          (by change d.caps ≠ 0; omega), sub_self]
    · intro _ d v hd hv h0 h1 h2 hd'
      rw [map_sub, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_dropAt_legs hd hv h0 h1 h2 hd', sub_self]
    · intro _ d c hd hc hb
      rw [map_add, VertexPush.wenLin_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_swapAdj_over hd hc hb, one_smul, one_smul, add_neg_cancel]
  · refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
    · change VertexPush.wenLin K (Finsupp.mapDomain _ 0) = _
      rw [Finsupp.mapDomain_zero, map_zero, map_zero]
    · intro y z hy hz
      change VertexPush.wenLin K (Finsupp.mapDomain _ (y.coeff + z.coeff)) = _
      rw [Finsupp.mapDomain_add, map_add, map_add, hy, hz]
    · intro D r
      rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, VertexPush.wenLin_single,
        VertexPush.wenTerm_place]
      unfold ArrowAlgebra.of
      rw [← map_smul, MonoidAlgebra.smul_single', mul_one]

/-- Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, for
the w-tangled foams: a linear map from the algebra of arrow diagrams on two strands to the
space of arrow diagrams on skeleta with wens that sends the class of a combination of diagrams
on two strands to the class of the combination placed on the two edges that merge at a vertex
is injective. The relations of arrow diagrams on the vertex, VI and the relations of wens among
them, add no relation between the diagrams on two strands. -/
theorem injective_of_place_vertex_wen (K : Type*) [Field K]
    (φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      ArrowSpace.mk K false (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) :
    Function.Injective φ := by
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_vertexPush_wen K
  have hle : ideal K false ≤ LinearMap.ker Φ := by
    rw [ideal_eq_span]
    exact Submodule.span_le.2 hΦ
  refine Function.LeftInverse.injective (g := (ideal K false).liftQ Φ hle) fun a => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (ideal K false).liftQ Φ hle (φ (ArrowAlgebra.mk K 2 x)) = ArrowAlgebra.mk K 2 x
  rw [hφ]
  exact hΦp x

end ArrowSpace

end WFoamB
