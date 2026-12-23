/-
The nodes of the picture of a trivalent tangle, with names at their ends.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.PictureNodes
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Values
import Canon.Lemmas.WFoam.SKTG.Isotopy.Weave

/-!
# The nodes of the picture of a trivalent tangle

The nodes of a picture are given by values at the places of a Gauss diagram: colours, directions and
names. The two ends of a piece have the same name.

## Main definition

* `RefinedNotions.TrivalentIsotopy.pictureNodes`: the nodes of a picture with given crossings, vertices
  and circles.

## Main result

* `RefinedNotions.TrivalentIsotopy.nodup_names`: different pieces have different names.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered BordismPresentation.StringNets

variable {κ κ' : Type*} {F F' : Mark → Bool → TangleEnd Label × κ}
  {E E' : End → TangleEnd Label × κ} {s : List Bool} {V : List Vertex} {Z : List (Label × κ)}

/-- The node of the crossing number `c`, which has the sign `b`. The values `F` at the two sides of
its marks are colours, directions and names. -/
def crossingNode (F : Mark → Bool → TangleEnd Label × κ) (c : ℕ) (b : Bool) : PictureNode κ :=
  .crossing (F (pieceMark b c) false).1.1 (F (legMark b c) false).1.1 b
    (F (pieceMark b c) false).2 (F (legMark b c) false).2 (F (pieceMark b c) true).2
    (F (legMark b c) true).2

/-- The node of a vertex, with the names at its legs. -/
def vertexNode (E : End → TangleEnd Label × κ) (v : Vertex) : PictureNode κ :=
  .vertex v fun l => (E (End.leg v.number l)).2

/-- The nodes of a picture whose crossings have the signs `s`, with the vertices `V` and the circles
`Z`. -/
def pictureNodes (F : Mark → Bool → TangleEnd Label × κ) (E : End → TangleEnd Label × κ)
    (s : List Bool) (V : List Vertex) (Z : List (Label × κ)) : Multiset (PictureNode κ) :=
  ↑((List.range s.length).map (fun c => crossingNode F c (s.getD c true)) ++
    V.map (vertexNode E) ++ Z.map fun a => PictureNode.circle a.1 a.2)

/-- The crossing of two strands of a word as a node. -/
theorem cross_eq_crossingNode {a b : TangleEnd Label} {o : Bool} {x y x' y' : κ} {c : ℕ}
    (hx : F (pieceMark o c) (!a.2) = (a, x)) (hx' : F (pieceMark o c) a.2 = (a.flip, x'))
    (hy : F (legMark o c) (!b.2) = (b, y)) (hy' : F (legMark o c) b.2 = (b.flip, y')) :
    PictureNode.cross a b o x y x' y' = crossingNode F c ((a.2 == b.2) == o) := by
  obtain ⟨i, _ | _⟩ := a <;> obtain ⟨j, _ | _⟩ := b <;> cases o <;>
    simp_all [PictureNode.cross, crossingNode, pieceMark, legMark, TangleEnd.flip]

theorem crossingNode_congr {c c' : ℕ} (h : ∀ o, F (pieceMark o c) = F' (pieceMark o c'))
    (b : Bool) : crossingNode F c b = crossingNode F' c' b := by
  rw [crossingNode, crossingNode, h b, legMark_eq, legMark_eq, h]

theorem pictureNodes_congr (hF : ∀ c < s.length, ∀ o, F (pieceMark o c) = F' (pieceMark o c))
    (hE : ∀ v ∈ V, ∀ l, E (End.leg v.number l) = E' (End.leg v.number l)) :
    pictureNodes F E s V Z = pictureNodes F' E' s V Z := by
  have h1 : (List.range s.length).map (fun c => crossingNode F c (s.getD c true)) =
      (List.range s.length).map fun c => crossingNode F' c (s.getD c true) :=
    List.map_congr_left fun c hc => crossingNode_congr (hF c (List.mem_range.1 hc)) _
  have h2 : V.map (vertexNode E) = V.map (vertexNode E') := List.map_congr_left fun v hv => by
    simp [vertexNode, hE v hv]
  rw [pictureNodes, h1, h2, pictureNodes]

/-- The nodes with other names. -/
theorem map_pictureNodes (σ : κ → κ') : (pictureNodes F E s V Z).map (PictureNode.map σ) =
    pictureNodes (fun x i => Prod.map id σ (F x i)) (fun e => Prod.map id σ (E e)) s V
      (Z.map (Prod.map id σ)) := by
  simp only [pictureNodes, Multiset.map_coe, List.map_append, List.map_map]
  rfl

theorem pictureNodes_concat_crossing {b : Bool} :
    pictureNodes F E (s ++ [b]) V Z = crossingNode F s.length b ::ₘ pictureNodes F E s V Z := by
  have h1 : (List.range s.length).map (fun c => crossingNode F c ((s ++ [b]).getD c true)) =
      (List.range s.length).map fun c => crossingNode F c (s.getD c true) :=
    List.map_congr_left fun c hc => by rw [List.getD_append _ _ _ _ (List.mem_range.1 hc)]
  rw [pictureNodes, pictureNodes, Multiset.cons_coe, Multiset.coe_eq_coe, List.length_append,
    List.length_singleton, List.range_succ, List.map_append, h1]
  simp

theorem pictureNodes_concat_vertex {v : Vertex} :
    pictureNodes F E s (V ++ [v]) Z = vertexNode E v ::ₘ pictureNodes F E s V Z := by
  rw [pictureNodes, pictureNodes, Multiset.cons_coe, Multiset.coe_eq_coe, List.map_append,
    ← List.append_assoc]
  exact (List.Perm.of_eq (List.append_assoc _ _ _)).trans List.perm_middle

theorem pictureNodes_cons_circle {a : Label × κ} :
    pictureNodes F E s V (a :: Z) = .circle a.1 a.2 ::ₘ pictureNodes F E s V Z := by
  rw [pictureNodes, pictureNodes, Multiset.cons_coe, Multiset.coe_eq_coe]
  exact List.perm_middle

/-! ### Names -/

variable {D : Diagram Bool} {g : Port → κ}

theorem keys_crossingNode (hF : ∀ x i, (F x i).2 = g (Sum.inl (x, i))) (c : ℕ) (b : Bool) :
    ((crossingNode F c b).ends.map Prod.snd).Perm ([Mark.over c, Mark.under c].flatMap fun x =>
      [g (Sum.inl (x, false)), g (Sum.inl (x, true))]) := by
  classical
  refine List.perm_iff_count.2 fun k => ?_
  cases b <;>
    simp [crossingNode, PictureNode.ends, hF, pieceMark, legMark, List.count_cons] <;> omega

/-- The names in a picture are those of its pieces and its circles, each twice. -/
theorem pictureKeys_pictureNodes {n : ℕ}
    (he : D.strandEnds.Perm ((List.range n).map End.tangle ++
      (V.map Vertex.number).flatMap fun v => [End.leg v 0, End.leg v 1, End.leg v 2]))
    (hm : D.marks.Perm (allMarks s.length))
    (hg : ∀ l ∈ links D, g l.2 = g l.1) (hF : ∀ x i, (F x i).2 = g (Sum.inl (x, i)))
    (hE : ∀ e, (E e).2 = g (Sum.inr e)) :
    pictureKeys PictureNode.ends (pictureNodes F E s V Z) (topRow E n) =
      ↑((links D).flatMap (fun l => [g l.1, g l.1]) ++ Z.flatMap fun a => [a.2, a.2]) := by
  classical
  have h1 := ((links_places_perm D).trans ((he.map Sum.inr).append (hm.flatMap_right _))).map g
  have h2 : ((links D).flatMap fun l => [l.1, l.2]).map g =
      (links D).flatMap fun l => [g l.1, g l.1] := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun l hl => by simp [hg l hl]
  have h3 : (((List.range s.length).map fun c => crossingNode F c (s.getD c true)).flatMap
      fun v => v.ends.map Prod.snd).Perm ((List.range s.length).flatMap fun c =>
        [Mark.over c, Mark.under c].flatMap fun x =>
          [g (Sum.inl (x, false)), g (Sum.inl (x, true))]) := by
    rw [List.flatMap_map]
    exact List.Perm.flatMap_left _ fun c _ => keys_crossingNode hF c _
  have h4 : ((V.map (vertexNode E)).flatMap fun v => v.ends.map Prod.snd).Perm
      (V.flatMap fun v => [g (Sum.inr (End.leg v.number 0)), g (Sum.inr (End.leg v.number 1)),
        g (Sum.inr (End.leg v.number 2))]) := by
    rw [List.flatMap_map]
    refine List.Perm.flatMap_left _ fun v _ => ?_
    simp only [vertexNode, PictureNode.ends, hE, List.map_cons, List.map_nil]
    exact (List.Perm.swap _ _ _).cons _
  rw [pictureKeys, pictureNodes, Multiset.coe_bind, Multiset.coe_add, Multiset.coe_eq_coe,
    List.flatMap_append, List.flatMap_append, ← h2]
  refine ((((h3.append h4).append_right _).append_right _).trans ?_).trans (h1.symm.append_right _)
  refine List.perm_iff_count.2 fun k => ?_
  simp only [topRow, allMarks, List.map_append, List.map_flatMap, List.map_map, List.flatMap_map,
    List.flatMap_assoc, List.count_append, List.map_cons, List.map_nil, Function.comp_def, hE,
    PictureNode.ends]
  omega

theorem count_flatMap_pair {β : Type*} [DecidableEq κ] (f : β → κ) (L : List β) (k : κ) :
    (L.flatMap fun l => [f l, f l]).count k = 2 * (L.map f).count k := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.flatMap_cons, List.count_append, ih, List.map_cons, List.count_cons,
      List.count_nil]
    omega

/-- **Different pieces and circles of a picture have different names.** -/
theorem nodup_names {w : List (SimpleTangle Label Vertex)} {u : List (TangleEnd Label × κ)}
    (h : IsPictured w (pictureNodes F E s V Z) u)
    (he : pictureKeys PictureNode.ends (pictureNodes F E s V Z) u =
      ↑((links D).flatMap (fun l => [g l.1, g l.1]) ++ Z.flatMap fun a => [a.2, a.2])) :
    ((links D).map (fun l => g l.1) ++ Z.map Prod.snd).Nodup := by
  classical
  obtain ⟨_, -, h⟩ := h
  refine List.nodup_iff_count_le_one.2 fun k => ?_
  have h1 := h.count_keys k
  rw [he, Multiset.coe_count, List.count_append, count_flatMap_pair, count_flatMap_pair] at h1
  rw [List.count_append]
  omega

end RefinedNotions.TrivalentIsotopy
