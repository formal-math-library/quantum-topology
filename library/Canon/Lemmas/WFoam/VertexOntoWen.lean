import Canon.Lemmas.WFoam.ArrowCoproductRel
import Canon.Lemmas.WFoam.VertexOnto

/-!
# The arrow diagrams on a vertex with wens come from two strands

Lemma 4.6 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, for the
w-tangled foams, whose skeleta carry wens: every element of the space of arrow diagrams of
degree `m` on the skeleton of the vertex is the placing, on the two edges that merge at the
vertex, of an element of degree `m` of the algebra of arrow diagrams on two strands
(`WFoamB.ArrowSpace.part_vertex_le_map_wen`). So every family of maps on the w-tangled foams
has a value on the vertex (`WFoamB.ArrowSpace.exists_isVertexValue_wen`). The orientable case
is in `Canon.Lemmas.WFoam.VertexOnto`.

A diagram on the skeleton of the vertex, in the structure with wens, has one vertex of either
type and the three edges of the vertex, and the number of wens on each edge is even when the
vertex is of the first type and odd otherwise (`WFoamB.VertexPush.exists_same_wenVertex`). In
the second case the relation TV, read backwards, puts a wen on each edge next to the vertex
and changes its type (`WFoamB.VertexPush.of_wenVertex_false`). Then every edge has an even
number of wens; the relations FR move them along the edges, at the cost of a sign for every
tail passed, until they are neighbours, and W² removes them
(`WFoamB.ArrowSpace.exists_of_eq_smul_mapWords_filter`). What remains is a multiple of a
diagram without wens on the vertex of the first type, to which
`WFoamB.VertexPush.of_diagram_eq` applies.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- A valid arrow diagram in which a wen is followed by a mark is, up to a sign, equal in the
space of arrow diagrams on skeleta with wens to a valid diagram whose wens have a smaller
weight: the wen is moved past the arrow end that follows it (FR), with the sign `-1` for a
tail, or removed with the wen that follows it (W²). The new diagram is given by a map of the
words that keeps the arrow ends of every word and the parity of its number of wens, and the
factor is not zero. -/
theorem exists_of_eq_smul_mapWords {d : Diagram Unit} (hd : d.Valid) {w : List Mark}
    (hw : w ∈ d.words) {x : Mark} (hx : [Mark.wen, x] <:+: w) :
    ∃ (g : List Mark → List Mark) (c : K),
      (∀ u, (g u).filter (fun y => y ≠ Mark.wen) = u.filter fun y => y ≠ Mark.wen) ∧
      (∀ u, wenCount (g u) % 2 = wenCount u % 2) ∧
      (d.mapWords g).wenWeight < d.wenWeight ∧ c ≠ 0 ∧
      of K false d = c • of K false (d.mapWords g) := by
  have hxm : x ∈ d.marks :=
    List.mem_flatten.2 ⟨w, hw, hx.subset (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rcases x with (c | c) | u
  · have hlt : c < d.chords.length := hd.chord_lt (x := Mark.over c) hxm rfl
    refine ⟨swapAdj Mark.wen (Mark.over c), -1, filter_swapAdj_wen _,
      fun u => by rw [wenCount_swapAdj],
      wenWeight_mapWords_lt (wenWeight_swapAdj_le (over_ne_wen c)) hw
        (wenWeight_swapAdj_lt (over_ne_wen c) w hx), neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (of_add_of_mem_wenTailMoves K hd
      (List.mem_filterMap.2 ⟨c, List.mem_range.2 hlt, if_pos ⟨w, hw, hx⟩⟩))
  · have hlt : c < d.chords.length := hd.chord_lt (x := Mark.under c) hxm rfl
    refine ⟨swapAdj Mark.wen (Mark.under c), 1, filter_swapAdj_wen _,
      fun u => by rw [wenCount_swapAdj],
      wenWeight_mapWords_lt (wenWeight_swapAdj_le (under_ne_wen c)) hw
        (wenWeight_swapAdj_lt (under_ne_wen c) w hx), one_ne_zero, ?_⟩
    rw [one_smul]
    exact of_eq_of_mem_wenMoves K hd (ArrowFlow.valid_mapWords_swapAdj hd _ _)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨c, List.mem_range.2 hlt, rfl⟩))))
  · refine ⟨dropWens, 1, filter_dropWens, wenCount_dropWens,
      wenWeight_mapWords_lt wenWeight_dropWens_le hw (wenWeight_dropWens_lt w hx), one_ne_zero,
      ?_⟩
    rw [one_smul]
    exact of_eq_of_mem_wenMoves K hd (hd.mapWords fun u => List.Perm.of_eq (filter_dropWens u))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton.2 rfl))))

/-- **The wens of an arrow diagram cancel**: a valid arrow diagram with an even number of wens
on every edge and closed component is, in the space of arrow diagrams on skeleta with wens, a
multiple of the diagram without its wens. The relations FR move the wens along each edge
until they are neighbours, and W² removes them. -/
theorem exists_of_eq_smul_mapWords_filter {d : Diagram Unit} (hd : d.Valid)
    (he : ∀ u ∈ d.words, wenCount u % 2 = 0) :
    ∃ c : K, of K false d =
      c • of K false (d.mapWords fun w => w.filter fun x => x ≠ Mark.wen) := by
  induction h : d.wenWeight using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases hex : ∃ w ∈ d.words, ∃ x, [Mark.wen, x] <:+: w
    · obtain ⟨w, hw, x, hx⟩ := hex
      obtain ⟨g, c, hf, hc, hlt, -, e⟩ := exists_of_eq_smul_mapWords K hd hw hx
      have hv : (d.mapWords g).Valid := hd.mapWords fun u => List.Perm.of_eq (hf u)
      have he' : ∀ u ∈ (d.mapWords g).words, wenCount u % 2 = 0 := by
        intro u hu
        rw [words_mapWords] at hu
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        rw [hc, he u' hu']
      obtain ⟨c', e'⟩ := ih _ (h ▸ hlt) hv he' rfl
      refine ⟨c * c', ?_⟩
      have hfg : ((fun w : List Mark => w.filter fun x => x ≠ Mark.wen) ∘ g) =
          fun w : List Mark => w.filter fun x => x ≠ Mark.wen := funext hf
      rw [e, e', mapWords_mapWords, hfg, mul_smul]
    · have hm : ∀ w ∈ d.words, (w.filter fun x => x ≠ Mark.wen) = w := by
        intro w hw
        refine List.filter_eq_self.2 fun x hx => ?_
        have hnot := wen_notMem_of_even w (he w hw) fun x hx' => hex ⟨w, hw, x, hx'⟩
        exact decide_eq_true fun e : x = Mark.wen => hnot (e ▸ hx)
      exact ⟨1, by rw [mapWords_eq_self hm, one_smul]⟩

end ArrowSpace

namespace VertexPush

open ArrowWord StrandDiagram

variable {K : Type*} [Field K]

/-- The arrow diagram with `n` arrows on the vertex of type `t` whose edges are those of the
vertex at which two edges merge: the outer edge with the word `wo`, the inner edge with the
word `wi` and the stem with the word `ws`. The words may contain wens. -/
def wenVertex (t : Bool) (ws wi wo : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 3 [t] 0 (edges wo wi ws) [] (List.replicate n ())

/-- For the vertex of the first type this is the vertex diagram. -/
theorem wenVertex_true (ws wi wo : List Mark) (n : ℕ) :
    wenVertex true ws wi wo n = VertexArrows.diagram true true false false ws wi wo n :=
  rfl

/-- A map of the words of a diagram on the vertex. -/
theorem mapWords_wenVertex (f : List Mark → List Mark) (t : Bool) (ws wi wo : List Mark)
    (n : ℕ) : (wenVertex t ws wi wo n).mapWords f = wenVertex t (f ws) (f wi) (f wo) n :=
  rfl

/-- A diagram on the vertex is valid exactly when the arrow ends on its three edges are the
ends of its arrows. -/
theorem valid_wenVertex_iff (t : Bool) (ws wi wo : List Mark) (n : ℕ) :
    (wenVertex t ws wi wo n).Valid ↔
      ((wo ++ (wi ++ ws)).filter fun x => x ≠ Mark.wen).Perm
        ((List.range n).flatMap fun c => [Mark.over c, Mark.under c]) := by
  have h1 : (wenVertex t ws wi wo n).strandEnds = [End.tangle 0, End.leg 0 2, End.tangle 1,
      End.leg 0 1, End.leg 0 0, End.tangle 2] := rfl
  have h2 : (wenVertex t ws wi wo n).skeletonEnds = [End.tangle 0, End.tangle 1, End.tangle 2,
      End.leg 0 0, End.leg 0 1, End.leg 0 2] := rfl
  have h3 : (wenVertex t ws wi wo n).marks = wo ++ (wi ++ (ws ++ [])) := rfl
  have h4 : (wenVertex t ws wi wo n).chords.length = n := List.length_replicate
  unfold Valid
  rw [h1, h2, h3, h4, List.append_nil]
  exact and_iff_right (by decide)

variable (K) in
/-- **The relation TV at the vertex**: in the space of arrow diagrams on skeleta with wens, a
valid diagram on the vertex of the second type equals the diagram on the vertex of the first
type with one more wen on each edge, next to the vertex. -/
theorem of_wenVertex_false (ws wi wo : List Mark) (n : ℕ)
    (hd : (wenVertex false ws wi wo n).Valid) :
    ArrowSpace.of K false (wenVertex false ws wi wo n) = ArrowSpace.of K false
      (wenVertex true (Mark.wen :: ws) (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) n) := by
  have hd' : (wenVertex true (Mark.wen :: ws) (wi ++ [Mark.wen]) (wo ++ [Mark.wen])
      n).Valid := by
    rw [valid_wenVertex_iff] at hd ⊢
    simpa [List.filter_append] using hd
  have e0 : dropAt (End.leg 0 0)
      (wenVertex true (Mark.wen :: ws) (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) n) =
      wenVertex true ws (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) n := rfl
  have e1 : dropAt (End.leg 0 1) (wenVertex true ws (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) n) =
      wenVertex true ws wi (wo ++ [Mark.wen]) n := by
    change Diagram.mk 3 [true] 0 [(End.tangle 0, wo ++ [Mark.wen], End.leg 0 2),
      (End.tangle 1, (wi ++ [Mark.wen]).dropLast, End.leg 0 1),
      (End.leg 0 0, ws, End.tangle 2)] [] (List.replicate n ()) = _
    rw [List.dropLast_concat]
    rfl
  have e2 : dropAt (End.leg 0 2) (wenVertex true ws wi (wo ++ [Mark.wen]) n) =
      wenVertex true ws wi wo n := by
    change Diagram.mk 3 [true] 0 [(End.tangle 0, (wo ++ [Mark.wen]).dropLast, End.leg 0 2),
      (End.tangle 1, wi, End.leg 0 1), (End.leg 0 0, ws, End.tangle 2)] []
      (List.replicate n ()) = _
    rw [List.dropLast_concat]
    rfl
  have h0 : NextTo Mark.wen (End.leg 0 0)
      (wenVertex true (Mark.wen :: ws) (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) n) :=
    ⟨(End.leg 0 0, Mark.wen :: ws, End.tangle 2),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Or.inl ⟨rfl, rfl⟩⟩
  have h1 : NextTo Mark.wen (End.leg 0 1)
      (wenVertex true ws (wi ++ [Mark.wen]) (wo ++ [Mark.wen]) n) :=
    ⟨(End.tangle 1, wi ++ [Mark.wen], End.leg 0 1),
      List.mem_cons_of_mem _ List.mem_cons_self, Or.inr ⟨rfl, List.getLast?_concat⟩⟩
  have h2 : NextTo Mark.wen (End.leg 0 2) (wenVertex true ws wi (wo ++ [Mark.wen]) n) :=
    ⟨(End.tangle 0, wo ++ [Mark.wen], End.leg 0 2), List.mem_cons_self,
      Or.inr ⟨rfl, List.getLast?_concat⟩⟩
  refine (ArrowSpace.of_eq_of_mem_wenMoves K hd' hd (List.mem_append_right _
    (List.mem_filterMap.2 ⟨0, List.mem_range.2 Nat.zero_lt_one, ?_⟩))).symm
  rw [e0, e1, e2, if_pos ⟨h0, h1, h2⟩]
  rfl

/-- **Which diagrams lie on the skeleton of the vertex, with wens**: an arrow diagram that has
the numbers of tangle ends, of vertices, of caps and of closed components of the vertex at
which two edges merge, and its edges with their reduced wen parities, is a diagram on the
vertex of one of the two types with these edges; the number of wens on each edge is even when
the vertex is of the first type and odd when it is of the second type. -/
theorem exists_same_wenVertex {d : Diagram Unit}
    (hl : d.loops.length = (vertex true : Diagram Bool).loops.length)
    (he : d.ends = (vertex true : Diagram Bool).ends)
    (hv : d.vertices.length = (vertex true : Diagram Bool).vertices.length)
    (hc : d.caps = (vertex true : Diagram Bool).caps)
    (hp : d.edgeParities.Perm (vertex true : Diagram Bool).edgeParities) :
    ∃ t ws wi wo, Same d (wenVertex t ws wi wo d.chords.length) ∧
      ∀ w ∈ [wo, wi, ws], wenCount w % 2 = if t then 0 else 1 := by
  obtain ⟨t, ht⟩ : ∃ t, d.vertices = [t] := List.length_eq_one_iff.1 hv
  have ha : (d.strands.map fun s => (s.1, s.2.2)).Perm
      [(End.tangle 0, End.leg 0 2), (End.tangle 1, End.leg 0 1),
        (End.leg 0 0, End.tangle 2)] := by
    have h := hp.map fun e : End × Bool × End => (e.1, e.2.2)
    rwa [← arcs_eq_map_edgeParities] at h
  have hfr : Framed (d.setVertices [true]) :=
    ⟨he, rfl, hc, List.eq_nil_of_length_eq_zero hl, ha⟩
  obtain ⟨wo, wi, ws, -, -, -, -, hperm⟩ := hfr.exists_onVertex
  have hperm' : d.strands.Perm (edges wo wi ws) := hperm
  refine ⟨t, ws, wi, wo, ⟨he.symm, ht.symm, hc.symm,
    (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm, hperm'.symm, ?_⟩, ?_⟩
  · rw [List.eq_nil_of_length_eq_zero hl]
    exact List.Perm.refl _
  · have hq : (edgeParitiesOf (End.twist [t]) (edges wo wi ws)).Perm
        [(End.tangle 0, false, End.leg 0 2), (End.tangle 1, false, End.leg 0 1),
          (End.leg 0 0, false, End.tangle 2)] := by
      have h1 : d.edgeParities.Perm (edgeParitiesOf (End.twist [t]) (edges wo wi ws)) := by
        unfold Diagram.edgeParities edgeParitiesOf
        rw [ht]
        exact hperm'.map _
      exact h1.symm.trans hp
    have h0 := hq.subset (List.mem_cons_self (l := _))
    have h1 := hq.subset (List.mem_cons_of_mem _ (List.mem_cons_self (l := _)))
    have h2 := hq.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self (l := _))))
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    cases t <;> rcases hw with rfl | rfl | rfl <;>
      simp [edgeParity, End.twist, End.isCap] at h0 h1 h2 ⊢ <;> omega

variable (K) in
/-- A valid diagram on the vertex of the first type with an even number of wens on every edge
is, in the space of arrow diagrams on skeleta with wens, the placing of an element of the
algebra of arrow diagrams on two strands whose degree is the number of its arrows. -/
theorem of_wenVertex_true_mem (φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      ArrowSpace.mk K false (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff))
    (ws wi wo : List Mark) (n : ℕ) (hd : (wenVertex true ws wi wo n).Valid)
    (he : ∀ w ∈ [wo, wi, ws], wenCount w % 2 = 0) :
    ArrowSpace.of K false (wenVertex true ws wi wo n) ∈
      (ArrowAlgebra.degreePart K 2 n).map φ := by
  obtain ⟨c, e⟩ := ArrowSpace.exists_of_eq_smul_mapWords_filter K hd he
  have hnot : ∀ w : List Mark, Mark.wen ∉ w.filter fun x => x ≠ Mark.wen := fun w h => by
    simpa using (List.mem_filter.1 h).2
  have hv : (VertexArrows.diagram true true false false (ws.filter fun x => x ≠ Mark.wen)
      (wi.filter fun x => x ≠ Mark.wen) (wo.filter fun x => x ≠ Mark.wen) n).Valid := by
    rw [← wenVertex_true, valid_wenVertex_iff]
    rw [valid_wenVertex_iff] at hd
    simpa [List.filter_append, List.filter_filter] using hd
  have hperm := (onVertex_diagram (ws.filter fun x => x ≠ Mark.wen)
    (wi.filter fun x => x ≠ Mark.wen) (wo.filter fun x => x ≠ Mark.wen) n).perm_allEnds hv
  rw [show (VertexArrows.diagram true true false false (ws.filter fun x => x ≠ Mark.wen)
    (wi.filter fun x => x ≠ Mark.wen) (wo.filter fun x => x ≠ Mark.wen) n).chords.length = n
    from List.length_replicate] at hperm
  rw [e, mapWords_wenVertex, wenVertex_true,
    of_diagram_eq K φ hφ n _ _ _ (hnot ws) (hnot wi) (hnot wo) hv]
  unfold pushSum
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.sum_mem _ fun S _ =>
    Submodule.subset_span ⟨_, degree_ofWord_pushWord hperm S, rfl⟩))

variable (K) in
/-- A valid diagram on the vertex of either type, with an even number of wens on every edge
when the vertex is of the first type and an odd number otherwise, is, in the space of arrow
diagrams on skeleta with wens, the placing of an element of the algebra of arrow diagrams on
two strands whose degree is the number of its arrows. -/
theorem of_wenVertex_mem (φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      ArrowSpace.mk K false (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff))
    (t : Bool) (ws wi wo : List Mark) (n : ℕ) (hd : (wenVertex t ws wi wo n).Valid)
    (he : ∀ w ∈ [wo, wi, ws], wenCount w % 2 = if t then 0 else 1) :
    ArrowSpace.of K false (wenVertex t ws wi wo n) ∈ (ArrowAlgebra.degreePart K 2 n).map φ := by
  cases t
  · have hd' : (wenVertex true (Mark.wen :: ws) (wi ++ [Mark.wen]) (wo ++ [Mark.wen])
        n).Valid := by
      rw [valid_wenVertex_iff] at hd ⊢
      simpa [List.filter_append] using hd
    rw [of_wenVertex_false K ws wi wo n hd]
    refine of_wenVertex_true_mem K φ hφ _ _ _ n hd' fun w hw => ?_
    have h0 := he wo List.mem_cons_self
    have h1 := he wi (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 := he ws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;>
      simp [wenCount, List.count_append] at h0 h1 h2 ⊢ <;> omega
  · exact of_wenVertex_true_mem K φ hφ ws wi wo n hd (by simpa using he)

end VertexPush

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- **Lemma 4.6 of the source, onto, with wens: the arrow diagrams on the vertex come from two
strands.** For a linear map `φ` that sends the class of a combination of diagrams on two
strands to the class of the combination placed on the two edges that merge at the vertex,
every element of the space of arrow diagrams of degree `m` on the skeleton of this vertex, for
w-tangled foams, is the image under `φ` of an element of degree `m` of the algebra of arrow
diagrams on two strands. -/
theorem part_vertex_le_map_wen (φ : ArrowAlgebra K 2 →ₗ[K] Raw K false)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      mk K false (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) (m : ℕ) :
    part K false (vertexGen false).1 m ≤ (ArrowAlgebra.degreePart K 2 m).map φ := by
  intro x hx
  obtain ⟨y, rfl, hy⟩ := exists_mk_eq_of_mem_part_false_of_mk_eq K (vertexGen false).1 m hx
    (e := vertex true) rfl
  have hsum : mk K false y = ∑ d ∈ y.support, y d • of K false d :=
    map_mk_eq_sum K false LinearMap.id y
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  obtain ⟨hv, hm, hl, he, hvl, hc, hp⟩ := hy d hd
  obtain ⟨t, ws, wi, wo, hsame, hpar⟩ := VertexPush.exists_same_wenVertex hl he hvl hc hp
  have hv' := hsame.valid hv
  rw [hm] at hsame hv'
  rw [of_eq_of_same K false hv hv' hsame]
  exact VertexPush.of_wenVertex_mem K φ hφ t ws wi wo m hv' hpar

/-- **Every family of maps has a value on the vertex**, for w-tangled foams: for every family
`Z` of maps from the w-tangled foams of each skeleton to the sequences of arrow diagrams on
that skeleton there is an element `V` of the completed algebra of arrow diagrams on two
strands that is the value of `Z` on the positive vertex. -/
theorem exists_isVertexValue_wen
    (Z : ∀ α : (foamSig false).Kind, (foam false).Obj α → ∀ m, ArrowSpace K false α m) :
    ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2), IsVertexValue K false Z V := by
  obtain ⟨φ, hφ⟩ := exists_placeMap K false (vertex true) ![End.tangle 0, End.tangle 1]
    (by decide) (by decide) (by decide)
  exact exists_isVertexValue_of_mem_map K φ hφ Z fun m =>
    part_vertex_le_map_wen K φ hφ m (Z (vertexGen false).1 (vertexGen false).2 m).2

end ArrowSpace

end WFoamB
