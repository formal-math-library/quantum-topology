import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnRead
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnValues
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LinksDetermine
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renumbered

/-!
# Plane diagrams are the Gauss diagrams of pictures

A plane diagram of a signed knotted trivalent graph is drawn by a word of simple tangles. What is
read off this word is the diagram, with its crossings numbered in the order in which they are drawn:
the values that follow the one follow the other, so they have the same pieces.

## Main results

* `RefinedNotions.TrivalentIsotopy.Draws.isNumbered`, `RefinedNotions.TrivalentIsotopy.Draws.numbers`: a
  word that draws a plane diagram is a numbered picture, and its Gauss diagram is this diagram.
* `RefinedNotions.TrivalentIsotopy.exists_isRewritten_gauss`: every plane diagram is the Gauss diagram
  of a numbered picture.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {d : Diagram Bool} {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)}
  {row : List (Port × Bool)}

/-- The vertices of a word that draws a Gauss diagram. -/
theorem Draws.vertices_eq (h : Draws d w l row) :
    couponsOf w = (l.filterMap Sum.getRight?).map (coupon d) := by
  induction h with
  | circles =>
    rw [TrivalentIsotopy.circles]
    induction bareLoops d with
    | nil => rfl
    | cons k L ih => exact ih
  | cup p hp h ih => simpa [couponsOf, Piece.cup, List.filterMap_cons] using ih
  | cap p hab h ih => simpa [couponsOf, Piece.cap, List.filterMap_cons] using ih
  | crossing c hc hs h ih => simpa [couponsOf, Piece.cross, List.filterMap_cons] using ih
  | vertex v hv h ih => simpa [couponsOf, Piece.node, List.filterMap_cons] using ih

/-- The numbers of the vertices of a word that draws a Gauss diagram. -/
theorem Draws.numbers_eq (h : Draws d w l row) :
    (couponsOf w).map Vertex.number = l.filterMap Sum.getRight? := by
  rw [h.vertices_eq, List.map_map]
  exact List.map_id _

/-- The crossings and the vertices among the crossings and vertices of a diagram. -/
theorem perm_of_eq_nodes (hl : (l : Multiset (ℕ ⊕ ℕ)) = nodes d) :
    (l.filterMap Sum.getLeft?).Perm (List.range d.chords.length) ∧
      (l.filterMap Sum.getRight?).Perm (List.range d.vertices.length) := by
  have h1 : l.Perm ((List.range d.chords.length).map Sum.inl ++
      (List.range d.vertices.length).map Sum.inr) := Multiset.coe_eq_coe.1 hl
  constructor <;> refine (h1.filterMap _).trans (List.Perm.of_eq ?_) <;>
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- The edges of a valid diagram start and stop at the ends of its skeleton. -/
theorem mem_sides_iff (hd : d.Valid) (b : Bool) (ε : End) :
    ε ∈ sides b d ↔ ε ∈ d.skeletonEnds ∧ d.isOut ε = b := by
  have h1 := count_starts_add_stops hd.1 ε
  have h2 := List.nodup_iff_count_le_one.1 (nodup_skeletonEnds d) ε
  have h3 : ε ∈ d.skeletonEnds ↔ 0 < d.skeletonEnds.count ε := List.count_pos_iff.symm
  have h4 : ε ∈ d.starts ↔ 0 < d.starts.count ε := List.count_pos_iff.symm
  have h5 : ε ∈ d.stops ↔ 0 < d.stops.count ε := List.count_pos_iff.symm
  have h6 := isOut_iff (d := d) (ε := ε)
  cases b
  · change ε ∈ d.starts ↔ _
    rw [← Bool.not_eq_true, h6, h3, h4, h5]
    omega
  · change ε ∈ d.stops ↔ _
    rw [h6, h3, h5]
    omega

/-- What is read off a word, with its closed components. -/
def whole (R : Reading) : Diagram Bool := R.1.setLoops (R.2.map Prod.snd)

/-- The crossing of a Gauss diagram that is drawn as the crossing number `n`. -/
def crossingAt (l : List (ℕ ⊕ ℕ)) (n : ℕ) : ℕ := (l.filterMap Sum.getLeft?).getD n 0

/-- The row of the tangle ends of a diagram. -/
theorem rowEnds_eq (hr : row.map Prod.fst = outer d) :
    rowEnds d row = (List.range d.ends).map fun i => (.edge, d.isOut (End.tangle i)) := by
  rw [show rowEnds d row = (row.map Prod.fst).map (placeEnd d) by simp, hr, outer, List.map_map]
  rfl

theorem exists_and_of_forall₂ {β γ : Type*} {P Q : β → γ → Prop} {L : List β} {C : List γ}
    (h : List.Forall₂ P L C) (h' : List.Forall₂ Q L C) {a : β} (ha : a ∈ L) :
    ∃ c, P a c ∧ Q a c := by
  induction h with
  | nil => cases ha
  | cons hp _ ih =>
    obtain - | ⟨hq, h'⟩ := h'
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, hp, hq⟩
    · exact ih h' ha

section

variable (h : IsDiagram d) (hl : (l : Multiset (ℕ ⊕ ℕ)) = nodes d) (hw : Draws d w l row)
include h hl hw

/-- The marks that are read off a word are those of the diagram. -/
theorem Draws.marks_perm :
    ((whole (read [] w)).marks.map (Mark.map (crossingAt l))).Perm d.marks := by
  have h1 := hasSides_read (hw.isPath h.1 h.2.1 h.2.2.1)
  have h2 := readMarks_read (hw.isPath h.1 h.2.1 h.2.2.1)
  have h3 : (read [] w).1.chords.length = (l.filterMap Sum.getLeft?).length := by
    rw [chords_read, hw.signs_eq, List.length_map]
  have h4 : (whole (read [] w)).marks = readMarks (read [] w) := by
    simp [whole, readMarks, marks, words, h1.loops, setLoops]
  rw [h4]
  refine ((h2.map _).trans (map_allMarks ?_)).trans (marks_perm_passages h.1 h.2.2.1).symm
  rw [h3]
  refine (List.Perm.of_eq (List.ext_getElem (by simp) fun i _ hi => ?_)).trans
    (perm_of_eq_nodes hl).1
  rw [List.getElem_map, List.getElem_range, crossingAt, List.getD_eq_getElem _ _ hi]

/-- The edges that are read off a word start and stop where those of the diagram do. -/
theorem Draws.mem_sides (hr : row.map Prod.fst = outer d) (b : Bool) (ε : End) :
    ε ∈ sides b (read [] w).1 ↔ ε ∈ d.skeletonEnds ∧ d.isOut ε = b := by
  have hleg : ∀ v j, End.leg v j ∈ legSides b (coupon d v) ↔ d.isOut (End.leg v j) = b := by
    intro v j
    have h2 : ∀ j : Leg, j ∈ [0, 1, 2] := by decide
    rw [legSides, List.mem_map]
    constructor
    · rintro ⟨k, hk, e⟩
      obtain ⟨-, rfl⟩ := leg_inj.1 e
      have := (List.mem_filter.1 hk).2
      simpa [coupon] using this
    · exact fun e => ⟨j, List.mem_filter.2 ⟨h2 j, by simpa [coupon] using e⟩, rfl⟩
  rw [((hasSides_read (hw.isPath h.1 h.2.1 h.2.2.1)).perm b).mem_iff, List.mem_append,
    rowEnds_eq hr, hw.vertices_eq, List.mem_flatMap]
  constructor
  · rintro (hε | ⟨u, hu, hε⟩)
    · obtain ⟨⟨a, i⟩, ha, hb⟩ := List.mem_filterMap.1 hε
      split_ifs at hb with h3
      obtain rfl := Option.some.inj hb
      obtain ⟨-, h4⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 ha
      obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h4
      rw [← h6] at h3
      simp at h3 h5
      exact ⟨mem_skeletonEnds_tangle h5, h3⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hε
      exact ⟨mem_skeletonEnds_leg (List.mem_range.1 ((perm_of_eq_nodes hl).2.subset hv)) j,
        (hleg v j).1 hε⟩
  · rintro ⟨hε, hb⟩
    rcases mem_skeletonEnds_cases hε with ⟨i, hi, rfl⟩ | ⟨v, hv, j, rfl⟩ | ⟨c, hc, -⟩
    · exact .inl (tangle_mem_rowSides.2
        ⟨(.edge, d.isOut (End.tangle i)), ⟨Nat.zero_le i, by simp [hi]⟩, hb⟩)
    · exact .inr ⟨_, List.mem_map_of_mem ((perm_of_eq_nodes hl).2.symm.subset
        (List.mem_range.2 hv)), (hleg v j).2 hb⟩
    · rw [h.2.1] at hc
      omega

/-- What is read off a word with the names of the crossings of the diagram. -/
theorem Draws.isOpen (hr : row.map Prod.fst = outer d) :
    IsOpen ((whole (read [] w)).relabel (crossingAt l) d.chords) := by
  have h1 := hasSides_read (hw.isPath h.1 h.2.1 h.2.2.1)
  constructor
  · rw [show ((whole (read [] w)).relabel (crossingAt l) d.chords).marks = _ from
      marks_mapMarks _ _]
    exact (hw.marks_perm h hl).nodup_iff.2 (isOpen_of_valid h.1 h.2.2.1).marks
  · have h2 : ((whole (read [] w)).relabel (crossingAt l) d.chords).strandEnds =
        (read [] w).1.strandEnds := by
      simp [strandEnds, whole, Diagram.relabel, reword, setLoops, List.flatMap_map]
    rw [h2]
    refine (h1.strandEnds_perm.trans ?_).nodup_iff.2 (nodup_skeletonEnds d)
    rw [hw.numbers_eq, rowEnds_eq hr, List.length_map, List.length_range, skeletonEnds, h.2.1,
      List.range_zero, List.map_nil, List.append_nil]
    exact ((perm_of_eq_nodes hl).2.flatMap_right _).append_left _

/-- Values that follow a Gauss diagram follow what is read off a word that draws it. At a closed
component with crossings the value is that of a place of the same colour. -/
theorem Draws.exists_reads (hr : row.map Prod.fst = outer d) {α : Type*} {ι : α → α}
    (hι : Function.Involutive ι) {G : Port → α} (hG : ∀ p ∈ ports d, G (across d p) = ι (G p))
    (o : α) : ∃ C, Reads ι (fun x i => G (Sum.inl (x.map (crossingAt l), i)))
        (fun e => G (Sum.inr e)) C (read [] w) ∧
      List.Forall₂ (fun a c => (∃ p ∈ ports d, (placeEnd d p).1 = a.1 ∧ c = G p) ∨ c = o ∨ c = ι o)
        (read [] w).2 C := by
  obtain ⟨rs, h1, h2, h3⟩ := hw.exists_fitsRows h.1 h.2.1 h.2.2.1 hι hG o
    (F := fun x i => G (Sum.inl (x.map (crossingAt l), i))) fun n c hn i => by
      have : crossingAt l n = c := by rw [crossingAt, List.getD_eq_getElem?_getD, hn]; rfl
      subst this
      exact ⟨rfl, rfl⟩
  obtain ⟨C, h4, h5⟩ := h1.exists_reads hι (hw.isPath h.1 h.2.1 h.2.2.1) (by
    rw [hw.numbers_eq]
    exact (perm_of_eq_nodes hl).2.nodup_iff.2 List.nodup_range) (by
    rw [h2, show row.map (fun p => G p.1) = (row.map Prod.fst).map G by simp, hr, rowEnds_eq hr]
    simp [outer, topRow])
  exact ⟨C, h4, h5.imp fun (a : Label × List Mark) c => h3 a.1 c⟩

/-- Values that follow a Gauss diagram follow what is read off a word that draws it. -/
theorem Draws.follows (hr : row.map Prod.fst = outer d) {α : Type*} {ι : α → α}
    (hι : Function.Involutive ι) {F : Mark → Bool → α} {E : End → α} (hF : Follows ι F E E d) :
    Follows ι F E E ((whole (read [] w)).relabel (crossingAt l) d.chords) := by
  have hG : ∀ p ∈ ports d, Sum.elim (fun p => F p.1 p.2) E (across d p) =
      ι (Sum.elim (fun p => F p.1 p.2) E p) := fun p hp => by
    have h1 := (forall_mem_links_iff hι (G := Sum.elim (fun p => F p.1 p.2) E)).2 hF
    obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links h.1 h.2.2.1 hp <;>
      obtain ⟨h2, h3, -⟩ := across_of_mem_links h.1 h.2.2.1 hl
    · rw [h2, h1 l hl]
    · rw [h3, h1 l hl, hι]
  obtain ⟨C, ⟨h1, h2⟩, -⟩ := hw.exists_reads h hl hr hι hG (E (End.cap 0))
  constructor
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact runs_map.2 (h1.1 s' hs')
  · intro u hu
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact ⟨_, runs_map.2 (h2.get hi (h2.length_eq ▸ hi))⟩

/-- The pieces that are read off a word are those of the diagram. -/
theorem Draws.mem_links (hr : row.map Prod.fst = outer d) (m : Port × Port) :
    m ∈ links ((whole (read [] w)).relabel (crossingAt l) d.chords) ↔ m ∈ links d := by
  have hside : ∀ b ε, ε ∈ sides b ((whole (read [] w)).relabel (crossingAt l) d.chords) ↔
      ε ∈ sides b d := fun b ε => by
    rw [mem_sides_iff h.1, ← hw.mem_sides h hl hr]
    simp [sides, whole, Diagram.relabel, reword, setLoops]
  refine links_of_follows (isOpen_of_valid h.1 h.2.2.1) (hw.isOpen h hl hr) (fun x => ?_)
    (fun ε => ?_) (fun ε => ?_) (fun α ι F E hι hF => hw.follows h hl hr hι hF) m
  · rw [show ((whole (read [] w)).relabel (crossingAt l) d.chords).marks = _ from
      marks_mapMarks _ _]
    exact (hw.marks_perm h hl).mem_iff
  · exact hside false ε
  · exact hside true ε

/-- A closed component that is read off a word has the colour of the closed component of the diagram
with the same marks. -/
theorem Draws.exists_isRotated (hr : row.map Prod.fst = outer d) {a : Label × List Mark}
    (ha : a ∈ (read [] w).2) : ∃ k u, d.loops[k]? = some u ∧ a.1 = .loop k ∧
      a.2.map (Mark.map (crossingAt l)) ~r u := by
  obtain ⟨-, N, hN, e⟩ := hw.noBare h.1 h.2.1 h.2.2.1
  rcases List.mem_append.1 (e ▸ ha) with ha' | ha'
  · obtain ⟨x, v, hx⟩ := List.exists_cons_of_ne_nil (hN a ha')
    obtain ⟨u, hu, hau⟩ := exists_isRotated_of_links (hw.isOpen h hl hr)
      (isOpen_of_valid h.1 h.2.2.1) (fun m => (hw.mem_links h hl hr m).symm)
      (w := a.2.map (Mark.map (crossingAt l)))
      (List.mem_map_of_mem (List.mem_map_of_mem ha)) (by simp [hx])
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hu
    refine ⟨k, u, hk, ?_, hau⟩
    have h1 : ∀ p, Option.map (across d) (Option.map (across d) p) = p := fun p => by
      cases p
      · rfl
      · exact congrArg some (involutive_across h.1 h.2.2.1 _)
    obtain ⟨C, ⟨-, h2⟩, h3⟩ := hw.exists_reads h hl hr (ι := Option.map (across d)) h1 (G := some)
      (fun _ _ => rfl) none
    obtain ⟨c, h4, h5⟩ := exists_and_of_forall₂ h2 h3 ha
    rw [hx] at h4
    obtain ⟨h4, -⟩ := h4
    rcases h5 with ⟨p, hp, hp1, hp2⟩ | h5 | h5
    · rw [hp2] at h4
      have h6 : placeEnd d (Sum.inl (x.map (crossingAt l), false)) = (placeEnd d p).flip := by
        rw [← placeEnd_across h.1 h.2.2.1 hp]
        exact congrArg (placeEnd d) (Option.some.inj h4)
      have h7 : x.map (crossingAt l) ∈ u := hau.mem_iff.1 (by simp [hx])
      have h8 := congrArg Prod.fst h6
      rw [placeEnd, findIdx_loops (isOpen_of_valid h.1 h.2.2.1).marks hk h7] at h8
      exact hp1.symm.trans h8.symm
    all_goals
      rw [h5] at h4
      cases h4
  · rw [read_circles] at ha'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha'
    exact ⟨k, [], mem_bareLoops.1 (List.mem_reverse.1 hk), rfl, .refl _⟩

/-- The closed components that are read off a word have the colours of those of the diagram. -/
theorem Draws.colours_perm (hr : row.map Prod.fst = outer d) :
    ((read [] w).2.map Prod.fst).Perm ((List.range d.loops.length).map Label.loop) := by
  have hrot := fun {a} => hw.exists_isRotated h hl hr (a := a)
  have hopen := hw.isOpen h hl hr
  have hn := (isOpen_of_valid h.1 h.2.2.1).marks
  -- closed components with a mark in common have the same number
  have heq : ∀ {k k' u u' x}, d.loops[k]? = some u → d.loops[k']? = some u' → x ∈ u → x ∈ u' →
      k = k' := fun hk hk' hx hx' =>
    Option.some.inj ((findIdx_loops hn hk hx).symm.trans (findIdx_loops hn hk' hx'))
  obtain ⟨-, N, hN, e⟩ := hw.noBare h.1 h.2.1 h.2.2.1
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.map fun a b e => by injection e)).2
    fun c => ?_
  · have h1 := hopen.marks
    rw [marks, words, List.flatten_append, List.nodup_append] at h1
    have h2 : (((read [] w).2.map Prod.snd).map (List.map (Mark.map (crossingAt l)))).Pairwise
      List.Disjoint := (List.nodup_flatten.1 h1.2.1).2
    rw [List.pairwise_map, List.pairwise_map] at h2
    rw [List.Nodup, List.pairwise_map]
    rw [e, List.pairwise_append] at h2 ⊢
    refine ⟨h2.1.imp_of_mem fun {a b} ha hb hab hc => ?_, ?_, fun a ha b hb hc => ?_⟩
    · obtain ⟨k, u, hk, hca, ha'⟩ := hrot (e ▸ List.mem_append_left _ ha)
      obtain ⟨k', u', hk', hcb, hb'⟩ := hrot (e ▸ List.mem_append_left _ hb)
      obtain rfl : k = k' := by
        rw [hca, hcb] at hc
        injection hc
      obtain rfl := Option.some.inj (hk.symm.trans hk')
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hN a ha)
      have hx' := List.mem_map_of_mem (f := Mark.map (crossingAt l)) hx
      exact hab hx' (hb'.mem_iff.2 (ha'.mem_iff.1 hx'))
    · rw [read_circles, List.pairwise_map]
      refine (List.nodup_reverse.2 (List.nodup_range.filter _)).imp fun {a b} hab hc => hab ?_
      injection hc
    · rw [read_circles] at hb
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hb
      obtain ⟨k, u, hk, hca, ha'⟩ := hrot (e ▸ List.mem_append_left _ ha)
      obtain rfl : k = k' := by
        rw [hca] at hc
        injection hc
      obtain rfl := Option.some.inj (hk.symm.trans (mem_bareLoops.1 (List.mem_reverse.1 hk')))
      exact hN a ha (List.map_eq_nil_iff.1 (List.isRotated_nil_iff.1 ha'))
  · rw [List.mem_map, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨k, u, hk, hc, -⟩ := hrot ha
      exact ⟨k, List.mem_range.2 (List.getElem?_eq_some_iff.1 hk).1, hc.symm⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' := List.getElem?_eq_getElem (List.mem_range.1 hk)
      by_cases hu : d.loops[k]'(List.mem_range.1 hk) = []
      · refine ⟨(.loop k, []), ?_, rfl⟩
        rw [e, read_circles]
        exact List.mem_append_right _
          (List.mem_map.2 ⟨k, List.mem_reverse.2 (mem_bareLoops.2 (hu ▸ hk')), rfl⟩)
      · obtain ⟨v, hv, huv⟩ := exists_isRotated_of_links (isOpen_of_valid h.1 h.2.2.1) hopen
          (hw.mem_links h hl hr) (List.getElem_mem _) hu
        obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
        obtain ⟨k', u', hk'', hca, ha'⟩ := hrot ha
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hu
        obtain rfl := heq hk' hk'' hx (ha'.mem_iff.1 (huv.mem_iff.1 hx))
        exact ⟨a, ha, hca⟩

/-- The word that draws a Gauss diagram, as a picture. -/
abbrev Draws.picture : Picture [] (rowEnds d row) := ⟨w, hw.isPath h.1 h.2.1 h.2.2.1⟩

/-- The word that draws a Gauss diagram is numbered. -/
theorem Draws.isNumbered (hr : row.map Prod.fst = outer d) : IsNumbered (hw.picture h) := by
  have h1 := hw.colours_perm h hl hr
  constructor
  · have h2 := (perm_of_eq_nodes hl).2
    change ((couponsOf w).map Vertex.number).Perm (List.range (couponsOf w).length)
    rw [← List.length_map (f := Vertex.number), hw.numbers_eq, h2.length_eq, List.length_range]
    exact h2
  · have h2 := h1.length_eq
    rw [List.length_map, List.length_map, List.length_range] at h2
    change ((read [] w).2.map Prod.fst).Perm ((List.range (read [] w).2.length).map Label.loop)
    rw [h2]
    exact h1

/-- The Gauss diagram of a word that draws a Gauss diagram is this diagram, with other names of the
crossings. -/
theorem Draws.relisted (hr : row.map Prod.fst = outer d) :
    Relisted ((gauss (hw.picture h)).relabel (crossingAt l) d.chords) d := by
  have h1 := hasSides_read (hw.isPath h.1 h.2.1 h.2.2.1)
  have h2 := strands_perm_of_links (hw.isOpen h hl hr) (isOpen_of_valid h.1 h.2.2.1)
    fun m => (hw.mem_links h hl hr m).symm
  have h3 := hw.colours_perm h hl hr
  have hlen : (read [] w).2.length = d.loops.length := by simpa using h3.length_eq
  refine (ChordRel.relisted_iff _ _).2 ⟨?_, ?_, h.2.1.trans h1.caps.symm, rfl, h2, ?_⟩
  · refine Eq.trans ?_ h1.ends.symm
    rw [rowEnds_eq hr, List.length_map, List.length_range]
  · change d.vertices = (List.range (couponsOf w).length).map fun n =>
      ((couponsOf w).find? fun v => v.number = n).elim true Vertex.sign
    have h4 := (perm_of_eq_nodes hl).2
    refine List.ext_getElem (by simp [hw.vertices_eq, h4.length_eq]) fun n hn _ => ?_
    have h5 : coupon d n ∈ couponsOf w := hw.vertices_eq ▸
      List.mem_map_of_mem (h4.symm.subset (List.mem_range.2 hn))
    have h6 := find?_number (hw.isNumbered h hl hr).nodup_numbers h5
    rw [List.getElem_map, List.getElem_range]
    exact .trans (by simp [coupon, hn]) (congrArg (·.elim true Vertex.sign) h6.symm)
  · change d.loops.map _ = (((List.range (read [] w).2.length).map fun k =>
      ((read [] w).2.lookup (Label.loop k)).getD []).map
        (List.map (Mark.map (crossingAt l)))).map _
    refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
    rw [List.length_map] at hk
    obtain ⟨a, ha, hak⟩ := List.mem_map.1 (h3.symm.subset
      (List.mem_map_of_mem (List.mem_range.2 hk)))
    obtain ⟨k', u, hk', hc, hau⟩ := hw.exists_isRotated h hl hr ha
    obtain rfl : k = k' := by
      rw [hak] at hc
      injection hc
    have h6 := lookup_of_mem (hw.isNumbered h hl hr).nodup_labels ha
    rw [hak] at h6
    simp only [List.getElem_map, List.getElem_range, h6, Option.getD_some]
    rw [Cycle.coe_eq_coe, (List.getElem?_eq_some_iff.1 hk').2]
    exact hau.symm

/-- **A word that draws a Gauss diagram is a numbered picture of it**: the crossings of the picture
are those of the diagram in the order in which they are drawn. -/
theorem Draws.numbers (hr : row.map Prod.fst = outer d) :
    ∃ e, Numbers (crossingAt l) (sgn (gauss (hw.picture h))) (gauss (hw.picture h)) e ∧
      Relisted e d := by
  have h1 := hw.relisted h hl hr
  have h2 := hw.isNumbered h hl hr
  have h3 := (h.relisted (ChordRel.relisted_symm h1)).1
  have h4 : ∀ c ∈ names (gauss (hw.picture h)), c < (gauss (hw.picture h)).chords.length := by
    rintro c (hc | hc)
    exacts [h2.valid.chord_lt hc rfl, h2.valid.chord_lt hc rfl]
  refine ⟨_, ⟨h3, rfl, fun a ha b hb e => h2.valid.injOn_relabel h3
    (by simpa using h4 a ha) (by simpa using h4 b hb) e, fun c hc => ?_⟩, h1⟩
  have h5 : (gauss (hw.picture h)).chords = (l.filterMap Sum.getLeft?).map (sgn d) :=
    (chords_gauss _).trans hw.signs_eq
  have h6 := h4 c hc
  rw [h5, List.length_map] at h6
  have h7 : sgn (gauss (hw.picture h)) c = sgn d (l.filterMap Sum.getLeft?)[c] := by
    rw [sgn, h5, List.getD_eq_getElem _ _ (by simpa using h6), List.getElem_map]
  rw [h7]
  change sgn d (crossingAt l c) = _
  rw [crossingAt, List.getD_eq_getElem _ _ h6]

end

/-- The tangle ends of a plane diagram are the upper ends of a tangle with one or two ends. -/
theorem isEnds_rowEnds (h : IsDiagram d) (hr : row.map Prod.fst = outer d) :
    IsEnds (rowEnds d row) := by
  rw [rowEnds_eq hr]
  exact ⟨by simpa using h.2.2.2.1, by simp⟩

/-- **Every plane diagram is the Gauss diagram of a numbered picture**, up to the numbers of its
crossings and the order in which its edges are listed. -/
theorem exists_isRewritten_gauss (h : IsDiagram d) :
    ∃ t, IsEnds t ∧ ∃ w : Picture [] t, IsNumbered w ∧ IsRewritten (gauss w) d := by
  obtain ⟨l, hl, w, row, hr, hw⟩ := exists_draws_of_isDiagram h
  obtain ⟨e, he, he'⟩ := hw.numbers h hl hr
  have h1 := hw.isNumbered h hl hr
  exact ⟨_, isEnds_rowEnds h hr, _, h1, (isRewritten_of_numbers h1.valid he).tail (.inl he')⟩

end RefinedNotions.TrivalentIsotopy
