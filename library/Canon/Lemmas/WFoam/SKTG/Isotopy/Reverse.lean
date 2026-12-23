import Canon.Lemmas.WFoam.ChordRel.Stable
import Canon.Lemmas.WFoam.SKTG.Graph
import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves
import Canon.Lemmas.WFoam.SKTG.Plane.Corner
import Canon.Lemmas.WFoam.Symbol.Kept

/-!
# Reversing some edges of a knotted graph respects the moves

The diagram of a knotted graph with some of its edges and closed components reversed has the same
crossings, and the crossings of a reversed piece with the others change sign. A Reidemeister move of
the diagram is a Reidemeister move of the diagram with these pieces reversed.

## Main definitions

* `WFoamB.SKTG.Reverses`: a diagram with some pieces reversed.

## Main results

* `WFoamB.SKTG.Reverses.move`: reversing pieces respects the moves.
* `WFoamB.SKTG.Move.switch`, `WFoamB.SKTG.Move.switchLoop`: the orientation switches respect them.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-- Two passages through crossings are consecutive in one order only. -/
theorem not_before_of_before {d : Diagram Bool} (hd : d.Valid) {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (h : Before x y d) : ¬ Before y x d := by
  intro h'
  have hnd : (d.marks.filter fun z => z ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hsub : ∀ a b, Before a b d → a ≠ Mark.wen → b ≠ Mark.wen →
      [a, b].Sublist (d.marks.filter fun z => z ≠ Mark.wen) := by
    rintro a b ⟨u, hu, hab⟩ ha hb
    have h1 : [a, b].Sublist d.marks := hab.sublist.trans (List.sublist_flatten_of_mem hu)
    simpa [ha, hb] using h1.filter fun z => decide (z ≠ Mark.wen)
  have hxy : x ≠ y := by
    rintro rfl
    simpa using hnd.sublist (hsub x x h hx hx)
  have key : ∀ a b, [a, b].Sublist (d.marks.filter fun z => z ≠ Mark.wen) →
      a ∈ [x, y] → b ∈ [x, y] →
      [a, b] = (d.marks.filter fun z => z ≠ Mark.wen).filter fun z => z ∈ [x, y] := by
    intro a b hab ha hb
    have h1 := hab.filter fun z => decide (z ∈ [x, y])
    rw [List.filter_eq_self.2 (by simp_all)] at h1
    exact h1.eq_of_length_le ((hnd.filter _).subperm (l₂ := [x, y]) fun z hz => by
      simpa using (List.mem_filter.1 hz).2).length_le
  have := (key x y (hsub x y h hx hy) (by simp) (by simp)).trans
    (key y x (hsub y x h' hy hx) (by simp) (by simp)).symm
  exact hxy (List.cons.inj this).1

/-- A mark of a diagram is not a passage through a crossing that the diagram does not have. -/
theorem ne_pieceMark_of_mem_marks {d : Diagram Bool} (hd : d.Valid) {x : Mark} (hx : x ∈ d.marks)
    (up : Bool) {n : ℕ} (hn : d.chords.length ≤ n) : x ≠ pieceMark up n := by
  rcases hd.mark_lt hx with rfl | ⟨k, hk, rfl | rfl⟩
  · exact (pieceMark_ne_wen up n).symm
  · exact fun h => (hk.trans_le hn).ne (pieceMark_eq_iff (o := true).1 h).2
  · exact fun h => (hk.trans_le hn).ne (pieceMark_eq_iff (o := false).1 h).2

/-- The signs of the crossings after the fourth move at the legs that point away from the vertex as
told by `a`. -/
def slideSigns (l : List Bool) (c : ℕ) (s : Bool) (a : Leg → Bool) (i : Leg) : List Bool :=
  l.set c (if a i != a (i + 1) then s else !s) ++ [if a i != a (i + 2) then s else !s]

/-- The signs of the crossings after a piece has been slid across a vertex. -/
theorem getD_slideSigns {l : List Bool} {c : ℕ} (hc : c < l.length) (s : Bool) (a : Leg → Bool)
    (i : Leg) {k : ℕ} (hk : k < l.length + 1) : (slideSigns l c s a i).getD k true =
      if k = l.length then s == (a i != a (i + 2)) else
      if k = c then s == (a i != a (i + 1)) else l.getD k true := by
  have hs : ∀ b : Bool, (if b then s else !s) = (s == b) := fun b => by cases s <;> cases b <;> rfl
  unfold slideSigns
  rw [hs, hs, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h1 : k = l.length
  · simp [h1]
  · have h2 : k < l.length := by omega
    by_cases h3 : k = c
    · subst h3
      simp [h1, hc]
    · simp [h1, h2, h3, Ne.symm h3]

/-- The fourth move, with its signs listed. -/
theorem slide_eq (up : Bool) (v : ℕ) (l : Leg) (c : ℕ) (d : Diagram Bool) : slide up v l c d =
    Diagram.insertAt (End.leg v (l + 2)) (pieceMark (!up) d.chords.length)
      (Diagram.insertAt (End.leg v (l + 1)) (pieceMark (!up) c)
        (d.reword (fun w => w.flatMap (slidMark up c c d.chords.length
            ((sgn d c == (d.strandFrom (End.leg v l)).isSome) == up)))
          (slideSigns d.chords c (sgn d c) (fun k => (d.strandFrom (End.leg v k)).isSome) l))) := by
  cases up <;> rfl

/-- The diagram `e` is the diagram `d` with some of its edges and closed components reversed, the
signs of the vertices left open: the edges whose ends satisfy `α` and the closed components whose
numbers satisfy `β`; the crossings of exactly one reversed piece change sign, where `B` tells
whether a mark lies on a reversed edge or closed component. -/
structure Reverses (α : End → Bool) (β : ℕ → Bool) (B : Mark → Bool) (d e : Diagram Bool) :
    Prop where
  ends : e.ends = d.ends
  vertices : e.vertices.length = d.vertices.length
  caps : e.caps = d.caps
  strands : e.strands = d.strands.map fun t => if α t.1 then revStrand t else t
  loops : e.loops = d.loops.mapIdx fun k w => if β k then w.reverse else w
  chords : e.chords.length = d.chords.length
  sgn_eq : ∀ c < d.chords.length,
    sgn e c = (sgn d c != (B (Mark.over c) != B (Mark.under c)))
  onStrand : ∀ t ∈ d.strands, α t.2.2 = α t.1 ∧ ∀ x ∈ t.2.1, B x = α t.1
  onLoop : ∀ k w, d.loops[k]? = some w → ∀ x ∈ w, B x = β k

namespace Reverses

variable {α : End → Bool} {β : ℕ → Bool} {B B' : Mark → Bool} {d d' e e' : Diagram Bool}

/-- The word of the reversed diagram that belongs to a word of the diagram. -/
theorem exists_mem_words (h : Reverses α β B d e) {u : List Mark} (hu : u ∈ d.words) :
    ∃ b, (∀ x ∈ u, B x = b) ∧ (if b then u.reverse else u) ∈ e.words := by
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    refine ⟨α t.1, (h.onStrand t ht).2, List.mem_append_left _ (List.mem_map.2
      ⟨_, h.strands ▸ List.mem_map_of_mem ht, ?_⟩)⟩
    cases α t.1 <;> rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    refine ⟨β k, h.onLoop k _ (List.getElem?_eq_getElem hk), List.mem_append_right _ ?_⟩
    rw [h.loops]
    exact List.mem_mapIdx.2 ⟨k, hk, rfl⟩

/-- The word of the diagram that belongs to a word of the reversed diagram. -/
theorem exists_of_mem_words (h : Reverses α β B d e) {w : List Mark} (hw : w ∈ e.words) :
    ∃ u ∈ d.words, ∃ b, (∀ x ∈ u, B x = b) ∧ w = if b then u.reverse else u := by
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hw
    rw [h.strands] at ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    refine ⟨t.2.1, List.mem_append_left _ (List.mem_map_of_mem ht), α t.1, (h.onStrand t ht).2, ?_⟩
    cases α t.1 <;> rfl
  · rw [h.loops] at hw
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hw
    exact ⟨_, List.mem_append_right _ (List.getElem_mem hk), β k,
      h.onLoop k _ (List.getElem?_eq_getElem hk), rfl⟩

/-- Two marks on a reversed piece are consecutive in the opposite order. -/
theorem before_iff (h : Reverses α β B d e) (x y : Mark) :
    Before x y e ↔ if B x then Before y x d else Before x y d := by
  have hrev : ∀ u : List Mark, [x, y] <:+: u.reverse ↔ [y, x] <:+: u := fun u => by
    rw [← List.reverse_infix (l₂ := u)]
    rfl
  constructor
  · rintro ⟨w, hw, hxy⟩
    obtain ⟨u, hu, b, hb, rfl⟩ := h.exists_of_mem_words hw
    have hx : x ∈ u := by
      have := hxy.subset (List.mem_cons_self (a := x))
      cases b
      · exact this
      · exact List.mem_reverse.1 this
    rw [hb x hx]
    cases b
    · exact ⟨u, hu, hxy⟩
    · exact ⟨u, hu, (hrev u).1 hxy⟩
  · intro hxy
    have key : ∀ u ∈ d.words, x ∈ u → (if B x then [y, x] <:+: u else [x, y] <:+: u) →
        Before x y e := by
      intro u hu hx hxu
      obtain ⟨b, hb, hm⟩ := h.exists_mem_words hu
      rw [hb x hx] at hxu
      cases b
      · exact ⟨u, hm, hxu⟩
      · exact ⟨_, hm, (hrev u).2 hxu⟩
    split_ifs at hxy with hB
    · obtain ⟨u, hu, hxu⟩ := hxy
      exact key u hu (hxu.subset (by simp)) (by rwa [if_pos hB])
    · obtain ⟨u, hu, hxu⟩ := hxy
      exact key u hu (hxu.subset (by simp)) (by rwa [if_neg hB])

/-- Marks that follow each other are both on a reversed edge, or neither is. -/
theorem apply_eq_of_adjacent (h : Reverses α β B d e) {x y : Mark} (hxy : Adjacent x y d) :
    B x = B y := by
  rcases hxy with ⟨u, hu, hxy⟩ | ⟨u, hu, hxy⟩
  all_goals
    obtain ⟨b, hb, -⟩ := h.exists_mem_words hu
    rw [hb x (hxy.subset (by simp)), hb y (hxy.subset (by simp))]

/-- Reversing edges keeps the marks that follow each other. -/
theorem adjacent_iff (h : Reverses α β B d e) (x y : Mark) : Adjacent x y e ↔ Adjacent x y d := by
  have hB : ∀ x y, Before x y d → B x = B y := fun x y hxy => h.apply_eq_of_adjacent (Or.inl hxy)
  unfold Adjacent
  rw [h.before_iff, h.before_iff]
  constructor
  · split_ifs <;> tauto
  · rintro (hxy | hxy)
    · rw [hB x y hxy]
      split_ifs <;> tauto
    · rw [hB y x hxy]
      split_ifs <;> tauto

/-- Reversing edges keeps the marks next to the ends. -/
theorem nextTo_iff (h : Reverses α β B d e) (x : Mark) (ε : End) :
    NextTo x ε e ↔ NextTo x ε d := by
  have key : ∀ t : Strand, (((if α t.1 then revStrand t else t).1 = ε ∧
      (if α t.1 then revStrand t else t).2.1.head? = some x) ∨
      ((if α t.1 then revStrand t else t).2.2 = ε ∧
        (if α t.1 then revStrand t else t).2.1.getLast? = some x)) ↔
      ((t.1 = ε ∧ t.2.1.head? = some x) ∨ (t.2.2 = ε ∧ t.2.1.getLast? = some x)) := fun t => by
    cases α t.1
    · rfl
    · simp only [if_true, revStrand, List.head?_reverse, List.getLast?_reverse]
      exact or_comm
  unfold NextTo
  rw [h.strands]
  simp only [List.mem_map, exists_exists_and_eq_and, key]

/-- A change of the words of a diagram, on the diagram with some pieces reversed. -/
theorem reword (h : Reverses α β B d e) {φ ψ : List Mark → List Mark} {l l' : List Bool}
    (hφ : ∀ u ∈ d.words, ∀ b, (∀ x ∈ u, B x = b) →
      ψ (if b then u.reverse else u) = (if b then (φ u).reverse else φ u) ∧ ∀ x ∈ φ u, B' x = b)
    (hl : l'.length = l.length) (hs : ∀ c < l.length,
      l'.getD c true = (l.getD c true != (B' (Mark.over c) != B' (Mark.under c)))) :
    Reverses α β B' (d.reword φ l) (e.reword ψ l') where
  ends := h.ends
  vertices := h.vertices
  caps := h.caps
  strands := by
    rw [strands_reword, strands_reword, h.strands, List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have := (hφ t.2.1 (List.mem_append_left _ (List.mem_map_of_mem ht)) _ (h.onStrand t ht).2).1
    simp only [Function.comp_apply]
    cases hα : α t.1 <;> rw [hα] at this
    · exact congrArg (fun w => (t.1, w, t.2.2)) this
    · exact congrArg (fun w => (t.2.2, w, t.1)) this
  loops := by
    rw [loops_reword, loops_reword, h.loops]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    have hk' : k < d.loops.length := by simpa using hk
    have := (hφ d.loops[k] (List.mem_append_right _ (List.getElem_mem hk')) _
      (h.onLoop k _ (List.getElem?_eq_getElem hk'))).1
    simpa using this
  chords := hl
  sgn_eq := hs
  onStrand t ht := by
    rw [strands_reword] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨(h.onStrand s hs).1,
      (hφ s.2.1 (List.mem_append_left _ (List.mem_map_of_mem hs)) _ (h.onStrand s hs).2).2⟩
  onLoop k w hw := by
    rw [loops_reword, List.getElem?_map] at hw
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact (hφ u (List.mem_append_right _ (List.mem_of_getElem? hu)) _ (h.onLoop k u hu)).2

/-- A mark put next to an end of a diagram and of the reversed diagram. -/
theorem insertAt (h : Reverses α β B d e) (hne : ∀ t ∈ d.strands, t.1 ≠ t.2.2) {ε : End}
    {x : Mark} (hx : B x = α ε) : Reverses α β B (insertAt ε x d) (insertAt ε x e) where
  ends := h.ends
  vertices := h.vertices
  caps := h.caps
  strands := by
    unfold Diagram.insertAt setStrands
    rw [strands_mk, strands_mk, h.strands, List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have := hne t ht
    simp only [Function.comp_apply]
    cases hα : α t.1
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all [revStrand]
  loops := h.loops
  chords := h.chords
  sgn_eq := h.sgn_eq
  onStrand t ht := by
    unfold Diagram.insertAt setStrands at ht
    rw [strands_mk] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    have := h.onStrand s hs
    split_ifs with h1 h2
    · refine ⟨this.1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hx, ← h1]
      · exact this.2 y hy
    · refine ⟨this.1, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact this.2 y hy
      · rw [List.mem_singleton.1 hy, hx, ← h2]
        exact this.1
    · exact this
  onLoop := h.onLoop

/-- The marks of a diagram on the reversed pieces do not depend on the choice of `B`. -/
theorem apply_eq (h : Reverses α β B d e) (h' : Reverses α β B' d e') {x : Mark}
    (hx : x ∈ d.marks) : B x = B' x := by
  rcases mem_marks.1 hx with ⟨t, ht, hxt⟩ | ⟨w, hw, hxw⟩
  · rw [(h.onStrand t ht).2 x hxt, (h'.onStrand t ht).2 x hxt]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rw [h.onLoop k _ (List.getElem?_eq_getElem hk) x hxw,
      h'.onLoop k _ (List.getElem?_eq_getElem hk) x hxw]

/-- The reversed diagram is determined by the reversed edges and by the signs of its vertices. -/
theorem eq_of_vertices_eq (hd : d.Valid) (h : Reverses α β B d e) (h' : Reverses α β B' d e')
    (hv : e.vertices = e'.vertices) : e = e' := by
  have hc : e.chords = e'.chords := by
    refine List.ext_getElem (h.chords.trans h'.chords.symm) fun c hc hc' => ?_
    have hcd : c < d.chords.length := h.chords ▸ hc
    have h1 := h.sgn_eq c hcd
    have h2 := h'.sgn_eq c hcd
    rw [h.apply_eq h' (hd.mem_marks hcd).1, h.apply_eq h' (hd.mem_marks hcd).2, ← h2] at h1
    unfold sgn at h1
    rwa [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hc'] at h1
  rw [← mk_eta e, ← mk_eta e', hv, hc, h.ends, h'.ends, h.caps, h'.caps, h.strands, h'.strands,
    h.loops, h'.loops]

/-! ### The moves -/

/-- Reversing edges respects writing differently. -/
theorem relisted (h : Reverses α β B d e) (h' : Reverses α β B' d' e') (hd : d.Valid)
    (hv : e'.vertices = e.vertices) (hm : Relisted d d') : Relisted e e' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (ChordRel.relisted_iff d d').1 hm
  have hlen : d'.loops.length = d.loops.length := by simpa using congrArg List.length h6
  have hrot : ∀ k (hk : k < d'.loops.length), d'.loops[k] ~r d.loops[k] := fun k hk => by
    have := List.getElem_of_eq h6 (i := k) (by simpa using hk)
    rw [List.getElem_map, List.getElem_map] at this
    exact Cycle.coe_eq_coe.1 this
  have hB : ∀ x ∈ d.marks, B x = B' x := fun x hx => by
    rcases mem_marks.1 hx with ⟨t, ht, hxt⟩ | ⟨w, hw, hxw⟩
    · rw [(h.onStrand t ht).2 x hxt, (h'.onStrand t (h5.mem_iff.2 ht)).2 x hxt]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      rw [h.onLoop k _ (List.getElem?_eq_getElem hk) x hxw,
        h'.onLoop k _ (List.getElem?_eq_getElem (hlen ▸ hk)) x ((hrot k (hlen ▸ hk)).mem_iff.2 hxw)]
  refine (ChordRel.relisted_iff e e').2 ⟨?_, hv, ?_, ?_, ?_, ?_⟩
  · rw [h'.ends, h1, h.ends]
  · rw [h'.caps, h3, h.caps]
  · refine List.ext_getElem (by rw [h'.chords, h4, h.chords]) fun c hc hc' => ?_
    have hcd : c < d.chords.length := h.chords ▸ hc'
    have e1 := h.sgn_eq c hcd
    have e2 := h'.sgn_eq c (h4 ▸ hcd)
    rw [hB _ (hd.mem_marks hcd).1, hB _ (hd.mem_marks hcd).2] at e1
    unfold sgn at e1 e2
    rw [h4, ← e1] at e2
    rwa [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hc'] at e2
  · rw [h.strands, h'.strands]
    exact h5.map _
  · rw [h.loops, h'.loops]
    refine List.ext_getElem (by simp [hlen]) fun k hk _ => ?_
    have hk' : k < d'.loops.length := by simpa using hk
    rw [List.getElem_map, List.getElem_map, List.getElem_mapIdx, List.getElem_mapIdx]
    refine Cycle.coe_eq_coe.2 ?_
    split_ifs
    · exact (hrot k hk').reverse
    · exact hrot k hk'

/-- The change of the marks `f`, when `B'` tells for the new marks what `B` tells for the old
ones. -/
theorem map_marks (h : Reverses α β B d e) {f : Mark → Mark} {l l' : List Bool}
    (hf : ∀ x ∈ d.marks, B' (f x) = B x) (hl : l'.length = l.length) (hs : ∀ c < l.length,
      l'.getD c true = (l.getD c true != (B' (Mark.over c) != B' (Mark.under c)))) :
    Reverses α β B' (d.reword (fun w => w.map f) l) (e.reword (fun w => w.map f) l') := by
  refine h.reword (fun u hu b hb => ⟨by cases b <;> simp, fun y hy => ?_⟩) hl hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  rw [hf x (mem_marks_of_mem_words hu hx), hb x hx]

/-- A renumbering of the crossings of the reversed diagram. -/
theorem exists_renumber (h : Reverses α β B d e) (hm : Renumber d d') :
    ∃ B' e', Reverses α β B' d' e' ∧ e'.vertices = e.vertices ∧ Renumber e e' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ, τ = fun c => if c = a then b else if c = b then a else c := ⟨_, rfl⟩
  have hττ : ∀ c, τ (τ c) = c := fun c => by
    rw [hτ]
    dsimp only
    split_ifs <;> simp_all
  have hlt : ∀ c < d.chords.length, τ c < d.chords.length := fun c hc => by
    rw [hτ]
    dsimp only
    split_ifs <;> assumption
  have hch : ∀ D : Diagram Bool, D.chords.length = d.chords.length →
      ((List.range D.chords.length).filterMap fun i => D.chords[τ i]?) =
        (List.range D.chords.length).map fun i => sgn D (τ i) := fun D hD => by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    have hi' := hlt i (hD ▸ List.mem_range.1 hi)
    rw [← hD] at hi'
    simp [sgn, List.getElem?_eq_getElem hi']
  have hsw : ∀ D : Diagram Bool, D.chords.length = d.chords.length → D.swapChords a b =
      D.reword (fun w => w.map (Mark.map τ))
        ((List.range D.chords.length).map fun i => sgn D (τ i)) := fun D hD => by
    rw [← hch D hD, hτ]
    rfl
  refine ⟨fun x => B (Mark.map τ x), e.swapChords a b, ?_, rfl, a, ?_, b, ?_, rfl⟩
  · rw [hsw d rfl, hsw e h.chords]
    refine h.map_marks (fun x _ => ?_) (by simp [h.chords]) fun c hc => ?_
    · have : Mark.map τ (Mark.map τ x) = x := by
        rcases x with (c | c) | u
        · exact congrArg Mark.over (hττ c)
        · exact congrArg Mark.under (hττ c)
        · rfl
      rw [this]
    · have hc' : c < d.chords.length := by simpa using hc
      have := h.sgn_eq (τ c) (hlt c hc')
      rw [List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ (by simpa [h.chords] using hc)]
      simp only [List.getElem_map, List.getElem_range]
      exact this
  · exact List.mem_range.2 (h.chords ▸ ha')
  · exact List.mem_range.2 (h.chords ▸ hb')

/-- Two marks exchanged in a diagram and in the reversed diagram. -/
theorem swapMarks (h : Reverses α β B d e) {x y : Mark} (hxy : B x = B y) :
    Reverses α β B (d.swapMarks x y) (e.swapMarks x y) := by
  refine h.map_marks (fun z _ => ?_) h.chords h.sgn_eq
  split_ifs with h1 h2
  · rw [h1, hxy]
  · rw [h2, hxy]
  · rfl

/-- The spun first move of the reversed diagram. -/
theorem exists_moveR1s (h : Reverses α β B d e) (hm : MoveR1s d d') :
    ∃ B' e', Reverses α β B' d' e' ∧ e'.vertices = e.vertices ∧ MoveR1s e e' := by
  obtain ⟨c, hc, hadj, rfl⟩ := hm
  exact ⟨B, e.swapMarks (Mark.over c) (Mark.under c), h.swapMarks (h.apply_eq_of_adjacent hadj),
    rfl, c, List.mem_range.2 (h.chords ▸ List.mem_range.1 hc), (h.adjacent_iff _ _).2 hadj, rfl⟩

/-- The second move of the reversed diagram. -/
theorem exists_moveR2 (h : Reverses α β B d e) (hd : d.Valid) (he : e.Valid) (hm : MoveR2 d d') :
    ∃ B' e', Reverses α β B' d' e' ∧ e'.vertices = e.vertices ∧ MoveR2 e e' := by
  obtain ⟨a, ha, b, hb, hs, ho, hu, rfl⟩ := hm
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  refine ⟨?_, e.removeChords [a, b], ?_, rfl, a, List.mem_range.2 (h.chords ▸ ha'), b,
    List.mem_range.2 (h.chords ▸ hb'), ?_, (h.adjacent_iff _ _).2 ho, (h.adjacent_iff _ _).2 hu,
    rfl⟩
  · exact fun x => B (Mark.map (Function.invFunOn (rank ((Finset.range d.chords.length).filter
      fun c => c ∉ [a, b])) ↑((Finset.range d.chords.length).filter fun c => c ∉ [a, b])) x)
  · rw [removeChords_eq_kept hd, removeChords_eq_kept he, h.chords]
    obtain ⟨S, hS⟩ : ∃ S, S = (Finset.range d.chords.length).filter fun c => c ∉ [a, b] := ⟨_, rfl⟩
    rw [← hS]
    have hinv : ∀ c ∈ S, Function.invFunOn (rank S) ↑S (rank S c) = c := fun c hc =>
      (rank_injOn S).leftInvOn_invFunOn hc
    refine h.reword (fun u hu b hb => ⟨?_, fun y hy => ?_⟩) ?_ fun c hc => ?_
    · cases b
      · rfl
      · exact Mark.keep_reverse S u
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨hxu, hxS⟩ := List.mem_filter.1 hx
      rw [← hb x hxu]
      rcases x with (c | c) | v
      · exact congrArg (fun c => B (Mark.over c)) (hinv c (of_decide_eq_true hxS))
      · exact congrArg (fun c => B (Mark.under c)) (hinv c (of_decide_eq_true hxS))
      · rfl
    · rw [length_keptAttrs, length_keptAttrs, h.chords]
    · have hSn : ∀ k ∈ S, k < d.chords.length := fun k hk => by
        rw [hS] at hk
        exact Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      rw [length_keptAttrs, rank_eq_card hSn, ← Finset.mem_range, ← image_rank_eq_range] at hc
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      have e1 := h.sgn_eq k (hSn k hk)
      unfold sgn at e1
      rw [List.getD_eq_getElem?_getD] at e1 ⊢
      rw [List.getD_eq_getElem?_getD] at e1 ⊢
      rw [getElem?_keptAttrs hk (hSn k hk), getElem?_keptAttrs hk (h.chords ▸ hSn k hk), e1,
        show Mark.map _ (Mark.over (rank S k)) = Mark.over k from congrArg Mark.over (hinv k hk),
        show Mark.map _ (Mark.under (rank S k)) = Mark.under k from congrArg Mark.under (hinv k hk)]
  · have ea := h.sgn_eq a ha'
    have eb := h.sgn_eq b hb'
    rw [h.apply_eq_of_adjacent ho, h.apply_eq_of_adjacent hu] at ea
    rw [ea, eb]
    exact fun h' => hs (by simpa using h')

/-- Reversing an edge turns the order of the marks on it around. -/
theorem before_iff_of_adjacent (h : Reverses α β B d e) (hd : d.Valid) {x y : Mark}
    (hx : x ≠ Mark.wen) (hy : y ≠ Mark.wen) (hxy : Adjacent x y d) :
    Before x y e ↔ (Before x y d ↔ B x = false) := by
  have h1 := not_before_of_before hd hx hy
  have h2 : Before x y d ∨ Before y x d := hxy
  rw [h.before_iff]
  cases B x
  · simp
  · simp
    tauto

/-- How the condition of the third move on its signs and orders changes with reversed edges. -/
theorem signs_iff (s t : Bool) {f g u v : Bool} (h : (f != g) = (u != v)) (p q : Prop) :
    ((s != f) = (t != g) ↔ ((p ↔ u = false) ↔ (q ↔ v = false))) ↔ (s = t ↔ (p ↔ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq] <;> revert s t f g u v <;> decide

/-- The third move of the reversed diagram. -/
theorem exists_moveR3 (h : Reverses α β B d e) (hd : d.Valid) (hm : MoveR3 d d') :
    ∃ B' e', Reverses α β B' d' e' ∧ e'.vertices = e.vertices ∧ MoveR3 e e' := by
  obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, hs1, hs2, rfl⟩ := hm
  have b1 := h.apply_eq_of_adjacent h1
  have b2 := h.apply_eq_of_adjacent h2
  have b3 := h.apply_eq_of_adjacent h3
  have ea := h.sgn_eq a (List.mem_range.1 ha)
  have eb := h.sgn_eq b (List.mem_range.1 hb)
  have ec := h.sgn_eq c (List.mem_range.1 hc)
  refine ⟨B, _, ((h.swapMarks b1).swapMarks b2).swapMarks b3, rfl, a,
    List.mem_range.2 (h.chords ▸ List.mem_range.1 ha), b,
    List.mem_range.2 (h.chords ▸ List.mem_range.1 hb),
    c, List.mem_range.2 (h.chords ▸ List.mem_range.1 hc), hac, (h.adjacent_iff _ _).2 h1,
    (h.adjacent_iff _ _).2 h2, (h.adjacent_iff _ _).2 h3, ?_, ?_, rfl⟩
  · rw [h.before_iff_of_adjacent hd (under_ne_wen a) (over_ne_wen c) h2,
      h.before_iff_of_adjacent hd (under_ne_wen b) (under_ne_wen c) h3, ea, eb, b1, b2, b3]
    refine (signs_iff _ _ ?_ _ _).2 hs1
    cases B (Mark.over b) <;> cases B (Mark.over c) <;> cases B (Mark.under c) <;> rfl
  · rw [h.before_iff_of_adjacent hd (over_ne_wen a) (over_ne_wen b) h1,
      h.before_iff_of_adjacent hd (under_ne_wen a) (over_ne_wen c) h2, eb, ec, b1, b2, b3]
    refine (signs_iff _ _ ?_ _ _).2 hs2
    cases B (Mark.over b) <;> cases B (Mark.over c) <;> cases B (Mark.under c) <;> rfl

/-- Whether a leg of a vertex points away from it in the reversed diagram. -/
theorem isSome_strandFrom (h : Reverses α β B d e) (hd : d.Valid) {v : ℕ}
    (hv : v < d.vertices.length) (l : Leg) : (e.strandFrom (End.leg v l)).isSome =
      ((d.strandFrom (End.leg v l)).isSome != α (End.leg v l)) := by
  have hmem : End.leg v l ∈ d.skeletonEnds := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨v, List.mem_range.2 hv, ?_⟩))
    fin_cases l <;> simp
  have hc := count_starts_add_stops hd.1 (End.leg v l)
  rw [List.count_eq_one_of_mem (nodup_skeletonEnds d) hmem] at hc
  have h3 : End.leg v l ∈ d.stops ↔ End.leg v l ∉ d.starts := by
    rw [← List.count_pos_iff, ← List.count_eq_zero]
    omega
  have he : End.leg v l ∈ e.starts ↔
      if α (End.leg v l) then End.leg v l ∈ d.stops else End.leg v l ∈ d.starts := by
    unfold starts stops
    rw [h.strands, List.map_map]
    simp only [List.mem_map, Function.comp_apply]
    constructor
    · rintro ⟨s, hs, e'⟩
      have h1 := (h.onStrand s hs).1
      cases hα : α s.1
      · rw [hα] at e'
        rw [← e', if_neg (by simpa using hα)]
        exact ⟨s, hs, rfl⟩
      · rw [hα] at e'
        rw [← e', if_pos (by simpa [revStrand, h1] using hα)]
        exact ⟨s, hs, rfl⟩
    · intro h'
      split_ifs at h' with hα
      · obtain ⟨s, hs, e'⟩ := h'
        refine ⟨s, hs, ?_⟩
        rw [← (h.onStrand s hs).1, e', hα]
        exact e'
      · obtain ⟨s, hs, e'⟩ := h'
        refine ⟨s, hs, ?_⟩
        rw [e', if_neg hα]
        exact e'
  rw [Bool.eq_iff_iff, strandFrom_isSome_iff, he, h3]
  cases α (End.leg v l)
  · simpa using strandFrom_isSome_iff.symm
  · simpa using (not_congr strandFrom_isSome_iff).symm

/-- A mark next to an end lies on a reversed edge when the end does. -/
theorem apply_eq_of_nextTo (h : Reverses α β B d e) {x : Mark} {ε : End} (hx : NextTo x ε d) :
    B x = α ε := by
  obtain ⟨t, ht, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ := hx
  · exact (h.onStrand t ht).2 x (List.mem_of_mem_head? hx)
  · rw [(h.onStrand t ht).1]
    exact (h.onStrand t ht).2 x (List.mem_of_mem_getLast? hx)

/-- The fourth move of the reversed diagram. -/
theorem exists_slide (h : Reverses α β B d e) (hd : d.Valid) (hm : Slide d d') :
    ∃ B' e', Reverses α β B' d' e' ∧ e'.vertices = e.vertices ∧ Slide e e' := by
  obtain ⟨up, v, hv, l, c, hc, hnext, rfl⟩ := hm
  have hv' := List.mem_range.1 hv
  have hc' := List.mem_range.1 hc
  have hnext' : B (pieceMark (!up) c) = α (End.leg v l) :=
    h.apply_eq_of_nextTo (by cases up <;> exact hnext)
  have hse : sgn e c = (sgn d c != (B (pieceMark up c) != α (End.leg v l))) := by
    rw [h.sgn_eq c hc', ← hnext']
    cases up
    · change (_ != (B (Mark.over c) != B (Mark.under c))) =
        (_ != (B (Mark.under c) != B (Mark.over c)))
      cases B (Mark.over c) <;> cases B (Mark.under c) <;> rfl
    · rfl
  have hcn : c ≠ d.chords.length := hc'.ne
  obtain ⟨B', hB'⟩ : ∃ B' : Mark → Bool, B' = fun z =>
      if z = pieceMark (!up) d.chords.length then α (End.leg v (l + 2)) else
      if z = pieceMark (!up) c then α (End.leg v (l + 1)) else
      if z = pieceMark up d.chords.length then B (pieceMark up c) else B z := ⟨_, rfl⟩
  have hB₁ : B' (pieceMark (!up) d.chords.length) = α (End.leg v (l + 2)) := by simp [hB']
  have hB₂ : B' (pieceMark (!up) c) = α (End.leg v (l + 1)) := by
    simp [hB', pieceMark_eq_iff, hcn]
  have hB₃ : B' (pieceMark up d.chords.length) = B (pieceMark up c) := by
    simp [hB', pieceMark_eq_iff]
  have hB₄ : ∀ z, (∀ up', z ≠ pieceMark up' d.chords.length) → z ≠ pieceMark (!up) c →
      B' z = B z := fun z h1 h2 => by simp [hB', h1, h2]
  have hc₁ : B' (pieceMark up c) = B (pieceMark up c) :=
    hB₄ _ (fun up' => by simp [pieceMark_eq_iff, hcn]) (by simp [pieceMark_eq_iff])
  have hne : ∀ t ∈ d.strands, t.1 ≠ t.2.2 := fun t ht e' => by
    have := (HasSkeleton.nodup_strandEnds hd.1).sublist
      (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun s : Strand => [s.1, s.2.2]) ht))
    simp [e'] at this
  refine ⟨B', slide up v l c e, ?_, rfl, up, v, List.mem_range.2 (h.vertices ▸ hv'), l, c,
    List.mem_range.2 (h.chords ▸ hc'), (h.nextTo_iff _ _).2 hnext, rfl⟩
  rw [slide_eq, slide_eq, h.chords]
  refine ((h.reword ?_ ?_ ?_).insertAt ?_ hB₂).insertAt ?_ hB₁
  · intro u hu b hb
    have hsm : ∀ z ∈ u, slidMark up c c d.chords.length
        ((sgn e c == (e.strandFrom (End.leg v l)).isSome) == up) z = if b then
          (slidMark up c c d.chords.length
            ((sgn d c == (d.strandFrom (End.leg v l)).isSome) == up) z).reverse else
          slidMark up c c d.chords.length
            ((sgn d c == (d.strandFrom (End.leg v l)).isSome) == up) z := by
      intro z hz
      unfold slidMark pair
      rw [legMark_eq]
      by_cases h1 : z = pieceMark (!up) c
      · simp [h1]
      by_cases h2 : z = pieceMark up c
      · have hb' := hb z hz
        rw [h2] at hb'
        rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, hse, h.isSome_strandFrom hd hv', hb']
        cases b <;> cases α (End.leg v l) <;> cases sgn d c <;>
          cases (d.strandFrom (End.leg v l)).isSome <;> cases up <;> rfl
      · simp [h1, h2]
    refine ⟨?_, fun y hy => ?_⟩
    · cases b
      · exact List.flatMap_congr hsm
      · simp only [if_true] at hsm ⊢
        rw [List.reverse_flatMap]
        exact List.flatMap_congr fun z hz => hsm z (List.mem_reverse.1 hz)
    · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      have hzb := hb z hz
      have hzn := fun up' => ne_pieceMark_of_mem_marks hd (mem_marks_of_mem_words hu hz) up' le_rfl
      unfold slidMark pair at hy
      rw [legMark_eq] at hy
      split_ifs at hy with h1 h2 h3
      · cases hy
      · rw [h2] at hzb
        rcases List.mem_pair.1 hy with rfl | rfl
        · rw [hc₁, hzb]
        · rw [hB₃, hzb]
      · rw [h2] at hzb
        rcases List.mem_pair.1 hy with rfl | rfl
        · rw [hB₃, hzb]
        · rw [hc₁, hzb]
      · rw [List.mem_singleton.1 hy, hB₄ z hzn h1, hzb]
  · simp [slideSigns, h.chords]
  · intro k hk
    have hk' : k < d.chords.length + 1 := by simpa [slideSigns] using hk
    have hsymm : ∀ F : Mark → Bool, (F (Mark.over k) != F (Mark.under k)) =
        (F (pieceMark up k) != F (pieceMark (!up) k)) := fun F => by
      cases up
      · change _ = (F (Mark.under k) != F (Mark.over k))
        cases F (Mark.over k) <;> cases F (Mark.under k) <;> rfl
      · rfl
    have key : ∀ s b p q r t : Bool, ((s != (b != p)) == ((q != p) != (r != t))) =
        ((s == (q != r)) != (b != t)) := by decide
    rw [getD_slideSigns hc' _ _ _ hk', getD_slideSigns (h.chords ▸ hc') _ _ _ (h.chords ▸ hk'),
      h.chords, hsymm B', hse]
    simp only [h.isSome_strandFrom hd hv', key]
    by_cases h1 : k = d.chords.length
    · rw [if_pos h1, if_pos h1, h1, hB₁, hB₃]
    by_cases h2 : k = c
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, h2, hB₂, hc₁]
    · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, hB₄ _ (by simp [pieceMark_eq_iff, h1])
        (by simp [pieceMark_eq_iff, h2]), hB₄ _ (by simp [pieceMark_eq_iff, h1])
        (by simp [pieceMark_eq_iff, h2]),
        ← hsymm B]
      exact h.sgn_eq k (by omega)
  · intro t ht
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 ht
    exact hne t₁ ht₁
  · intro t ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.1 ht₂
    split_ifs <;> exact hne t₁ ht₁

/-- **Reversing edges and closed components respects the moves**: when two diagrams differ by a
move, so do the diagrams with the same pieces reversed. -/
theorem move (h : Reverses α β B d e) (h' : Reverses α β B' d' e') (hv : e'.vertices = e.vertices)
    (he : IsDiagram e) (he' : IsDiagram e') (hm : Move d d') : Move e e' := by
  obtain ⟨hd, hd', hm⟩ := hm
  refine ⟨he, he', ?_⟩
  have key : ∀ R : Diagram Bool → Diagram Bool → Prop,
      (∃ B'' e'', Reverses α β B'' d' e'' ∧ e''.vertices = e.vertices ∧ R e e'') → R e e' := by
    rintro R ⟨B'', e'', h'', hv'', hR⟩
    rwa [← h''.eq_of_vertices_eq hd'.1 h' (hv''.trans hv.symm)]
  rcases hm with hm | hm | hm | hm | hm | hm
  · exact Or.inl (h.relisted h' hd.1 hv hm)
  · exact Or.inr (Or.inl (key _ (h.exists_renumber hm)))
  · exact Or.inr (Or.inr (Or.inl (key _ (h.exists_moveR1s hm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (key _ (h.exists_moveR2 hd.1 he.1 hm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key _ (h.exists_moveR3 hd.1 hm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (key _ (h.exists_slide hd.1 hm))))))

end Reverses

/-! ### The orientation switches -/

variable {d d' : Diagram Bool}

/-- The signs of the crossings after one edge has been reversed. -/
theorem getD_flips (l : List Bool) (w : List Mark) {c : ℕ} (hc : c < l.length) :
    (l.zipIdx.map fun a =>
      if Mark.over a.2 ∈ w ↔ Mark.under a.2 ∈ w then a.1 else !a.1).getD c true =
      (l.getD c true != (decide (Mark.over c ∈ w) != decide (Mark.under c ∈ w))) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getD_eq_getElem _ _ hc]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases h1 : Mark.over c ∈ w <;> by_cases h2 : Mark.under c ∈ w <;> simp [h1, h2]

/-- A plane diagram has every mark once. -/
theorem IsDiagram.nodup_marks (hd : IsDiagram d) : d.marks.Nodup := by
  have h : ∀ x ∈ d.marks, x ≠ Mark.wen := fun x hx hw => hd.2.2.1 (hw ▸ hx)
  have := hd.1.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  rwa [List.filter_eq_self.2 fun x hx => decide_eq_true (h x hx)] at this

/-- The orientation switch of an edge reverses this edge. -/
theorem reverses_switch (hd : IsDiagram d) {ε : End} {s : Strand} (hs : d.strandAt ε = some s) :
    Reverses (fun x => decide (x = s.1 ∨ x = s.2.2)) (fun _ => false)
      (fun x => decide (x ∈ s.2.1)) d (switch ε d) := by
  have hm : s ∈ d.strands := List.mem_of_find?_eq_some hs
  have hnd := hd.nodup_marks
  unfold marks words at hnd
  rw [List.nodup_flatten, List.pairwise_append, List.pairwise_map] at hnd
  obtain ⟨-, hnd₁, -, hnd₂⟩ := hnd
  have h1 : ∀ t ∈ d.strands, t ≠ s → t.1 ≠ s.1 ∧ t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.1 ∧ t.2.2 ≠ s.2.2 :=
    fun t ht hne => ⟨fun h => hne (eq_of_at hd.1.1 ht hm (Or.inl h) (Or.inl rfl)),
      fun h => hne (eq_of_at hd.1.1 ht hm (Or.inl h) (Or.inr rfl)),
      fun h => hne (eq_of_at hd.1.1 ht hm (Or.inr h) (Or.inl rfl)),
      fun h => hne (eq_of_at hd.1.1 ht hm (Or.inr h) (Or.inr rfl))⟩
  have e : switch ε d = (d.switch not ε).setVertices (flipAt s.2.2 (flipAt s.1 d.vertices)) := by
    unfold switch switchWith
    rw [hs]
  have e' : d.switch not ε = (d.setStrands
      (d.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t)).setChords
      (d.chords.zipIdx.map fun a =>
        if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else !a.1) := by
    unfold Diagram.switch
    rw [hs]
  rw [e, e']
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ChordRel.length_flipAt]
  · refine List.map_congr_left fun t ht => ?_
    by_cases h : t = s
    · simp [h, revStrand]
    · simp [h, h1 t ht h]
  · exact List.ext_getElem (by simp) (by simp)
  · simp
  · exact fun c hc => getD_flips _ _ hc
  · intro t ht
    by_cases h : t = s
    · simp [h]
    · have : Std.Symm fun a b : Strand => a.2.1.Disjoint b.2.1 := ⟨fun _ _ h => h.symm⟩
      have hdis := hnd₁.forall ht hm h
      simp [h1 t ht h]
      exact fun x hx hx' => hdis hx hx'
  · intro k w hk x hx
    have := hnd₂ s.2.1 (List.mem_map_of_mem hm) w (List.mem_of_getElem? hk)
    simpa using fun h => this h hx

/-- The orientation switch of a closed component reverses this component. -/
theorem reverses_switchLoop (hd : IsDiagram d) {k : ℕ} {w : List Mark} (hk : d.loops[k]? = some w) :
    Reverses (fun _ => false) (fun i => decide (i = k)) (fun x => decide (x ∈ w)) d
      (switchLoop not k d) := by
  have hnd := hd.nodup_marks
  unfold marks words at hnd
  rw [List.nodup_flatten, List.pairwise_append] at hnd
  obtain ⟨-, -, hnd₁, hnd₂⟩ := hnd
  unfold switchLoop
  rw [hk]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < d.loops.length := by simpa using hi
    by_cases h : i = k
    · subst h
      rw [List.getElem?_eq_getElem hi'] at hk
      simp [Option.some.inj hk]
    · simp [h, Ne.symm h]
  · simp
  · exact fun c hc => getD_flips _ _ hc
  · intro t ht
    refine ⟨rfl, fun x hx => ?_⟩
    have := hnd₂ t.2.1 (List.mem_map_of_mem ht) w (List.mem_of_getElem? hk)
    simpa using fun h => this hx h
  · intro i u hi x hx
    by_cases h : i = k
    · subst h
      rw [hi] at hk
      simp [← Option.some.inj hk, hx]
    · obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hk
      have : (d.loops[i]).Disjoint d.loops[k] := by
        rcases Nat.lt_or_gt_of_ne h with h | h
        · exact List.pairwise_iff_getElem.1 hnd₁ i k hi' hk' h
        · exact (List.pairwise_iff_getElem.1 hnd₁ k i hk' hi' h).symm
      simpa [h] using fun h => this hx h

/-- A move keeps the vertices, the ends of the edges and the number of closed components. -/
theorem Move.shape (h : Move d d') : d'.vertices = d.vertices ∧
    (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2)) ∧
    d'.loops.length = d.loops.length := by
  have hins : ∀ (ε : End) (x : Mark) (D : Diagram Bool),
      ((insertAt ε x D).strands.map fun s => (s.1, s.2.2)) =
        D.strands.map fun s => (s.1, s.2.2) := fun ε x D => by
    unfold insertAt setStrands
    rw [strands_mk, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  have hre : ∀ (φ : List Mark → List Mark) (l : List Bool) (D : Diagram Bool),
      ((D.reword φ l).strands.map fun s => (s.1, s.2.2)) = D.strands.map fun s => (s.1, s.2.2) :=
    fun φ l D => by rw [strands_reword, List.map_map]; rfl
  have hsw : ∀ (x y : Mark) (D : Diagram Bool),
      ((D.swapMarks x y).strands.map fun s => (s.1, s.2.2)) =
        D.strands.map fun s => (s.1, s.2.2) := fun x y D => hre _ D.chords D
  obtain ⟨hd, -, h | h | h | h | h | h⟩ := h
  · have hl := congrArg List.length ((ChordRel.relisted_iff d d').1 h).2.2.2.2.2
    exact ⟨h.2.1, h.2.2.2.2.1.map _, by simpa using hl⟩
  · obtain ⟨a, -, b, -, rfl⟩ := h
    exact ⟨rfl, List.Perm.of_eq (hre _ [] d), List.length_map _⟩
  · obtain ⟨c, -, -, rfl⟩ := h
    exact ⟨rfl, List.Perm.of_eq (hsw _ _ d), List.length_map _⟩
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    rw [removeChords_eq_kept hd.1]
    exact ⟨rfl, List.Perm.of_eq (hre _ _ d), List.length_map _⟩
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, List.Perm.of_eq (by rw [hsw, hsw, hsw]), by simp [Diagram.swapMarks, mapMarks]⟩
  · obtain ⟨up, v, -, l, c, -, -, rfl⟩ := h
    rw [slide_eq]
    exact ⟨rfl, List.Perm.of_eq (by rw [hins, hins, hre]), List.length_map _⟩

/-- A move keeps the tangle ends. -/
theorem Move.ends_eq (h : Move d d') : d'.ends = d.ends := by
  obtain ⟨-, -, h | h | h | h | h | h⟩ := h
  · exact h.1
  · obtain ⟨a, -, b, -, rfl⟩ := h
    rfl
  · obtain ⟨c, -, -, rfl⟩ := h
    rfl
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    rfl
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    rfl
  · obtain ⟨up, v, -, l, c, -, -, rfl⟩ := h
    rfl

/-- A move keeps the ends of the edge at a given end. -/
theorem Move.map_strandAt (h : Move d d') (ε : End) :
    (d'.strandAt ε).map (fun t => (t.1, t.2.2)) = (d.strandAt ε).map fun t => (t.1, t.2.2) := by
  have key : ∀ d : Diagram Bool, (d.strandAt ε).map (fun t => (t.1, t.2.2)) =
      (d.strands.map fun t => (t.1, t.2.2)).find? fun p => decide (p.1 = ε ∨ p.2 = ε) := fun d => by
    rw [List.find?_map]
    rfl
  rw [key, key]
  refine (find?_eq_of_perm h.shape.2.1.symm fun a ha b hb pa pb => ?_).symm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
  rw [eq_of_at h.1.1.1 ht hu (of_decide_eq_true pa) (of_decide_eq_true pb)]

/-- A move keeps the directions of the edges. -/
theorem Move.isOut_eq (h : Move d d') (ε : End) : d'.isOut ε = d.isOut ε := by
  rw [Bool.eq_iff_iff, isOut_iff, isOut_iff]
  have := (h.shape.2.1.map Prod.snd).mem_iff (a := ε)
  rwa [List.map_map, List.map_map] at this

/-- A move of a diagram, made after an orientation switch of an edge. -/
theorem Move.switch (h : Move d d') (ε : End) (he : IsDiagram (switch ε d))
    (he' : IsDiagram (SKTG.switch ε d')) : Move (SKTG.switch ε d) (SKTG.switch ε d') := by
  have hs := h.map_strandAt ε
  cases hε : d.strandAt ε with
  | none =>
    have hε' : d'.strandAt ε = none := by simpa [hε] using hs
    unfold SKTG.switch switchWith
    rwa [hε, hε']
  | some s =>
    obtain ⟨t, hε', e⟩ : ∃ t, d'.strandAt ε = some t ∧ t.1 = s.1 ∧ t.2.2 = s.2.2 := by
      simpa [hε] using hs
    have h' := reverses_switch h.2.1 hε'
    rw [e.1, e.2] at h'
    refine (reverses_switch h.1 hε).move h' ?_ he he' h
    unfold SKTG.switch switchWith
    rw [hε, hε']
    change flipAt t.2.2 (flipAt t.1 d'.vertices) = flipAt s.2.2 (flipAt s.1 d.vertices)
    rw [e.1, e.2, h.shape.1]

/-- A move of a diagram, made after an orientation switch of a closed component. -/
theorem Move.switchLoop (h : Move d d') (k : ℕ) (he : IsDiagram (switchLoop not k d))
    (he' : IsDiagram (SKTG.switchLoop not k d')) :
    Move (SKTG.switchLoop not k d) (SKTG.switchLoop not k d') := by
  obtain ⟨hv, -, hl⟩ := h.shape
  by_cases hk : k < d.loops.length
  · refine (reverses_switchLoop h.1 (List.getElem?_eq_getElem hk)).move
      (reverses_switchLoop h.2.1 (List.getElem?_eq_getElem (hl ▸ hk))) ?_ he he' h
    unfold SKTG.switchLoop
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (hl ▸ hk)]
    exact hv
  · unfold SKTG.switchLoop
    rwa [List.getElem?_eq_none (not_lt.1 hk), List.getElem?_eq_none (hl ▸ not_lt.1 hk)]

end WFoamB.SKTG
