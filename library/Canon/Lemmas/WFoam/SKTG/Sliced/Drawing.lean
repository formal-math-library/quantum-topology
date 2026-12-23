import Canon.Lemmas.WFoam.SKTG.Sliced.Around
import Canon.Lemmas.WFoam.SKTG.Sliced.Draw

/-!
# Every plane diagram is drawn by a sliced diagram

## Main results

* `WFoamB.SKTG.Sliced.exists_draws`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {e : Port → TangleEnd I} {s : ℕ → Bool}

/-- The marks of the places `w` have their colours in the sliced diagram `N`. -/
def Coloured (e : Port → TangleEnd I) (w : List Port) (N : List (SimpleTangle I ℕ × ℕ)) : Prop :=
  ∀ x, .inl (x, true) ∈ w → (x, (e (.inl (x, true))).1) ∈ N.flatMap coloured

theorem drawable_vertex {v : ℕ} (hv : bot v = (aroundVertex v).map e) :
    Drawable bot e s [] [] (Coloured e (aroundVertex v)) (aroundVertex v) := by
  intro k _
  refine ⟨[(([], .node v, []), k)], ⟨?_, fun L hL => ⟨[], ?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.node, hv]
  · simp [minima, Piece.node]
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 (show L.length = 3 by
      simpa [aroundVertex] using congrArg List.length hL)
    exact .perm (.of_eq (by simp [pieces, ending, aroundVertex, Piece.node]))
  · simp
  · simp
  · simp [minima, Piece.node]
  · simp [signs, Piece.node]
  · exact ⟨[], _, [], [], [], fun x hx => by simp [aroundVertex] at hx, by simp; rfl⟩

theorem drawable_crossing {c : ℕ} (he : ∀ x ∈ [Mark.over c, Mark.under c],
    e (.inl (x, true)) = (e (.inl (x, false))).flip ∧ (e (.inl (x, false))).2 = true) :
    Drawable bot e s [c] [] (Coloured e (aroundCrossing (s c) c)) (aroundCrossing (s c) c) := by
  intro k hk
  have hk := hk c List.mem_cons_self
  generalize ho : s c = o
  have he' : ∀ x ∈ [Mark.over c, Mark.under c], ∃ i, e (.inl (x, false)) = (i, true) ∧
      e (.inl (x, true)) = (i, false) := fun x hx =>
    ⟨_, Prod.ext rfl (he x hx).2,
      (he x hx).1.trans (Prod.ext rfl (by simp [TangleEnd.flip, he x hx]))⟩
  obtain ⟨a, ha, ha'⟩ := he' (pieceMark o c) (by cases o <;> simp [pieceMark])
  obtain ⟨b, hb, hb'⟩ := he' (pieceMark (!o) c) (by cases o <;> simp [pieceMark])
  refine ⟨[(([(a, false)], .cross (b, false) (a, true) (!o), [(b, true)]), c),
    (([], .cap (a, true), [(b, false), (b, true)]), k), (([], .cap (b, true), []), k + 1)],
    ⟨?_, fun L hL => ⟨[], ?_, .perm ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, Piece.cap,
      aroundCrossing, ha, hb, ha', hb', TangleEnd.flip]
  · simp [minima, Piece.cross, Piece.cap]
  · simp only [aroundCrossing, List.map_cons, ha, hb, ha', hb', List.map_nil] at hL
    obtain ⟨⟨f₀, _⟩, ⟨f₁, _⟩, ⟨f₂, _⟩, ⟨f₃, _⟩, rfl⟩ := List.length_eq_four.1
      (show L.length = 4 by simpa using congrArg List.length hL)
    simp only [List.map_cons, List.cons.injEq] at hL
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hL
    simp [pieces, ending, next, feet, Piece.cross, Piece.cap, piece, aroundCrossing]
    exact (List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)
  · simp
    omega
  · simp
  · simp [minima, Piece.cross, Piece.cap]
  · simp [signs, Piece.cross, Piece.cap, ho]
  · refine ⟨[], _, [], [], [], fun x hx => ?_, by simp; rfl⟩
    obtain rfl | rfl : x = pieceMark o c ∨ x = pieceMark (!o) c := by
      simpa [aroundCrossing] using hx
    · simp [coloured, Piece.cross, Piece.cap, ha']
    · simp [coloured, Piece.cross, Piece.cap, hb']

variable {d : Diagram Bool}

/-- `e` gives every place of the diagram `d` a colour, which is that of its edge or closed
component, and the direction of the strand that runs up to it. -/
structure Labels (e : Port → TangleEnd I) (d : Diagram Bool) : Prop where
  link : ∀ l ∈ links d, (e l.2).2 = true ∧ e l.1 = (e l.2).flip
  mark : ∀ x ∈ d.marks, e (.inl (x, true)) = (e (.inl (x, false))).flip

/-- The pieces are the edges of the graph. -/
theorem Labels.edges_places (he : Labels e d) (h : IsPlain d) {L : List (Port × Port)}
    (hL : L ⊆ links d) : edges (across d) e (places L) = L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨hl, hL⟩ := List.cons_subset.1 hL
    obtain ⟨h₁, h₂⟩ := he.link l hl
    rw [places, List.flatMap_cons, edges_append, ← places, ih hL]
    simp [edges, h₁, h₂, TangleEnd.flip, (across_of_mem_links h.valid h.wen hl).2.1]

/-- The numbers of the crossings at the places `w`. -/
def own : List Port → List ℕ
  | .inl (x, _) :: _ => x.chord.toList
  | _ => []

theorem flatMap_own (d : Diagram Bool) : (around d).flatMap own = List.range d.chords.length := by
  have h₁ : ∀ s c, own (aroundCrossing s c) = [c] := fun s c => by cases s <;> rfl
  have h₂ : ∀ v, own (aroundVertex v) = [] := fun v => rfl
  simp [around, List.flatMap_map, h₁, h₂]

theorem minima_sublist {W : List (SimpleTangle I ℕ × ℕ)} :
    (minima W).Sublist (W.map Prod.snd) := by
  induction W with
  | nil => exact .refl _
  | cons l W ih =>
    obtain ⟨⟨p, v | a | a | a, q⟩, j⟩ := l
    exacts [ih.cons _, ih.cons _, ih.cons_cons _, ih.cons _]

theorem zipWith_eq_finish (L : List Foot) (n : ℕ) :
    List.zipWith piece L ((List.range' n L.length).map fun i => .inr (.tangle i)) = finish n L := by
  induction L generalizing n with
  | nil => rfl
  | cons a L ih => simp [finish, List.range'_succ, ih]

/-- The sliced diagram `W` with the marked Gauss diagram `D` draws `d`. Closed components without
marks may be missing. -/
structure Sketches (bot : ℕ → List (TangleEnd I)) (t : List (TangleEnd I)) (c : List I)
    (d : Diagram Bool) (W : List (SimpleTangle I ℕ × ℕ)) (D : Diagram Bool) : Prop where
  path : IsPath TangleEnd.flip bot (fun _ => []) [] (W.map Prod.fst) t
  nodup : (W.map Prod.snd).Nodup
  signed : ∀ a ∈ signs W, sgn d a.1 = a.2
  without_eq : without (minima W) D = d
  links : (links D).Perm (pieces [] W ++ finish 0 (row [] W))
  loops : List.Forall₂ (fun w i => w = [] ∨ ∃ x ∈ w, (x, i) ∈ W.flatMap coloured) D.loops c

variable {t : List (TangleEnd I)} {c : List I} {W : List (SimpleTangle I ℕ × ℕ)} {D : Diagram Bool}

/-- A plane diagram is drawn by a sliced diagram, in which some crossings and vertices `A` are drawn
together, and closed components without marks may be missing. -/
theorem exists_sketches (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    {A C : List (List Port)} {u : List Port} {inner : List (Port × Port)}
    {Q : List (SimpleTangle I ℕ × ℕ) → Prop} (hA : (around d).Perm (A ++ C))
    (hu : A.flatten.Perm (u ++ places inner)) (hi : inner ⊆ links d)
    (hf : Flat (across d) (tangleEnds d :: u :: C))
    (hd : Drawable bot e (sgn d) (A.flatMap own) inner Q u)
    (hQ : ∀ N, Q N → ∀ j ∈ A.flatMap own, ∀ x ∈ [Mark.over j, Mark.under j],
      (x, (e (.inl (x, true))).1) ∈ N.flatMap coloured) :
    ∃ W D, Sketches bot ((tangleEnds d).map e) c d W D ∧ Contains Q W := by
  have hp := h.isPlain
  have hP : (tangleEnds d ++ (u :: C).flatten ++ places inner).Perm (ports d) := by
    refine List.Perm.trans ?_ hp.places_perm
    rw [List.append_assoc, List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left _ (.trans ?_ (hA.flatten.symm))
    rw [List.flatten_append]
    refine .trans ?_ (hu.symm.append_right _)
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  have hn := hP.nodup_iff.2 (nodup_ports d)
  have hm : ∀ x ∈ tangleEnds d ++ (u :: C).flatten, x ∈ ports d := fun x hx =>
    hP.subset (List.mem_append_left _ hx)
  have hσ : ∀ x ∈ tangleEnds d ++ (u :: C).flatten, across d x ∈ tangleEnds d ++ (u :: C).flatten ∧
      across d (across d x) = x ∧ across d x ≠ x := fun x hx => by
    obtain ⟨h₁, h₂, h₃⟩ := hp.across_mem (hm x hx)
    refine ⟨(List.mem_append.1 (hP.symm.subset h₁)).resolve_right fun h₄ => ?_, h₂, h₃⟩
    obtain ⟨l, hl, h₄⟩ := mem_places.1 h₄
    obtain ⟨h₅, h₆, -⟩ := across_of_mem_links hp.valid hp.wen (hi hl)
    refine (List.nodup_append.1 hn).2.2 x hx x (mem_places.2 ⟨l, hl, ?_⟩) rfl
    rcases h₄ with h₄ | h₄
    · exact .inr (by rw [← h₂, h₄, h₅])
    · exact .inl (by rw [← h₂, h₄, h₆])
  have hC : ∀ w ∈ C, w ∈ around d := fun w hw => hA.symm.subset (List.mem_append_right _ hw)
  have huC : u ∉ C := fun h₀ => by
    have h₁ : u ≠ [] := fun e => by
      have h₂ := hC u h₀
      simp [e, around, aroundCrossing, aroundVertex] at h₂
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h₁
    exact List.disjoint_of_nodup_append hn.of_append_left.of_append_right hx
      (List.mem_flatten_of_mem h₀ hx)
  have hne : ∀ w ∈ C, w ≠ u := fun w hw e => huC (e ▸ hw)
  have hown : ((u :: C).flatMap fun w => if w = u then A.flatMap own else own w).Perm
      (List.range d.chords.length) := by
    rw [List.flatMap_cons, if_pos rfl, ← flatMap_own, List.flatMap_congr fun w hw =>
      if_neg (hne w hw), ← List.flatMap_append]
    exact hA.symm.flatMap_right _
  have hw : ∀ w ∈ u :: C, (∀ j ∈ if w = u then A.flatMap own else own w, j < d.chords.length) ∧
      Drawable bot e (sgn d) (if w = u then A.flatMap own else own w) (if w = u then inner else [])
        (if w = u then Q else Coloured e w) w := fun w hw => by
    refine ⟨fun j hj => List.mem_range.1 (hown.subset (List.mem_flatMap.2 ⟨w, hw, hj⟩)), ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · simpa only [if_pos] using hd
    · simp only [if_neg (hne w hw)]
      rcases List.mem_append.1 (hC w hw) with hw | hw
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
        have hc := List.mem_range.1 hc
        rw [show own (aroundCrossing (sgn d c) c) = [c] by cases sgn d c <;> rfl]
        refine drawable_crossing fun x hx => ?_
        have hx' : x ∈ d.marks ∧ .inl (x, false) ∈ ports d := by
          rcases List.mem_pair.1 hx with rfl | rfl
          · exact ⟨(hp.valid.mem_marks hc).1,
              (mem_ports_iff_exists hp.caps).2 (.inl ⟨c, hc, false, .inl rfl⟩)⟩
          · exact ⟨(hp.valid.mem_marks hc).2,
              (mem_ports_iff_exists hp.caps).2 (.inl ⟨c, hc, false, .inr rfl⟩)⟩
        obtain ⟨l, hl, e' | e'⟩ := exists_mem_links hp.valid hp.wen hx'.2
        · rcases exists_of_mem_links hl with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
            cases e'.trans h
        · exact ⟨he.mark x hx'.1, e' ▸ (he.link l hl).1⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
        exact drawable_vertex (hbot v)
  obtain ⟨W, hW⟩ := hf.exists_shows (bot := bot) (e := e) (s := sgn d) (n := d.chords.length)
    (own := fun w => if w = u then A.flatMap own else own w)
    (inner := fun w => if w = u then inner else [])
    (Q := fun w => if w = u then Q else Coloured e w) (fun v => by simp [hbot, aroundVertex])
    hσ hn.of_append_left (fun x hx => ⟨(hσ x hx).2.1, by
      obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hp.valid hp.wen (hm x hx)
      · rw [(across_of_mem_links hp.valid hp.wen hl).1, (he.link l hl).2, TangleEnd.flip_flip]
      · rw [(across_of_mem_links hp.valid hp.wen hl).2.1, (he.link l hl).2]⟩)
      (hown.nodup_iff.2 List.nodup_range) hw
  obtain ⟨ms, h₁, h₂⟩ := hW.refines
  have hn' : ∀ x ∈ d.marks, ∃ c < d.chords.length, x = .over c ∨ x = .under c := fun x hx => by
    rcases mark_cases hx with ⟨c, hc, h⟩ | rfl
    · exact ⟨c, (numbers_self hp.valid).lt hc, h⟩
    · exact absurd hx hp.wen
  have hL : (links d).Perm (edges (across d) e (tangleEnds d ++ (u :: C).flatten) ++
      (u :: C).flatMap fun w => if w = u then inner else []) := by
    rw [List.flatMap_cons, if_pos rfl, List.flatMap_eq_nil_iff.2 fun w hw =>
      if_neg (hne w hw), List.append_nil, ← he.edges_places hp hi, ← edges_append]
    refine .trans ?_ (edges_perm hP.symm)
    refine .trans ?_ (edges_perm (links_places_perm_ports hp.valid hp.wen))
    exact .of_eq (he.edges_places hp (List.Subset.refl _)).symm
  have hms : ∀ j ∈ ms, j ∉ names d := fun j hj hj' =>
    absurd ((numbers_self hp.valid).lt hj') (Nat.not_lt.2 (hW.numbered.le j (h₁.subset hj)))
  obtain ⟨D, hD, h₃, -, hl⟩ := h₂.exists_diagram hL
    (h₁.nodup_iff.2 (minima_sublist.nodup hW.numbered.nodup)) hms
  have hcW : ∀ {Q : List (SimpleTangle I ℕ × ℕ) → Prop}, Contains Q W →
      ∃ N, Q N ∧ N.flatMap coloured ⊆ W.flatMap coloured := fun ⟨B, N, C, p, q, hN, e⟩ => by
    refine ⟨N, hN, ?_⟩
    rw [e, List.flatMap_append, List.flatMap_append, coloured_whisk]
    exact fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)
  have hcol : ∀ x ∈ d.marks, (x, (e (.inl (x, true))).1) ∈ W.flatMap coloured := fun x hx => by
    obtain ⟨c, hc, hx'⟩ := hn' x hx
    have hw' : aroundCrossing (sgn d c) c ∈ A ++ C :=
      hA.subset (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hc)))
    have hc' : c ∈ own (aroundCrossing (sgn d c) c) := by
      cases sgn d c <;> exact List.mem_singleton.2 rfl
    rcases List.mem_append.1 hw' with hw' | hw'
    · obtain ⟨N, hN, h₄⟩ := hcW (by simpa using hW.contains u List.mem_cons_self)
      exact h₄ (hQ N hN c (List.mem_flatMap.2 ⟨_, hw', hc'⟩) x (by simpa using hx'))
    · have h₅ := hW.contains _ (List.mem_cons_of_mem _ hw')
      rw [if_neg (hne _ hw')] at h₅
      obtain ⟨N, hN, h₄⟩ := hcW h₅
      exact h₄ (hN x (by
        rcases hx' with rfl | rfl <;> cases sgn d c <;> simp [aroundCrossing, pieceMark]))
  refine ⟨W, D, ⟨hW.path, hW.numbered.nodup, hW.signed, ?_, ?_, ?_⟩,
    by simpa using hW.contains u List.mem_cons_self⟩
  · rw [← hD, without, without]
    simp only [h₁.mem_iff]
  · have h₄ := congrArg List.length
      (fits_of_isPath (fun v => by simp [hbot, aroundVertex]) (fun _ => rfl) hW.path (L := [])
        rfl).2
    rw [← zipWith_eq_finish, show (row [] W).length = d.ends by simpa [tangleEnds] using h₄,
      ← List.range_eq_range']
    exact h₃
  · have hc' := hc
    rw [← hD, without, loops_reword, List.forall₂_map_left_iff] at hc'
    refine ((List.forall₂_and_left _ _).2 ⟨hl, hc'⟩).imp fun w i hw =>
      hw.1.imp_right fun ⟨x, hx, hx'⟩ => ⟨x, hx, ?_⟩
    have h₄ := hx'
    rw [← hD, marks_without] at h₄
    rw [← hw.2 x (List.mem_filter.2 ⟨hx, (List.mem_filter.1 h₄).2⟩)]
    exact hcol x hx'

theorem exists_of_forall₂_append_cons {α β : Type*} {R : α → β → Prop} {A B : List α} {a : α}
    {l : List β} (h : List.Forall₂ R (A ++ a :: B) l) :
    ∃ A' b B', l = A' ++ b :: B' ∧ List.Forall₂ R A A' ∧ List.Forall₂ R B B' := by
  induction A generalizing l with
  | nil =>
    obtain ⟨b, B', -, hB, rfl⟩ := List.forall₂_cons_left_iff.1 h
    exact ⟨[], b, B', rfl, .nil, hB⟩
  | cons x A ih =>
    obtain ⟨y, l, hxy, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
    obtain ⟨A', b, B', rfl, hA, hB⟩ := ih h'
    exact ⟨y :: A', b, B', rfl, .cons hxy hA, hB⟩

/-- A closed component without marks is drawn as a circle. -/
theorem Sketches.exists_circle (h : Sketches bot t c d W D) {A B : List (List Mark)}
    (hD : D.loops = A ++ [] :: B) {Q : List (SimpleTangle I ℕ × ℕ) → Prop} (hQ : Contains Q W) :
    ∃ W' j, Sketches bot t c d W' (D.setLoops (A ++ [.over j] :: B)) ∧ Contains Q W' := by
  obtain ⟨j, -, hj⟩ := exists_lt 0 (W.map Prod.snd ++ D.marks.filterMap Mark.chord)
  rw [List.forall_mem_append] at hj
  have hl := h.loops
  rw [hD] at hl
  obtain ⟨cA, i, cB, rfl, hA, hB⟩ := exists_of_forall₂_append_cons hl
  have hrow : row [] (W ++ [(([], .cup (i, true), t), j), (([], .cap (i, false), t), j + 1)]) =
      row [] W := by
    rw [row_append]
    rfl
  have hpieces :
      pieces [] (W ++ [(([], .cup (i, true), t), j), (([], .cap (i, false), t), j + 1)]) =
      pieces [] W ++ [(.inl (.over j, true), .inl (.over j, false))] := by
    rw [pieces_append]
    rcases row [] W with - | ⟨a, - | ⟨b, L⟩⟩ <;> rfl
  have hchord : ∀ w ∈ D.words, ∀ x ∈ w, x.chord ≠ some j := fun w hw x hx e =>
    (hj.2 j (List.mem_filterMap.2 ⟨x, mem_marks_of_mem_words hw hx, e⟩)).false
  have hfilter : ∀ w ∈ D.words,
      (w.filter fun x => decide (∀ c ∈ minima W ++ [j], x.chord ≠ some c)) =
        w.filter fun x => decide (∀ c ∈ minima W, x.chord ≠ some c) := fun w hw =>
    List.filter_congr fun x hx => by simp [or_imp, forall_and, hchord w hw x hx]
  refine ⟨W ++ [(([], .cup (i, true), t), j), (([], .cap (i, false), t), j + 1)], j,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by simpa using hQ.append [] _ [] []⟩
  · rw [List.map_append]
    refine SlicedTangle.isPath_append h.path ?_
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap, TangleEnd.flip]
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb e => ?_⟩
    have := hj.1 a ha
    simp at hb
    omega
  · rw [signs_append, List.forall_mem_append]
    exact ⟨h.signed, by simp [signs, Piece.cup, Piece.cap]⟩
  · rw [← h.without_eq, minima_append]
    show without (minima W ++ [j]) _ = _
    unfold without reword
    simp only [setLoops, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    have hA' : ∀ w ∈ A ++ B, w ∈ D.words := fun w hw => List.mem_append_right _ (by
      rw [hD]
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      tauto)
    rw [List.forall_mem_append] at hA'
    congr 1
    · exact List.map_congr_left fun s hs => by
        rw [hfilter _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
    · rw [hD, List.map_append, List.map_append, List.map_cons, List.map_cons,
        List.map_congr_left fun w hw => hfilter w (hA'.1 w hw),
        List.map_congr_left fun w hw => hfilter w (hA'.2 w hw),
        List.filter_singleton, decide_eq_false fun h => h j (by simp) rfl]
      rfl
  · rw [hpieces, hrow]
    have h₁ := h.links
    simp only [SKTG.links, setLoops, strands_mk, loops_mk, hD, List.flatMap_append,
      List.flatMap_cons, List.nil_append, ← List.append_assoc] at h₁ ⊢
    simp only [wordLinks, List.append_assoc, List.cons_append, List.nil_append] at h₁ ⊢
    rw [← List.append_assoc] at h₁ ⊢
    exact List.perm_middle.trans ((h₁.cons _).trans List.perm_middle.symm)
  · have hmono : ∀ w : List Mark, ∀ a, (∃ x ∈ w, (x, a) ∈ W.flatMap coloured) → ∃ x ∈ w, (x, a) ∈
        (W ++ [(([], Piece.cup (i, true), t), j), (([], Piece.cap (i, false), t), j + 1)]).flatMap
          coloured :=
      fun w a ⟨x, hx, h⟩ => ⟨x, hx, by
        rw [List.flatMap_append]
        exact List.mem_append_left _ h⟩
    refine List.rel_append (hA.imp fun w a => Or.imp_right (hmono w a)) (.cons (.inr ?_)
      (hB.imp fun w a => Or.imp_right (hmono w a)))
    exact ⟨_, List.mem_cons_self, by simp [coloured, Piece.cup]⟩

/-- Every plane diagram is drawn by a sliced diagram in which some crossings and vertices are drawn
together. -/
theorem exists_marked_contains (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    {A C : List (List Port)} {u : List Port} {inner : List (Port × Port)}
    {Q : List (SimpleTangle I ℕ × ℕ) → Prop} (hA : (around d).Perm (A ++ C))
    (hu : A.flatten.Perm (u ++ places inner)) (hi : inner ⊆ links d)
    (hf : Flat (across d) (tangleEnds d :: u :: C))
    (hd : Drawable bot e (sgn d) (A.flatMap own) inner Q u)
    (hQ : ∀ N, Q N → ∀ j ∈ A.flatMap own, ∀ x ∈ [Mark.over j, Mark.under j],
      (x, (e (.inl (x, true))).1) ∈ N.flatMap coloured) :
    ∃ W D, IsPath TangleEnd.flip bot (fun _ => []) [] (W.map Prod.fst) ((tangleEnds d).map e) ∧
      Marked d.ends d.vertices c [] (sgn d) W D ∧ without (minima W) D = d ∧ Contains Q W := by
  obtain ⟨W, D, h₁, h₂⟩ := exists_sketches h he hbot hc hA hu hi hf hd hQ
  suffices h₃ : ∀ n W D, Sketches bot ((tangleEnds d).map e) c d W D → Contains Q W →
      D.loops.count [] = n → ∃ W D, Sketches bot ((tangleEnds d).map e) c d W D ∧ Contains Q W ∧
        [] ∉ D.loops by
    obtain ⟨W, D, h₄, h₅, h₆⟩ := h₃ _ W D h₁ h₂ rfl
    have h₇ := h₄.without_eq
    refine ⟨W, D, h₄.path, ⟨?_, ?_, ?_, h₄.links, ?_, h₄.nodup, h₄.signed⟩, h₇, h₅⟩
    · rw [← h₇]
      rfl
    · rw [← h₇]
      rfl
    · exact (congrArg caps h₇).trans h.isPlain.caps
    have h₈ : ∀ w ∈ D.loops, w ≠ [] := fun w hw e => h₆ (e ▸ hw)
    exact ((List.forall₂_and_left _ _).2 ⟨h₈, h₄.loops⟩).imp fun w i hw => hw.2.resolve_left hw.1
  intro n
  induction n with
  | zero => exact fun W D h₁ h₂ hn => ⟨W, D, h₁, h₂, List.count_eq_zero.1 hn⟩
  | succ n ih =>
    intro W D h₁ h₂ hn
    have h₃ : [] ∈ D.loops := List.count_pos_iff.1 (by omega)
    obtain ⟨A, B, hAB⟩ := List.append_of_mem h₃
    obtain ⟨W', j, h₄, h₅⟩ := h₁.exists_circle hAB h₂
    refine ih _ _ h₄ h₅ ?_
    rw [hAB] at hn
    simp only [setLoops, loops_mk, List.count_append, List.count_cons] at hn ⊢
    simp at hn ⊢
    omega

/-- **Every plane diagram is drawn by a sliced diagram**, whatever the colours. -/
theorem exists_draws (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c) :
    ∃ T : SlicedTangle bot (fun _ => []) [] ((tangleEnds d).map e), Draws d.vertices c T d := by
  have hd : Drawable bot e (sgn d) [] [] (fun _ => True) [] := fun k _ => ⟨[], ⟨rfl, fun L _ =>
    ⟨[], .refl _, .perm (by simp [pieces])⟩⟩, ⟨List.nodup_nil, by simp, by simp [minima]⟩,
      by simp [signs], [], [], [], [], [], trivial, rfl⟩
  obtain ⟨W, D, hW, h₁, h₂, -⟩ := exists_marked_contains h he hbot hc (A := []) (C := around d)
    (u := []) (.refl _) (.refl _)
    (List.nil_subset _) (h.flat.mono (by simp +contextual) (by simp +contextual)) hd (by simp)
  refine ⟨⟨W.map Prod.fst, hW⟩, W, sgn d, D, id, rfl, by simpa [tangleEnds] using h₁, ?_⟩
  rw [h₂]
  exact numbers_self h.isPlain.valid

end WFoamB.SKTG.Sliced
