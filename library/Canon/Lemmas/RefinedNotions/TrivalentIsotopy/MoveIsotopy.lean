import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnGauss
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussBigon
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussSlide
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.MoveWord
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.NumberedPicture
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.StemMove
import Canon.Lemmas.WFoam.UnwenMoves

/-!
# Reidemeister moves of plane diagrams are isotopies of their pictures

A plane diagram to which a Reidemeister move applies is drawn by a picture in which the crossings
and the vertex of the move follow each other. A local replacement leads to an isotopic picture,
whose Gauss diagram is the result of the move.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.HaveIsotopicPictures`: two plane diagrams are drawn by isotopic
  pictures.

## Main results

* `RefinedNotions.TrivalentIsotopy.StemMove.haveIsotopicPictures`: this holds for the two sides of a
  Reidemeister move.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {d d' : Diagram Bool} {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)}
  {row : List (Port × Bool)}

/-- A part of a sliced diagram is replaced by another one with the same ends. -/
theorem isPath_replace {B C M M' : List (SimpleTangle Label Vertex)}
    {p q s t x y : List (TangleEnd Label)} (hM : M ≠ [])
    (h₁ : IsPath TangleEnd.flip Vertex.bot Vertex.top x M y)
    (h₂ : IsPath TangleEnd.flip Vertex.bot Vertex.top x M' y)
    (h : IsPath TangleEnd.flip Vertex.bot Vertex.top s (B ++ M.map (Layer.whisker p q) ++ C) t) :
    IsPath TangleEnd.flip Vertex.bot Vertex.top s (B ++ M'.map (Layer.whisker p q) ++ C) t := by
  obtain ⟨r, h, hC⟩ := SlicedWord.isPath_append_iff.1 h
  obtain ⟨u, hB, h⟩ := SlicedWord.isPath_append_iff.1 h
  obtain rfl : u = p ++ x ++ q := by
    obtain - | ⟨l, M⟩ := M
    · exact absurd rfl hM
    · exact h.1.trans (by simp [Layer.dom, Layer.whisker, h₁.1])
  obtain ⟨z, rfl, h'⟩ := SlicedWord.exists_isPath_of_whisker h
  obtain rfl := SlicedWord.isPath_unique h₁ h'
  exact SlicedTangle.isPath_append (SlicedTangle.isPath_append hB
    (SlicedTangle.isPath_whisker p q h₂)) hC

/-- **A local replacement in a word that draws a plane diagram.** -/
theorem exists_change (h : IsDiagram d) (hl : (l : Multiset (ℕ ⊕ ℕ)) = nodes d)
    (hr : row.map Prod.fst = outer d) (hw : Draws d w l row)
    {M M' : List (SimpleTangle Label Vertex)} {t₀ : List (ℕ ⊕ ℕ)} (hK : Contains d M t₀ w l)
    {x y : List (TangleEnd Label)} (hM : M ≠ [])
    (h₁ : IsPath TangleEnd.flip Vertex.bot Vertex.top x M y)
    (h₂ : IsPath TangleEnd.flip Vertex.bot Vertex.top x M' y)
    (hR : IsotopyMove Vertex.bot Vertex.top M M' ∨ IsotopyMove Vertex.bot Vertex.top M' M) :
    ∃ t, IsEnds t ∧ ∃ w w' : Picture [] t, IsNumbered w ∧ IsNumbered w' ∧ w.Isotopic w' ∧
      (gauss w').loops.length = (gauss w).loops.length ∧
      ∃ (B C : List (SimpleTangle Label Vertex)) (p q : List (TangleEnd Label)) (f : ℕ → ℕ)
        (D : Diagram Bool), w.1 = B ++ M.map (Layer.whisker p q) ++ C ∧
        w'.1 = B ++ M'.map (Layer.whisker p q) ++ C ∧
        Numbers f (sgn (gauss w)) (gauss w) D ∧ Relisted D d ∧
        ∀ i c, (t₀.filterMap Sum.getLeft?)[i]? = some c →
          (crossed B).length + i < (gauss w).chords.length ∧ f ((crossed B).length + i) = c := by
  obtain ⟨B, C, p, q, l₁, l₂, R, e, rfl, hB⟩ := hK
  obtain ⟨D, hD, hDd⟩ := hw.numbers h hl hr
  have ht := isEnds_rowEnds h hr
  have hp := (hw.picture h).2
  have e' : (hw.picture h).1 = B ++ M.map (Layer.whisker p q) ++ C := e
  rw [e'] at hp
  obtain ⟨w', hw'⟩ : ∃ w' : Picture [] (rowEnds d row),
      w'.1 = B ++ M'.map (Layer.whisker p q) ++ C := ⟨⟨_, isPath_replace hM h₁ h₂ hp⟩, rfl⟩
  have hi : (hw.picture h).Isotopic w' := by
    rcases hR with hR | hR
    · exact .of_step ⟨B, C, M, M', p, q, hR, e', hw'⟩
    · exact .symm (.of_step ⟨B, C, M', M, p, q, hR, hw', e'⟩)
  have hn := hw.isNumbered h hl hr
  have hn' := hn.of_isotopic ht.2 hi
  refine ⟨_, ht, hw.picture h, w', hn, hn', hi,
    by rw [length_loops_gauss, length_loops_gauss, length_read_eq hi], B, C, p, q, _, D, e', hw',
    hD, hDd, fun i c hc => ?_⟩
  have hi := (List.getElem?_eq_some_iff.1 hc).1
  rw [hB.length_crossed]
  constructor
  · rw [length_chords_gauss]
    refine lt_of_lt_of_eq ?_ hw.length_crossed.symm
    simp only [List.filterMap_append, List.length_append]
    omega
  · rw [crossingAt, List.append_assoc, List.filterMap_append, List.filterMap_append,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, hc]
    rfl

/-- The plane diagrams `d` and `d'` are drawn by isotopic pictures. -/
def HaveIsotopicPictures (d d' : Diagram Bool) : Prop :=
  ∃ t, IsEnds t ∧ ∃ w w' : Picture [] t, IsNumbered w ∧ IsNumbered w' ∧
    IsRewritten (gauss w) d ∧ IsRewritten (gauss w') d' ∧ w.Isotopic w'

/-- A curl is moved to the other side of its strand. -/
theorem isRewritten_curl_or {t : List (TangleEnd Label)} {w w' : Picture [] t} (hn : IsNumbered w)
    (hn' : IsNumbered w') (hlen : (gauss w').loops.length = (gauss w).loops.length)
    {B C M M' : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}
    (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ M'.map (Layer.whisker p q) ++ C)
    (h : IsCurlExchange M M' ∨ IsCurlExchange M' M) :
    IsRewritten ((gauss w).swapMarks (Mark.over (crossed B).length) (Mark.under (crossed B).length))
      (gauss w') := by
  rcases h with ⟨x, o, rfl, rfl⟩ | ⟨x, o, rfl, rfl⟩
  · exact .single (.inl (relisted_curl hn hn' hlen e e'))
  · have h := relisted_mapMarks (relisted_curl hn' hn hlen.symm e' e)
      (swapFun (Mark.over (crossed B).length) (Mark.under (crossed B).length))
    rw [← swapMarks_eq, ← swapMarks_eq, swapMarks_swapMarks_self] at h
    exact .single (.inl (ChordRel.relisted_symm h))

/-- The first move. -/
theorem haveIsotopicPictures_moveR1s (h : IsDiagram d) (hm : MoveR1s d d') :
    HaveIsotopicPictures d d' := by
  obtain ⟨c, hc, hadj, rfl⟩ := hm
  obtain ⟨x, w, l, row, hK, hl, hr, hw⟩ := exists_draws_curl h (List.mem_range.1 hc) hadj
  have p₁ : IsPath TangleEnd.flip Vertex.bot Vertex.top [x] (rightCurl x (sgn d c)) [x] := by
    simp [rightCurl, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap,
      Piece.cross, TangleEnd.flip]
  have p₂ : IsPath TangleEnd.flip Vertex.bot Vertex.top [x] (leftCurl x (sgn d c)) [x] := by
    simp [leftCurl, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap,
      Piece.cross, TangleEnd.flip]
  have hx : IsCurlExchange (rightCurl x (sgn d c)) (leftCurl x (sgn d c)) := ⟨x, _, rfl, rfl⟩
  have key : ∀ {M M' : List (SimpleTangle Label Vertex)}, Contains d M [.inl c] w l → M ≠ [] →
      IsPath TangleEnd.flip Vertex.bot Vertex.top [x] M [x] →
      IsPath TangleEnd.flip Vertex.bot Vertex.top [x] M' [x] →
      (IsCurlExchange M M' ∨ IsCurlExchange M' M) →
      HaveIsotopicPictures d (d.swapMarks (Mark.over c) (Mark.under c)) := by
    intro M M' hK hM p₁ p₂ hx
    obtain ⟨t, ht, w, w', hn, hn', hi, hlen, B, C, p, q, f, D, e, e', hN, hD, hf⟩ :=
      exists_change h hl hr hw hK hM p₁ p₂ (hx.imp (fun h => .inl (.inr h)) fun h => .inl (.inr h))
    have hg := (hn.isDiagram ht.1).isPlain
    obtain ⟨hB, hc⟩ := hf 0 c rfl
    obtain ⟨h1, h2⟩ := hg.mem_marks hB
    obtain ⟨D', -, hN', hD'⟩ := exists_numbers_swapMarks h1 h2
      ⟨D, (h.relisted (ChordRel.relisted_symm hD)).isPlain, hN, hD⟩
    rw [← hc]
    exact ⟨t, ht, w, w', hn, hn', (isRewritten_of_numbers hg.valid hN).tail (.inl hD),
      (isRewritten_curl_or hn hn' hlen e e' hx).symm.trans
        ((isRewritten_of_numbers (hg.swapMarks h1 h2).valid hN').tail (.inl hD')), hi⟩
  rcases hK with hK | hK
  exacts [key hK (List.cons_ne_nil _ _) p₁ p₂ (.inl hx),
    key hK (List.cons_ne_nil _ _) p₂ p₁ (.inr hx)]

/-- The second move. -/
theorem haveIsotopicPictures_moveR2 (h : IsDiagram d) (hm : MoveR2 d d') :
    HaveIsotopicPictures d d' := by
  obtain ⟨a, ha, b, hb, hab, ho, hu, rfl⟩ := hm
  obtain ⟨x, y, o, w, l, row, hK, hl, hr, hw⟩ :=
    exists_draws_bigon h (List.mem_range.1 ha) (List.mem_range.1 hb) hab ho hu
  have p₁ : IsPath TangleEnd.flip Vertex.bot Vertex.top [x, y] [([], Piece.cross x y o, []),
      ([], Piece.cross y x (!o), [])] [x, y] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross]
  have hR : IsotopyMove Vertex.bot Vertex.top [([], Piece.cross x y o, []),
      ([], Piece.cross y x (!o), [])] [] :=
    .inl (.inl ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, o, rfl, rfl⟩))))),
      fun ⟨_, _, _, _, h⟩ => by simp at h⟩)
  obtain ⟨t, ht, w, w', hn, hn', hi, hlen, B, C, p, q, f, D, e, e', hN, hD, hf⟩ :=
    exists_change h hl hr hw hK (List.cons_ne_nil _ _) p₁ (M' := []) rfl (.inl hR)
  obtain ⟨h1, rfl⟩ := hf 0 a rfl
  obtain ⟨h2, rfl⟩ := hf 1 b rfl
  refine ⟨t, ht, w, w', hn, hn', (isRewritten_of_numbers hn.valid hN).tail (.inl hD),
    (isRewritten_bigon hn hn' hlen e (by simpa using e') rfl).symm.trans ?_, hi⟩
  exact isRewritten_removeChords hN hD hn.valid h.1 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    exacts [h1, h2])

theorem pieceMark_mem (h : IsPlain d) {c : ℕ} (hc : c < d.chords.length) (o : Bool) :
    pieceMark o c ∈ d.marks ∧ legMark o c ∈ d.marks := by
  cases o
  exacts [(h.mem_marks hc).symm, h.mem_marks hc]

/-- The exchange of marks in the third move, in two diagrams with other numbers of the crossings. -/
theorem isRewritten_swapMarks₃ {D : Diagram Bool} {f : ℕ → ℕ} (hd : IsPlain d) (hD : IsPlain D)
    (h : Numbers f (sgn d) d D) (hr : Relisted D d') {i j k : ℕ} (hi : i < d.chords.length)
    (hj : j < d.chords.length) (hk : k < d.chords.length) (o : Bool) :
    IsRewritten (((d.swapMarks (pieceMark o i) (pieceMark o j)).swapMarks (legMark o i)
        (pieceMark o k)).swapMarks (legMark o j) (legMark o k))
      (((d'.swapMarks (pieceMark o (f i)) (pieceMark o (f j))).swapMarks (legMark o (f i))
        (pieceMark o (f k))).swapMarks (legMark o (f j)) (legMark o (f k))) := by
  have h1 := hd.swapMarks (pieceMark_mem hd hi o).1 (pieceMark_mem hd hj o).1
  have h2 := h1.swapMarks (pieceMark_mem h1 hi o).2 (pieceMark_mem h1 hk o).1
  have h3 := h2.swapMarks (pieceMark_mem h2 hj o).2 (pieceMark_mem h2 hk o).2
  have h4 := exists_numbers_swapMarks (pieceMark_mem h1 hi o).2 (pieceMark_mem h1 hk o).1
    (exists_numbers_swapMarks (pieceMark_mem hd hi o).1 (pieceMark_mem hd hj o).1 ⟨D, hD, h, hr⟩)
  obtain ⟨D, -, h, hr⟩ :=
    exists_numbers_swapMarks (pieceMark_mem h2 hj o).2 (pieceMark_mem h2 hk o).2 h4
  refine (isRewritten_of_numbers h3.valid h).tail (.inl ?_)
  simpa only [SKTG.map_pieceMark, SKTG.map_legMark] using hr

/-- The third move. -/
theorem haveIsotopicPictures_moveR3 (h : IsDiagram d) (hm : MoveR3 d d') :
    HaveIsotopicPictures d d' := by
  obtain ⟨a, ha, b, hb, c, hc, hac, hT, hM, hB, hs, hs', rfl⟩ := hm
  obtain ⟨x, y, z, o, w, l, row, hK, hl, hr, hw⟩ := exists_draws_triangle h (List.mem_range.1 ha)
    (List.mem_range.1 hb) (List.mem_range.1 hc) hac hT hM hB hs hs'
  have hab : a ≠ b := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hT (congrArg Mark.over e)
  have hbc : b ≠ c := fun e => h.1.ne_of_adjacent Sum.inl_ne_inr hB (congrArg Mark.under e)
  have ho : ∀ {i j}, i ≠ j → Mark.over i ≠ Mark.over j := fun h e => h (over_inj.1 e)
  have hu : ∀ {i j}, i ≠ j → Mark.under i ≠ Mark.under j := fun h e => h (under_inj e)
  have hd' : ((d.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
      (Mark.over c)).swapMarks (Mark.under b) (Mark.under c) =
        ((d.swapMarks (pieceMark o (if o then a else c)) (pieceMark o b)).swapMarks
          (legMark o (if o then a else c)) (pieceMark o (if o then c else a))).swapMarks
            (legMark o b) (legMark o (if o then c else a)) := by
    cases o
    · show _ = ((d.swapMarks (Mark.under c) (Mark.under b)).swapMarks (Mark.over c)
        (Mark.under a)).swapMarks (Mark.over b) (Mark.over a)
      rw [swapMarks_comm d (Mark.under c), swapMarks_comm _ (Mark.over c),
        swapMarks_comm _ (Mark.over b),
        swapMarks_swapMarks_comm d (x := Mark.over a) (u := Mark.under a) (over_ne _ _) (ho hac)
          (over_ne _ _) (ho hbc),
        swapMarks_swapMarks_comm _ (x := Mark.over a) (u := Mark.under b) (over_ne _ _)
          (over_ne _ _) (over_ne _ _) (over_ne _ _),
        swapMarks_swapMarks_comm d (x := Mark.under a) (hu hab) (hu hac) (over_ne _ _)
          (over_ne _ _)]
    · rfl
  rw [hd']
  have p₁ : IsPath TangleEnd.flip Vertex.bot Vertex.top [x, y, z] [([], Piece.cross x y o, [z]),
      ([y], Piece.cross x z o, []), ([], Piece.cross y z o, [x])] [z, y, x] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross]
  have p₂ : IsPath TangleEnd.flip Vertex.bot Vertex.top [x, y, z] [([x], Piece.cross y z o, []),
      ([], Piece.cross x z o, [y]), ([z], Piece.cross x y o, [])] [z, y, x] := by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross]
  have hR : IsotopyMove Vertex.bot Vertex.top [([], Piece.cross x y o, [z]),
      ([y], Piece.cross x z o, []), ([], Piece.cross y z o, [x])] [([x], Piece.cross y z o, []),
      ([], Piece.cross x z o, [y]), ([z], Piece.cross x y o, [])] :=
    .inl (.inl ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, z, o, rfl, rfl⟩)))))),
      fun ⟨_, _, _, h, _⟩ => by simp [Piece.cross, Piece.node] at h⟩)
  rcases hK with hK | hK
  · obtain ⟨t, ht, w, w', hn, hn', hi, hlen, B, C, p, q, f, D, e, e', hN, hD, hf⟩ :=
      exists_change h hl hr hw hK (List.cons_ne_nil _ _) p₁ p₂ (.inl hR)
    obtain ⟨h1, e1⟩ := hf 0 _ rfl
    obtain ⟨h2, e2⟩ := hf 1 _ rfl
    obtain ⟨h3, e3⟩ := hf 2 _ rfl
    refine ⟨t, ht, w, w', hn, hn', (isRewritten_of_numbers hn.valid hN).tail (.inl hD),
      (isRewritten_triangle hn hn' hlen e e' rfl).symm.trans ?_, hi⟩
    rw [← e1, ← e2, ← e3]
    exact isRewritten_swapMarks₃ (hn.isDiagram ht.1).isPlain
      (h.relisted (ChordRel.relisted_symm hD)).isPlain hN hD h1 h2 h3 o
  · obtain ⟨t, ht, w, w', hn, hn', hi, hlen, B, C, p, q, f, D, e, e', hN, hD, hf⟩ :=
      exists_change h hl hr hw hK (List.cons_ne_nil _ _) p₂ p₁ (.inr hR)
    obtain ⟨h1, e1⟩ := hf 0 _ rfl
    obtain ⟨h2, e2⟩ := hf 1 _ rfl
    obtain ⟨h3, e3⟩ := hf 2 _ rfl
    refine ⟨t, ht, w, w', hn, hn', (isRewritten_of_numbers hn.valid hN).tail (.inl hD),
      (isRewritten_triangle' hn hn' hlen e e' rfl).symm.trans ?_, hi⟩
    rw [← e1, ← e2, ← e3]
    exact isRewritten_swapMarks₃ (hn.isDiagram ht.1).isPlain
      (h.relisted (ChordRel.relisted_symm hD)).isPlain hN hD h3 h2 h1 o

theorem nextTo_of_numbers {D : Diagram Bool} {f : ℕ → ℕ} {s : ℕ → Bool} (h : Numbers f s d D)
    (hr : Relisted D d') {x : Mark} (hx : x ∈ d.marks) {ε : End} (hn : NextTo (x.map f) ε d') :
    NextTo x ε d := by
  obtain ⟨t, ht, h'⟩ := hn
  replace ht : t ∈ (d.relabel f D.chords).strands := h.relabel_eq ▸ hr.2.2.2.2.1.mem_iff.1 ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have hm : ∀ y ∈ u.2.1, y.map f = x.map f → y = x := fun y hy e =>
    h.map_inj (mem_marks.2 (.inl ⟨u, hu, hy⟩)) hx e
  refine ⟨u, hu, h'.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩⟩
  · have h2 := h.2
    rw [List.head?_map, Option.map_eq_some_iff] at h2
    obtain ⟨y, hy, e⟩ := h2
    rw [hy, hm y (List.mem_of_mem_head? hy) e]
  · have h2 := h.2
    rw [List.getLast?_map, Option.map_eq_some_iff] at h2
    obtain ⟨y, hy, e⟩ := h2
    rw [hy, hm y (List.mem_of_getLast? hy) e]

/-- The fourth move at the leg `0`. -/
theorem haveIsotopicPictures_slide (h : IsDiagram d) {up : Bool} {v c : ℕ}
    (hv : v < d.vertices.length) (hc : c < d.chords.length)
    (hx : NextTo (legMark up c) (End.leg v 0) d) : HaveIsotopicPictures d (slide up v 0 c d) := by
  obtain ⟨z, w, l, row, hK, hl, hr, hw⟩ := exists_draws_slide h hv hc hx
  have p₁ : IsPath TangleEnd.flip Vertex.bot Vertex.top (z :: (coupon d v).bot)
      (Layer.pass z up [] (coupon d v).bot ++ [([], Piece.node (coupon d v), [z])])
        ((coupon d v).top ++ [z]) := by
    simp [Layer.pass, Vertex.bot, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross,
      Piece.node]
  have p₂ : IsPath TangleEnd.flip Vertex.bot Vertex.top (z :: (coupon d v).bot)
      (([z], Piece.node (coupon d v), []) :: Layer.pass z up [] (coupon d v).top)
        ((coupon d v).top ++ [z]) := by
    simp [Layer.pass, Vertex.top, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross,
      Piece.node]
  obtain ⟨t, ht, w, w', hn, hn', hi, hlen, B, C, p, q, f, D, e, e', hN, hD, hf⟩ :=
    exists_change h hl hr hw hK (by simp) p₁ p₂ (.inr (.inr (.inl ⟨z, _, up, rfl, rfl⟩)))
  obtain ⟨h1, rfl⟩ := hf 0 c rfl
  have hg := hn.isDiagram ht.1
  have hv' : v < (gauss w).vertices.length := by
    have h2 : D.vertices = (gauss w).vertices := by rw [← hN.relabel_eq]; rfl
    rwa [← h2, ← hD.2.1]
  refine ⟨t, ht, w, w', hn, hn', (isRewritten_of_numbers hn.valid hN).tail (.inl hD),
    (isRewritten_slide ht.1 hn hn' hlen e e' rfl).symm.trans ?_, hi⟩
  refine isRewritten_slide_of_numbers hN hD hg h hv' h1 (nextTo_of_numbers hN hD
    (pieceMark_mem hg.isPlain h1 up).2 ?_)
  rwa [SKTG.map_legMark]

/-- **A Reidemeister move of plane diagrams is an isotopy of pictures.** -/
theorem StemMove.haveIsotopicPictures (h : StemMove d d') : HaveIsotopicPictures d d' := by
  obtain ⟨hd, -, h⟩ := h
  have key : ∀ {d'}, Relisted d d' ∨ Renumber d d' → HaveIsotopicPictures d d' := fun h => by
    obtain ⟨t, ht, w, hw, hr⟩ := exists_isRewritten_gauss hd
    exact ⟨t, ht, w, w, hw, hw, hr, hr.tail h, .refl _⟩
  rcases h with h | h | h | h | h | ⟨up, v, hv, c, hc, hx, rfl⟩
  exacts [key (.inl h), key (.inr h), haveIsotopicPictures_moveR1s hd h,
    haveIsotopicPictures_moveR2 hd h, haveIsotopicPictures_moveR3 hd h,
    haveIsotopicPictures_slide hd hv hc hx]

end RefinedNotions.TrivalentIsotopy
