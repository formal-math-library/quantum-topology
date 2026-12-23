/-
Words of simple tangles present planar pictures.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LinksDetermine
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.NamedNodes

/-!
# The picture of what is read off a word

A word of simple tangles from the empty row presents a planar picture whose nodes are the crossings,
the vertices and the closed components without crossings that are read off the word. The ends that
belong to one piece of the Gauss diagram have one name.

## Main definition

* `RefinedNotions.TrivalentIsotopy.IsNamed`: a word presents the picture of a reading.

## Main result

* `RefinedNotions.TrivalentIsotopy.exists_isNamed`: every word presents the picture of what is read off
  it.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered BordismPresentation.StringNets

variable {κ : Type*}

/-- The other end of a piece has the same colour and name and the opposite direction. -/
abbrev otherEnd (a : TangleEnd Label × κ) : TangleEnd Label × κ :=
  (a.1.flip, a.2)

theorem involutive_otherEnd : Function.Involutive (otherEnd (κ := κ)) := fun a => by
  simp [otherEnd, TangleEnd.flip]

/-- The name at a place. -/
def placeName (F : Mark → Bool → TangleEnd Label × κ) (E : End → TangleEnd Label × κ) : Port → κ :=
  Sum.elim (fun p => (F p.1 p.2).2) fun e => (E e).2

/-- The names at the two ends of a piece are the same. -/
theorem placeName_eq {D : Diagram Bool} {F : Mark → Bool → TangleEnd Label × κ}
    {E : End → TangleEnd Label × κ} (h : Follows otherEnd F E E D) {l : Port × Port}
    (hl : l ∈ links D) : placeName F E l.2 = placeName F E l.1 := by
  have h1 := congrArg Prod.snd ((forall_mem_links_iff involutive_otherEnd
    (G := Sum.elim (fun p => F p.1 p.2) E)).2 h l hl)
  rcases l with ⟨_ | _, _ | _⟩ <;> exact h1

/-- The word `w`, which reaches the row `t`, presents the picture of the reading `R` with the
vertices `V`. The ends of the nodes have colours, directions and names: `F` at the marks, `E` at the
legs of the vertices and `u` at the row. The two ends of a piece have one name. The circles `Z` are
the closed components without marks. -/
structure IsNamed (w : List (SimpleTangle Label Vertex)) (t : List (TangleEnd Label)) (R : Reading)
    (V : List Vertex) (F : Mark → Bool → TangleEnd Label × κ) (E : End → TangleEnd Label × κ)
    (u : List (TangleEnd Label × κ)) (Z : List (Label × κ)) : Prop where
  follows : Follows otherEnd F (values E u) (values E u) R.1
  loops : ∀ a ∈ R.2, ∃ c, c.1.1 = a.1 ∧ Runs otherEnd F c a.2 (otherEnd c)
  row : u.map Prod.fst = t
  leg : ∀ v ∈ V, ∀ l, (E (End.leg v.number l)).1 = (.edge, !v.away l)
  mark : ∀ c < R.1.chords.length, ∀ o, ∃ m, ∀ i, (F (pieceMark o c) i).1 = (m, !i)
  bare : Z.map Prod.fst = (R.2.filter (·.2 = [])).map Prod.fst
  pictured : IsPictured w (pictureNodes F E R.1.chords V Z) u

variable {w : List (SimpleTangle Label Vertex)} {t A B : List (TangleEnd Label)} {R : Reading}
  {V : List Vertex} {F : Mark → Bool → TangleEnd Label × ℕ} {E : End → TangleEnd Label × ℕ}
  {u : List (TangleEnd Label × ℕ)} {Z : List (Label × ℕ)}

theorem exists_fresh (M : Multiset ℕ) : ∃ k, k ∉ M := by
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset M.toFinset
  exact ⟨k, fun h => hk (Multiset.mem_toFinset.2 h)⟩

/-- A minimum begins a piece with a new name. -/
theorem IsNamed.cup {a : TangleEnd Label} (h : IsNamed w (A ++ B) R V F E u Z) :
    ∃ F E u Z, IsNamed (κ := ℕ) (w ++ [(A, .inr (.inr (.inl a)), B)]) (A ++ a :: a.flip :: B)
      (readLayer 0 R (A, .inr (.inr (.inl a)), B)) V F E u Z := by
  obtain ⟨x, y, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h.row
  obtain ⟨k, hk⟩ := exists_fresh (pictureKeys PictureNode.ends (pictureNodes F E R.1.chords V Z)
    (x ++ y))
  refine ⟨F, E, x ++ (a, k) :: (a.flip, k) :: y, Z, ?_, h.loops, by simp, h.leg, h.mark, h.bare, ?_⟩
  · have h1 := (follows_cup (x := x) (y := y) (E := E) (up := a.2) involutive_otherEnd
      (a, k) (a.flip, k)).2 ⟨rfl, h.follows⟩
    simpa [readLayer] using h1
  · have h1 := h.pictured.cup a hk
    simp only [List.cons_append, List.nil_append] at h1
    exact h1

/-- A crossing ends two pieces and begins two with new names. -/
theorem IsNamed.cross {a b : TangleEnd Label} {o : Bool} (hs : HasSides R.1 (A ++ a :: b :: B) V)
    (hm : (readMarks R).Perm (allMarks R.1.chords.length))
    (h : IsNamed w (A ++ a :: b :: B) R V F E u Z) :
    ∃ F E u Z, IsNamed (κ := ℕ) (w ++ [(A, .inr (.inr (.inr (a, b, o))), B)]) (A ++ b :: a :: B)
      (readLayer 0 R (A, .inr (.inr (.inr (a, b, o))), B)) V F E u Z := by
  obtain ⟨x, z, rfl, rfl, e⟩ := List.map_eq_append_iff.1 h.row
  obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
  obtain ⟨b, y, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
  obtain ⟨j, hj⟩ := exists_fresh (pictureKeys PictureNode.ends (pictureNodes F E R.1.chords V Z)
    (x ++ a :: b :: y))
  obtain ⟨k, hk⟩ := exists_fresh (j ::ₘ pictureKeys PictureNode.ends
    (pictureNodes F E R.1.chords V Z) (x ++ a :: b :: y))
  obtain ⟨hkj, hk⟩ := not_or.1 (mt Multiset.mem_cons.2 hk)
  set n := R.1.chords.length with hn
  let F' : Mark → Bool → TangleEnd Label × ℕ := fun z i =>
    if z = pieceMark o n then if i = a.1.2 then (a.1.flip, j) else a
    else if z = legMark o n then if i = b.1.2 then (b.1.flip, k) else b else F z i
  have hlp := legMark_ne_pieceMark o n n
  have f₀ : F' (pieceMark o n) (!a.1.2) = a := by simp [F']
  have f₁ : F' (pieceMark o n) a.1.2 = (a.1.flip, j) := by simp [F']
  have f₂ : F' (legMark o n) (!b.1.2) = b := by simp [F', hlp]
  have f₃ : F' (legMark o n) b.1.2 = (b.1.flip, k) := by simp [F', hlp]
  have hF : ∀ c < n, ∀ o, F' (pieceMark o c) = F (pieceMark o c) := fun c hc o => funext fun i => by
    simp [F', legMark_eq, pieceMark_eq_iff, hc.ne]
  have hF' : ∀ z ∈ readMarks R, F' z = F z := fun z hz => by
    obtain ⟨c, hc, rfl | rfl⟩ := mem_allMarks (hm.subset hz)
    exacts [hF c hc true, hF c hc false]
  have hl : (R.1.chords ++ [(a.1.2 == b.1.2) == o]).length = n + 1 := List.length_append
  refine ⟨F', E, x ++ (b.1, k) :: (a.1, j) :: y, Z, ?_, fun c hc => ?_, by simp, h.leg,
    fun c hc o' => ?_, h.bare, ?_⟩
  · simp only [readLayer, Nat.zero_add]
    change Follows _ _ _ _ (TrivalentIsotopy.cross (x.map Prod.fst).length o n R.1)
    refine (follows_cross involutive_otherEnd hs (by simp) _ _).2 ⟨?_, ?_, ?_⟩
    · rw [f₃, otherEnd, TangleEnd.flip_flip]
    · rw [f₁, otherEnd, TangleEnd.flip_flip]
    · rw [f₀, f₂]
      refine (follows_congr (fun z hz => hF' z ?_) (fun _ _ => rfl) fun _ _ => rfl).2 h.follows
      exact List.mem_append_left _ hz
  · obtain ⟨v, hv, hr⟩ := h.loops c hc
    refine ⟨v, hv, (runs_congr fun z hz => hF' z ?_).2 hr⟩
    exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hc, hz⟩)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (hc.trans_eq hl) with hc | rfl
    · rw [hF c hc]
      exact h.mark c hc o'
    · by_cases ho : o' = o
      · refine ⟨a.1.1, fun i => ?_⟩
        rw [ho]
        by_cases hi : i = a.1.2
        · rw [hi, f₁]
          rfl
        · obtain rfl : i = !a.1.2 := Bool.eq_not.2 hi
          rw [f₀, Bool.not_not]
      · refine ⟨b.1.1, fun i => ?_⟩
        rw [Bool.eq_not.2 ho, ← legMark_eq]
        by_cases hi : i = b.1.2
        · rw [hi, f₃]
          rfl
        · obtain rfl : i = !b.1.2 := Bool.eq_not.2 hi
          rw [f₂, Bool.not_not]
  · have h1 := h.pictured.cross (x' := j) (y' := k) o hkj hj hk
    rw [cross_eq_crossingNode f₀ f₁ f₂ f₃,
      ← pictureNodes_congr (fun c hc o => hF c hc o) fun _ _ _ => rfl, hn,
      ← pictureNodes_concat_crossing] at h1
    exact h1

/-- A maximum above the two ends of an edge closes a component. -/
theorem HasSides.loops_contract_of_mem {D : Diagram Bool} {a : TangleEnd Label}
    (h : HasSides D (A ++ a.flip :: a :: B) V) (hV : (V.map Vertex.number).Nodup) {s : Strand}
    (hs : s ∈ D.strands) (he : s.1 = End.tangle A.length ∧ s.2.2 = End.tangle (A.length + 1) ∨
      s.1 = End.tangle (A.length + 1) ∧ s.2.2 = End.tangle A.length) :
    (contract A.length (A.length + 1) D).loops = [s.2.1] := by
  have hm : ∀ b, End.tangle A.length ∈ sides b (D.mapEnds (merge A.length)) := fun b =>
    (h.perm_joined b).mem_iff.2 List.mem_cons_self
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2 (hm true))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2 (hm false))
  have hs' : (End.tangle A.length, s.2.1, End.tangle A.length) ∈
      (D.mapEnds (merge A.length)).strands := by
    refine List.mem_map.2 ⟨s, hs, ?_⟩
    have e₀ : merge A.length s.1 = End.tangle A.length := merge_eq.2 (he.imp And.left And.left)
    have e₁ : merge A.length s.2.2 = End.tangle A.length :=
      merge_eq.2 (he.symm.imp And.right And.right)
    exact Prod.ext e₀ (Prod.ext rfl e₁)
  have eu : u = (End.tangle A.length, s.2.1, End.tangle A.length) :=
    List.inj_on_of_nodup_map (h.nodup_merge hV true) (List.mem_of_find?_eq_some hu) hs'
      (by simpa using List.find?_some hu)
  have ev : v = (End.tangle A.length, s.2.1, End.tangle A.length) :=
    List.inj_on_of_nodup_map (h.nodup_merge hV false) (List.mem_of_find?_eq_some hv) hs'
      (by simpa using List.find?_some hv)
  subst eu ev
  rw [h.contract_eq]
  change (fuse (End.tangle A.length) (D.mapEnds (merge A.length))).loops = _
  rw [fuse_of_eq hu hv]
  exact congrArg (_ :: ·) h.loops

/-- A vertex ends a piece and begins two with new names. -/
theorem IsNamed.vertex {v : Vertex} (hs : HasSides R.1 (A ++ (.edge, !v.away 0) :: B) V)
    (hv : v.number ∉ V.map Vertex.number)
    (h : IsNamed w (A ++ (.edge, !v.away 0) :: B) R V F E u Z) :
    ∃ F E u Z, IsNamed (κ := ℕ) (w ++ [(A, .inl v, B)])
      (A ++ (.edge, v.away 2) :: (.edge, v.away 1) :: B) (readLayer 0 R (A, .inl v, B)) (V ++ [v])
        F E u Z := by
  obtain ⟨x, z, rfl, rfl, e⟩ := List.map_eq_append_iff.1 h.row
  obtain ⟨⟨_, i⟩, y, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e
  obtain ⟨j, hj⟩ := exists_fresh (pictureKeys PictureNode.ends (pictureNodes F E R.1.chords V Z)
    (x ++ ((.edge, !v.away 0), i) :: y))
  obtain ⟨k, hk⟩ := exists_fresh (j ::ₘ pictureKeys PictureNode.ends
    (pictureNodes F E R.1.chords V Z) (x ++ ((.edge, !v.away 0), i) :: y))
  obtain ⟨hkj, hk⟩ := not_or.1 (mt Multiset.mem_cons.2 hk)
  let m : Leg → ℕ := ![i, j, k]
  let E' : End → TangleEnd Label × ℕ := fun
    | End.leg n l => if n = v.number then ((.edge, !v.away l), m l) else E (End.leg n l)
    | e => E e
  have e₀ : ∀ l, E' (End.leg v.number l) = ((.edge, !v.away l), m l) := fun l => if_pos rfl
  have e₁ : ∀ n ∈ V.map Vertex.number, ∀ l, E' (End.leg n l) = E (End.leg n l) := fun n hn l =>
    if_neg fun e : n = v.number => hv (e ▸ hn)
  have e₂ : ∀ b, ∀ e ∈ sides b R.1, values E' (x ++ ((Label.edge, !v.away 0), i) :: y) e =
      values E (x ++ ((Label.edge, !v.away 0), i) :: y) e := fun b e he => by
    rcases e with n | ⟨n, l⟩ | c
    · rfl
    · obtain ⟨u, hu, rfl, -⟩ := hs.leg_mem_iff.1 he
      exact e₁ _ (List.mem_map_of_mem hu) l
    · rfl
  refine ⟨F, E', x ++ ((.edge, v.away 2), k) :: ((.edge, v.away 1), j) :: y, Z, ?_, h.loops,
    by simp, fun n hn l => ?_, h.mark, h.bare, ?_⟩
  · simp only [readLayer, Nat.zero_add]
    rw [List.length_map]
    refine (follows_vertex involutive_otherEnd _ _).2 ⟨?_, ?_, ?_⟩
    · rw [e₀]
      simp [otherEnd, TangleEnd.flip, m]
    · rw [e₀]
      simp [otherEnd, TangleEnd.flip, m]
    · rw [e₀]
      exact (follows_congr (fun _ _ => rfl) (e₂ false) (e₂ true)).2 h.follows
  · rcases List.mem_append.1 hn with hn | hn
    · rw [e₁ _ (List.mem_map_of_mem hn)]
      exact h.leg n hn l
    · rw [List.mem_singleton.1 hn, e₀]
  · have h1 := h.pictured.vertex (v := v) (k := m) (A := x) (B := y) hkj hj hk
    rw [pictureNodes_congr (E' := E') (fun _ _ _ => rfl) fun n hn l =>
      (e₁ _ (List.mem_map_of_mem hn) l).symm] at h1
    have h2 : PictureNode.vertex v m = vertexNode E' v := by
      simp [vertexNode, e₀]
    rw [h2, ← pictureNodes_concat_vertex] at h1
    exact h1

/-- A piece from end to end is an edge without marks. -/
theorem mem_strands_of_mem_links {D : Diagram Bool} {e e' : End}
    (h : (Sum.inr e, Sum.inr e') ∈ links D) : (e, [], e') ∈ D.strands := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨e₀, _ | ⟨x, t⟩, e₁⟩, hs, h⟩ := List.mem_flatMap.1 h
    · cases List.mem_singleton.1 h
      exact hs
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · obtain h' | ⟨y, h'⟩ := fst_of_mem_wordLinks h <;> cases h'
  · obtain ⟨_ | ⟨x, t⟩, -, h⟩ := List.mem_flatMap.1 h
    · cases h
    · obtain h' | ⟨y, h'⟩ := fst_of_mem_wordLinks h <;> cases h'

theorem values_map (E : End → TangleEnd Label × ℕ) (u : List (TangleEnd Label × ℕ))
    (φ : TangleEnd Label × ℕ → TangleEnd Label × ℕ) (e : End) :
    φ (values E u e) = values (fun e => φ (E e)) (u.map φ) e := by
  rcases e with i | ⟨n, l⟩ | c
  · exact (List.getD_map _ _ _).symm
  · rfl
  · rfl

theorem topRow_values (E : End → TangleEnd Label × ℕ) (u : List (TangleEnd Label × ℕ)) :
    topRow (values E u) u.length = u := by
  refine List.ext_getElem (by simp [topRow]) fun i h _ => ?_
  simp only [topRow, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ _

/-- The values follow the reading with its closed components. -/
theorem IsNamed.follows_setLoops (h : IsNamed w t R V F E u Z) :
    Follows otherEnd F (values E u) (values E u) (R.1.setLoops (R.2.map Prod.snd)) :=
  ⟨h.follows.1, fun c hc => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact (h.loops a ha).imp fun _ h => h.2⟩

/-- Different pieces and circles have different names. -/
theorem IsNamed.nodup_names (hs : HasSides R.1 t V)
    (hm : (readMarks R).Perm (allMarks R.1.chords.length)) (h : IsNamed w t R V F E u Z) :
    ((links (R.1.setLoops (R.2.map Prod.snd))).map (fun l => placeName F (values E u) l.1) ++
      Z.map Prod.snd).Nodup := by
  have hu : t.length = u.length := by rw [← h.row, List.length_map]
  have h1 := pictureKeys_pictureNodes (D := R.1.setLoops (R.2.map Prod.snd)) (V := V) (Z := Z)
    (s := R.1.chords) (n := u.length) (F := F) (E := values E u) (hu ▸ hs.strandEnds_perm) ?_
    (fun l => placeName_eq h.follows_setLoops) (fun _ _ => rfl) fun _ => rfl
  · rw [topRow_values] at h1
    exact TrivalentIsotopy.nodup_names h.pictured h1
  · refine (List.Perm.of_eq ?_).trans hm
    rw [readMarks, marks, marks, words, words, hs.loops, List.append_nil, List.flatten_append]
    rfl

/-! ### Maxima -/

variable {x y : List (TangleEnd Label × ℕ)} {a : TangleEnd Label} {i j : ℕ}

/-- Two neighbouring ends with one name are joined by an edge without marks. -/
theorem IsNamed.exists_edge (hs : HasSides R.1 t V)
    (hm : (readMarks R).Perm (allMarks R.1.chords.length))
    (h : IsNamed w t R V F E (x ++ (a.flip, i) :: (a, i) :: y) Z) :
    ∃ s ∈ R.1.strands, s.2.1 = [] ∧
      (s.1 = End.tangle x.length ∧ s.2.2 = End.tangle (x.length + 1) ∨
        s.1 = End.tangle (x.length + 1) ∧ s.2.2 = End.tangle x.length) := by
  have hn := (h.nodup_names hs hm).of_append_left
  have ht : x.length + 1 < t.length := by simp [← h.row]
  have h1 : ∀ q < t.length, (values E (x ++ (a.flip, i) :: (a, i) :: y) (End.tangle q)).2 = i →
      ∃ l ∈ links (R.1.setLoops (R.2.map Prod.snd)),
        (l.1 = Sum.inr (End.tangle q) ∨ l.2 = Sum.inr (End.tangle q)) ∧
          placeName F (values E (x ++ (a.flip, i) :: (a, i) :: y)) l.1 = i := by
    intro q hq hi
    have h2 := (links_places_perm (R.1.setLoops (R.2.map Prod.snd))).mem_iff.2
      (List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inr) (hs.strandEnds_perm.mem_iff.2
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hq))))))
    obtain ⟨l, hl, h3⟩ := List.mem_flatMap.1 h2
    rcases List.mem_cons.1 h3 with h3 | h3
    · exact ⟨l, hl, .inl h3.symm, h3 ▸ hi⟩
    · rw [List.mem_singleton] at h3
      exact ⟨l, hl, .inr h3.symm, (placeName_eq h.follows_setLoops hl).symm.trans (h3 ▸ hi)⟩
  obtain ⟨l, hl, h2, h3⟩ := h1 x.length (x.length.lt_succ_self.trans ht) (by rw [values_self])
  obtain ⟨m, hm, h4, h5⟩ := h1 (x.length + 1) ht (by rw [values_succ])
  obtain rfl := List.inj_on_of_nodup_map hn hl hm (h3.trans h5.symm)
  have hx : (Sum.inr (End.tangle x.length) : Port) ≠ Sum.inr (End.tangle (x.length + 1)) :=
    fun e => x.length.succ_ne_self (Sum.inl.inj (Sum.inr.inj e)).symm
  obtain ⟨l₀, l₁⟩ := l
  rcases h2 with rfl | rfl <;> rcases h4 with h4 | h4
  · exact absurd h4 hx
  · obtain rfl : l₁ = _ := h4
    exact ⟨_, mem_strands_of_mem_links (D := R.1.setLoops (R.2.map Prod.snd)) hl, rfl,
      .inl ⟨rfl, rfl⟩⟩
  · obtain rfl : l₀ = _ := h4
    exact ⟨_, mem_strands_of_mem_links (D := R.1.setLoops (R.2.map Prod.snd)) hl, rfl,
      .inr ⟨rfl, rfl⟩⟩
  · exact absurd h4 hx

/-- A maximum above two ends with one name closes a circle. -/
theorem IsNamed.cap_of_eq (hs : HasSides R.1 (x.map Prod.fst ++ a.flip :: a :: y.map Prod.fst) V)
    (hV : (V.map Vertex.number).Nodup) (hm : (readMarks R).Perm (allMarks R.1.chords.length))
    (h : IsNamed w (x.map Prod.fst ++ a.flip :: a :: y.map Prod.fst) R V F E
      (x ++ (a.flip, i) :: (a, i) :: y) Z) :
    IsNamed (w ++ [(x.map Prod.fst, .inr (.inl a), y.map Prod.fst)])
      (x.map Prod.fst ++ y.map Prod.fst)
      (readLayer 0 R (x.map Prod.fst, .inr (.inl a), y.map Prod.fst)) V F E (x ++ y)
      ((a.1, i) :: Z) := by
  obtain ⟨s, hs₁, hs₂, he⟩ := h.exists_edge hs hm
  have hx : (x.map Prod.fst).length = x.length := List.length_map _
  have hl := hs.loops_contract_of_mem hV hs₁ (hx.symm ▸ he)
  rw [hs₂] at hl
  have hc : (readLayer 0 R (x.map Prod.fst, .inr (.inl a), y.map Prod.fst)).1.chords =
    R.1.chords := chords_contract _ _ _
  have hR : (readLayer 0 R (x.map Prod.fst, .inr (.inl a), y.map Prod.fst)).2 =
      (a.1, []) :: R.2 := by
    simp only [readLayer, Nat.zero_add, hl]
    rfl
  refine ⟨?_, ?_, by simp, h.leg, hc ▸ h.mark, ?_, ?_⟩
  · simp only [readLayer, Nat.zero_add]
    refine ⟨((follows_cap involutive_otherEnd hs hV hx.symm).2 ⟨(a.flip, i), ?_⟩).1,
      fun c hc => absurd hc List.not_mem_nil⟩
    rw [otherEnd, TangleEnd.flip_flip]
    exact h.follows
  · rw [hR]
    exact List.forall_mem_cons.2 ⟨⟨(a, i), rfl, rfl⟩, h.loops⟩
  · rw [hR, List.filter_cons_of_pos (by simp), List.map_cons, List.map_cons, h.bare]
  · rw [hc, pictureNodes_cons_circle]
    exact h.pictured.circle

/-- A maximum above two ends with different names joins two pieces, which get one name. -/
theorem IsNamed.cap_of_ne (hij : i ≠ j)
    (hs : HasSides R.1 (x.map Prod.fst ++ a.flip :: a :: y.map Prod.fst) V)
    (hV : (V.map Vertex.number).Nodup)
    (h : IsNamed w (x.map Prod.fst ++ a.flip :: a :: y.map Prod.fst) R V F E
      (x ++ (a.flip, i) :: (a, j) :: y) Z) :
    ∃ F E u Z, IsNamed (κ := ℕ) (w ++ [(x.map Prod.fst, .inr (.inl a), y.map Prod.fst)])
      (x.map Prod.fst ++ y.map Prod.fst)
      (readLayer 0 R (x.map Prod.fst, .inr (.inl a), y.map Prod.fst)) V F E u Z := by
  let σ : ℕ → ℕ := fun k => if k = i then j else k
  let φ : TangleEnd Label × ℕ → TangleEnd Label × ℕ := Prod.map id σ
  have hσ : σ i = j := if_pos rfl
  have hσ' : σ j = j := if_neg (Ne.symm hij)
  have hx : (x.map Prod.fst).length = x.length := List.length_map _
  have hx' : (x.map Prod.fst).length = (x.map φ).length := by simp
  have hc : (readLayer 0 R (x.map Prod.fst, .inr (.inl a), y.map Prod.fst)).1.chords =
    R.1.chords := chords_contract _ _ _
  have h1 : Follows otherEnd (fun z b => φ (F z b))
      (values (fun e => φ (E e)) (x.map φ ++ (a.flip, j) :: (a, j) :: y.map φ))
      (values (fun e => φ (E e)) (x.map φ ++ (a.flip, j) :: (a, j) :: y.map φ)) R.1 := by
    have h1 := h.follows.comp (κ := otherEnd) (φ := φ) fun _ => rfl
    simp only [values_map] at h1
    simpa [φ, hσ, hσ'] using h1
  -- the component that the maximum closes has marks
  have h2 : ∀ c ∈ (contract (x.map Prod.fst).length ((x.map Prod.fst).length + 1) R.1).loops,
      c ≠ [] ∧ ∃ v : TangleEnd Label × ℕ, v.1.1 = a.1 ∧
        Runs otherEnd (fun z b => φ (F z b)) v c (otherEnd v) := fun c hc => by
    rcases hs.loops_contract with e | ⟨s, hs, ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩, e⟩ <;> rw [e] at hc
    · cases hc
    all_goals
      rw [List.mem_singleton.1 hc]
      have h3 := h.follows.1 s hs
      have h4 := h1.1 s hs
      rw [e₀, e₁, hx, values_self, values_succ] at h3
      rw [e₀, e₁, hx', values_self, values_succ] at h4
    · refine ⟨fun e => hij ?_, (a.flip, j), rfl, by rwa [otherEnd, TangleEnd.flip_flip]⟩
      rw [e] at h3
      exact (congrArg Prod.snd h3).symm
    · refine ⟨fun e => hij ?_, _, rfl, h4⟩
      rw [e] at h3
      exact congrArg Prod.snd h3
  refine ⟨fun z b => φ (F z b), fun e => φ (E e), (x ++ y).map φ, Z.map (Prod.map id σ), ?_, ?_,
    ?_, h.leg, hc ▸ h.mark, ?_, ?_⟩
  · simp only [readLayer, Nat.zero_add]
    rw [List.map_append]
    refine ⟨((follows_cap involutive_otherEnd hs hV (by simp)).2 ⟨(a.flip, j), ?_⟩).1,
      fun c hc => absurd hc List.not_mem_nil⟩
    rw [otherEnd, TangleEnd.flip_flip]
    exact h1
  · simp only [readLayer, Nat.zero_add]
    rintro ⟨b, c⟩ hbc
    rcases List.mem_append.1 hbc with hbc | hbc
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 hbc
      cases e
      exact (h2 c hc).2
    · obtain ⟨v, hv, hr⟩ := h.loops _ hbc
      exact ⟨φ v, hv, hr.comp (κ := otherEnd) (φ := φ) fun _ => rfl⟩
  · simp [φ, Function.comp_def]
  · simp only [readLayer, Nat.zero_add]
    rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append, ← h.bare, List.map_map]
    · rfl
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      simpa using (h2 c hc).1
  · rw [hc, ← map_pictureNodes]
    exact h.pictured.cap hij (hσ.trans hσ'.symm) fun k hk l hl e =>
      (if_neg hk).symm.trans (e.trans (if_neg hl))

/-- A maximum closes a circle or joins two pieces. -/
theorem IsNamed.cap (hs : HasSides R.1 (A ++ a.flip :: a :: B) V)
    (hV : (V.map Vertex.number).Nodup) (hm : (readMarks R).Perm (allMarks R.1.chords.length))
    (h : IsNamed w (A ++ a.flip :: a :: B) R V F E u Z) :
    ∃ F E u Z, IsNamed (κ := ℕ) (w ++ [(A, .inr (.inl a), B)]) (A ++ B)
      (readLayer 0 R (A, .inr (.inl a), B)) V F E u Z := by
  obtain ⟨x, z, rfl, rfl, e⟩ := List.map_eq_append_iff.1 h.row
  obtain ⟨⟨_, i⟩, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
  obtain ⟨⟨a, j⟩, y, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
  obtain rfl | hij := eq_or_ne i j
  · exact ⟨F, E, _, _, h.cap_of_eq hs hV hm⟩
  · exact h.cap_of_ne hij hs hV

/-- A word with one more simple tangle. -/
theorem IsNamed.step {l : SimpleTangle Label Vertex} (hs : HasSides R.1 (l.bottom Vertex.bot) V)
    (hV : ((V ++ couponsOf [l]).map Vertex.number).Nodup)
    (hm : (readMarks R).Perm (allMarks R.1.chords.length))
    (h : IsNamed w (l.bottom Vertex.bot) R V F E u Z) :
    ∃ F E u Z, IsNamed (κ := ℕ) (w ++ [l]) (l.top Vertex.top) (readLayer 0 R l) (V ++ couponsOf [l])
      F E u Z := by
  obtain ⟨A, v | a | a | ⟨a, b, o⟩, B⟩ := l
  · simp only [SimpleTangle.bottom, ElementaryTangle.bottom, SimpleTangle.top, ElementaryTangle.top,
      List.append_assoc] at h hs ⊢
    refine h.vertex hs fun hv => ?_
    rw [List.map_append, List.nodup_append] at hV
    exact hV.2.2 _ hv _ (List.mem_singleton_self _) rfl
  all_goals
    rw [show couponsOf [_] = [] from rfl, List.append_nil] at hV ⊢
    simp only [SimpleTangle.bottom, ElementaryTangle.bottom, Piece.dom, SimpleTangle.top,
      ElementaryTangle.top, Piece.cod, List.append_assoc, List.cons_append, List.nil_append]
      at h hs ⊢
  · exact h.cap hs hV hm
  · exact h.cup
  · exact h.cross hs hm

/-- **Every word presents the picture of what is read off it.** -/
theorem exists_isNamed (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top [] w t)
    (hn : ((couponsOf w).map Vertex.number).Nodup) :
    ∃ F E u Z, IsNamed (κ := ℕ) w t (read [] w) (couponsOf w) F E u Z := by
  have key : ∀ (w w₀ : List (SimpleTangle Label Vertex)) (A : List (TangleEnd Label)) (R : Reading)
      (V : List Vertex), HasSides R.1 A V → (readMarks R).Perm (allMarks R.1.chords.length) →
      ((V ++ couponsOf w).map Vertex.number).Nodup →
      IsPath TangleEnd.flip Vertex.bot Vertex.top A w t →
      (∃ F E u Z, IsNamed (κ := ℕ) w₀ A R V F E u Z) → ∃ F E u Z, IsNamed (κ := ℕ) (w₀ ++ w) t
        (w.foldl (readLayer 0) R) (V ++ couponsOf w) F E u Z := by
    intro w
    induction w with
    | nil =>
      rintro w₀ A R V - - - rfl h
      simpa [couponsOf] using h
    | cons l w ih =>
      rintro w₀ A R V hs hm hn ⟨rfl, hw⟩ ⟨F, E, u, Z, h⟩
      rw [couponsOf_cons, ← List.append_assoc] at hn ⊢
      have h1 := ih (w₀ ++ [l]) _ _ _ (HasSides.readLayer hs) (readMarks_readLayer hs hm) hn hw
        (h.step hs (by rw [List.map_append] at hn; exact hn.of_append_left) hm)
      rwa [List.append_assoc] at h1
  exact key w [] [] (readRow []) [] hasSides_readRow (.refl []) hn hw
    ⟨fun _ _ => ((.edge, true), 0), fun _ => ((.edge, true), 0), [], [], ⟨nofun, nofun⟩, nofun, rfl,
      nofun, nofun, rfl, .nil⟩

end RefinedNotions.TrivalentIsotopy
