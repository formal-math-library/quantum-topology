import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnWord
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadValid

/-!
# The circles of a word that draws a planar Gauss diagram

A word that draws a planar Gauss diagram begins with the circles without crossings. Later it joins
two strands at a maximum only when one of them has met a crossing or a vertex, so it closes no
further circles without crossings.

## Main results

* `RefinedNotions.TrivalentIsotopy.Draws.noBare`: what is read off the word has the closed components
  without crossings of the Gauss diagram.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {D : Diagram Bool} {A B : List Bool} {a b : Bool}

/-- An edge without marks between two tangle ends has the flag `false` at both, in the list `t` of
flags of the tangle ends. -/
def NoBare (D : Diagram Bool) (t : List Bool) : Prop :=
  ∀ i j, (End.tangle i, [], End.tangle j) ∈ D.strands → t[i]? = some false ∧ t[j]? = some false

/-- An end that becomes a tangle end is a tangle end. -/
theorem eq_tangle_of_map {f : ℕ → ℕ} {e : End} {i : ℕ} (h : e.map f id id = End.tangle i) :
    ∃ k, e = End.tangle k ∧ f k = i := by
  obtain k | ⟨v, l⟩ | c := e
  · exact ⟨k, rfl, Sum.inl.inj h⟩
  · cases h
  · cases h

/-- The flags after a crossing. -/
theorem NoBare.cross (h : NoBare D (A ++ a :: b :: B)) (o : Bool) (c : ℕ) :
    NoBare (TrivalentIsotopy.cross A.length o c D) (A ++ true :: true :: B) := by
  intro i j hij
  simp only [TrivalentIsotopy.cross, mapEnds, insertAt, setStrands, strands_mk, List.map_map,
    List.mem_map, Function.comp_apply] at hij
  obtain ⟨⟨e, w, e'⟩, hs, he⟩ := hij
  have key : e ≠ End.tangle A.length ∧ e ≠ End.tangle (A.length + 1) ∧ e' ≠ End.tangle A.length ∧
      e' ≠ End.tangle (A.length + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> split_ifs at he <;> simp_all
  rw [if_neg key.2.1, if_neg key.2.2.2, if_neg key.1, if_neg key.2.2.1] at he
  obtain ⟨k, rfl, hk⟩ := eq_tangle_of_map (congrArg Prod.fst he)
  obtain ⟨m, rfl, hm⟩ := eq_tangle_of_map (congrArg (fun s => s.2.2) he)
  obtain rfl : w = [] := congrArg (fun s => s.2.1) he
  have hne : ∀ {k m}, End.tangle k ≠ End.tangle m → k ≠ m := fun h e => h (e ▸ rfl)
  rw [Equiv.swap_apply_of_ne_of_ne (hne key.1) (hne key.2.1)] at hk
  rw [Equiv.swap_apply_of_ne_of_ne (hne key.2.2.1) (hne key.2.2.2)] at hm
  have hget : ∀ {i}, i ≠ A.length → i ≠ A.length + 1 →
      (A ++ true :: true :: B)[i]? = (A ++ a :: b :: B)[i]? := fun {i} h1 h2 => by
    rcases Nat.lt_or_ge i A.length with h3 | h3
    · rw [List.getElem?_append_left h3, List.getElem?_append_left h3]
    · obtain ⟨n, hn⟩ : ∃ n, i - A.length = n + 2 := ⟨i - A.length - 2, by omega⟩
      rw [List.getElem?_append_right h3, List.getElem?_append_right h3, hn]
      rfl
  have := h _ _ hs
  rw [← hk, ← hm, hget (hne key.1) (hne key.2.1), hget (hne key.2.2.1) (hne key.2.2.2)]
  exact this

/-- The flags after a minimum. -/
theorem NoBare.cup (h : NoBare D (A ++ B)) (up : Bool) :
    NoBare (TrivalentIsotopy.cup A.length up D) (A ++ false :: false :: B) := by
  intro i j hij
  have hpp : ∀ k, k = A.length ∨ k = A.length + 1 →
      (A ++ false :: false :: B)[k]? = some false := by
    rintro k (rfl | rfl)
    · simp
    · simp
  rcases List.mem_cons.1 hij with hij | hij
  · cases up
    · exact ⟨hpp _ (.inl (Sum.inl.inj (congrArg Prod.fst hij))),
        hpp _ (.inr (Sum.inl.inj (congrArg (fun s => s.2.2) hij)))⟩
    · exact ⟨hpp _ (.inr (Sum.inl.inj (congrArg Prod.fst hij))),
        hpp _ (.inl (Sum.inl.inj (congrArg (fun s => s.2.2) hij)))⟩
  · obtain ⟨⟨e, w, e'⟩, hs, he⟩ := List.mem_map.1 hij
    obtain ⟨k, rfl, hk⟩ := eq_tangle_of_map (congrArg Prod.fst he)
    obtain ⟨m, rfl, hm⟩ := eq_tangle_of_map (congrArg (fun s => s.2.2) he)
    obtain rfl : w = [] := congrArg (fun s => s.2.1) he
    have hget : ∀ k, (A ++ false :: false :: B)[if k < A.length then k else k + 2]? =
        (A ++ B)[k]? := fun k => by
      split_ifs with h1
      · rw [List.getElem?_append_left h1, List.getElem?_append_left h1]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          show k + 2 - A.length = k - A.length + 2 by omega]
        rfl
    rw [← hk, ← hm, hget, hget]
    exact h _ _ hs

/-- The flags after a vertex. -/
theorem NoBare.vertex (h : NoBare D (A ++ a :: B)) (v : Vertex) :
    NoBare (TrivalentIsotopy.vertex A.length v D) (A ++ true :: true :: B) := by
  intro i j hij
  have hleg : ∀ l p up, edge (End.leg v.number l) p up ≠ (End.tangle i, [], End.tangle j) := by
    rintro l p (_ | _) h <;> cases h
  obtain ⟨⟨e, w, e'⟩, hs, he⟩ := List.mem_map.1 ((List.mem_cons.1 ((List.mem_cons.1
    hij).resolve_left fun h => hleg _ _ _ h.symm)).resolve_left fun h => hleg _ _ _ h.symm)
  have key : ∀ {e : End} {i}, (if e = End.tangle A.length then End.leg v.number 0 else
      e.map (fun i => if i < A.length then i else i + 1) id id) = End.tangle i →
      ∃ k, e = End.tangle k ∧ (A ++ true :: true :: B)[i]? = (A ++ a :: B)[k]? := fun {e i} h => by
    split_ifs at h with h1
    · cases h
    · obtain ⟨k, rfl, rfl⟩ := eq_tangle_of_map h
      refine ⟨k, rfl, ?_⟩
      have h2 : k ≠ A.length := fun e => h1 (e ▸ rfl)
      split_ifs with h3
      · rw [List.getElem?_append_left h3, List.getElem?_append_left h3]
      · obtain ⟨n, hn⟩ : ∃ n, k - A.length = n + 1 := ⟨k - A.length - 1, by omega⟩
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hn,
          show k + 1 - A.length = n + 2 by omega]
        rfl
  obtain ⟨k, rfl, hk⟩ := key (congrArg Prod.fst he)
  obtain ⟨m, rfl, hm⟩ := key (congrArg (fun s => s.2.2) he)
  obtain rfl : w = [] := congrArg (fun s => s.2.1) he
  rw [hk, hm]
  exact h _ _ hs

/-- The flags after a maximum, which closes no circle without marks when one of its two strands has
the flag `true`. -/
theorem NoBare.cap {A' B' : List (TangleEnd Label)} {x : TangleEnd Label} {V : List Vertex}
    (hD : HasSides D (A' ++ x.flip :: x :: B') V) (hA : A'.length = A.length)
    (h : NoBare D (A ++ a :: b :: B)) (hab : (a || b) = true) :
    NoBare ((contract A.length (A.length + 1) D).setLoops []) (A ++ B) ∧
      [] ∉ (contract A.length (A.length + 1) D).loops := by
  have h1 := hD.contract_eq
  have h2 := hD.perm_joined
  rw [hA] at h1 h2
  rw [h1]
  set φ := merge A.length
  have hx : ∀ e e', (e, [], e') ∈ (D.mapEnds φ).strands → ∃ s ∈ D.strands, φ s.1 = e ∧ s.2.1 = [] ∧
      φ s.2.2 = e' := fun e e' he => by
    obtain ⟨s, hs, h⟩ := List.mem_map.1 he
    exact ⟨s, hs, congrArg Prod.fst h, congrArg (fun s => s.2.1) h, congrArg (fun s => s.2.2) h⟩
  have hK : ∀ s ∈ D.strands, ∀ t ∈ D.strands, s.2.1 = [] → t.2.1 = [] → ∀ k m,
      φ s.1 = End.tangle k → φ t.2.2 = End.tangle m → φ s.2.2 = End.tangle A.length →
      φ t.1 = End.tangle A.length → False := by
    rintro ⟨e, _, e'⟩ hs ⟨f, _, f'⟩ ht rfl rfl k m hk hm hs' ht'
    obtain ⟨k, rfl, -⟩ := eq_tangle_of_map hk
    obtain ⟨m, rfl, -⟩ := eq_tangle_of_map hm
    have hc : ∀ i < (A' ++ x.flip :: x :: B').length, End.tangle i ∈ sides true D →
        End.tangle i ∉ sides false D := fun i hi h3 h4 => by
      have := hD.count_tangle hi
      have := List.one_le_count_iff.2 h3
      have := List.one_le_count_iff.2 h4
      omega
    have hlen : (A' ++ x.flip :: x :: B').length = A.length + B'.length + 2 := by simp [hA]; omega
    have hs1 : e' ∈ sides true D := List.mem_map_of_mem hs
    have ht1 : f ∈ sides false D := List.mem_map_of_mem ht
    rcases merge_eq.1 hs' with rfl | rfl <;> rcases merge_eq.1 ht' with rfl | rfl
    · exact hc _ (by omega) hs1 ht1
    · have h3 := (h _ _ hs).2
      have h4 := (h _ _ ht).1
      simp at h3 h4
      simp [h3, h4] at hab
    · have h3 := (h _ _ hs).2
      have h4 := (h _ _ ht).1
      simp at h3 h4
      simp [h3, h4] at hab
    · exact hc _ (by omega) hs1 ht1
  have hne : ∀ s ∈ (fuse (End.tangle A.length) (D.mapEnds φ)).strands,
      s.1 ≠ End.tangle A.length ∧ s.2.2 ≠ End.tangle A.length := by
    have h3 : ∀ b, End.tangle A.length ∉ sides b (fuse (End.tangle A.length) (D.mapEnds φ)) := by
      intro b h4
      have h5 := ((sides_fuse_perm (fun b => (h2 b).mem_iff.2 List.mem_cons_self) b).trans
        (h2 b)).cons_inv.mem_iff.1 h4
      rcases List.mem_append.1 h5 with h5 | h5
      · rcases List.mem_append.1 h5 with h5 | h5 <;>
          obtain ⟨c, ⟨h6, h7⟩, -⟩ := tangle_mem_rowSides.1 h5
        · rw [List.getElem?_eq_none (by omega)] at h7
          cases h7
        · omega
      · exact tangle_notMem_legs h5
    intro s hs
    have h4 : s.1 ∈ sides false _ := List.mem_map_of_mem hs
    have h5 : s.2.2 ∈ sides true _ := List.mem_map_of_mem hs
    exact ⟨fun e => h3 false (e ▸ h4), fun e => h3 true (e ▸ h5)⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (strandInto_isSome_iff.2
    ((h2 true).mem_iff.2 List.mem_cons_self))
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (strandFrom_isSome_iff.2
    ((h2 false).mem_iff.2 List.mem_cons_self))
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hy)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hz)
  have hs' : φ s.2.2 = End.tangle A.length := by simpa using List.find?_some hy
  have ht' : φ t.1 = End.tangle A.length := by simpa using List.find?_some hz
  have hloops : D.loops = [] := hD.loops
  -- the edges that are left as they are, and those that are joined
  have key : (∀ s' ∈ (fuse (End.tangle A.length) (D.mapEnds φ)).strands,
      s' ∈ (D.mapEnds φ).strands ∨ s' = (φ s.1, s.2.1 ++ t.2.1, φ t.2.2)) ∧
      [] ∉ (fuse (End.tangle A.length) (D.mapEnds φ)).loops := by
    by_cases hst : (φ s.1, s.2.1, φ s.2.2) = (φ t.1, t.2.1, φ t.2.2)
    · rw [fuse_of_eq hy (hst ▸ hz)]
      refine ⟨fun s' hs' => .inl (List.mem_of_mem_erase hs'), fun h3 => ?_⟩
      rcases List.mem_cons.1 h3 with h3 | h3
      · exact hK s hs s hs h3.symm h3.symm _ _ ((congrArg Prod.fst hst).trans ht') hs' hs'
          ((congrArg Prod.fst hst).trans ht')
      · have h4 : [] ∈ D.loops := h3
        rw [hloops] at h4
        cases h4
    · rw [fuse_of_ne hy hz hst]
      refine ⟨fun s' hs' => (List.mem_cons.1 hs').symm.imp_left fun h3 =>
        List.mem_of_mem_erase (List.mem_of_mem_erase h3), fun h3 => ?_⟩
      have h4 : [] ∈ D.loops := h3
      rw [hloops] at h4
      cases h4
  refine ⟨fun i j hij => ?_, key.2⟩
  obtain ⟨⟨e, w, e'⟩, hs0, h0⟩ := List.mem_map.1 hij
  obtain ⟨k, rfl, hk⟩ := eq_tangle_of_map (congrArg Prod.fst h0)
  obtain ⟨m, rfl, hm⟩ := eq_tangle_of_map (congrArg (fun s => s.2.2) h0)
  obtain rfl : w = [] := congrArg (fun s => s.2.1) h0
  have hn := hne _ hs0
  rcases key.1 _ hs0 with h3 | h3
  · obtain ⟨s0, h4, h5, h6, h7⟩ := hx _ _ h3
    have hget : ∀ {e k i}, φ e = End.tangle k → End.tangle k ≠ End.tangle A.length →
        shiftDown [A.length, A.length + 1] k = i →
        e = End.tangle k ∧ (A ++ B)[i]? = (A ++ a :: b :: B)[k]? := by
      rintro e k i h8 h9 rfl
      have h10 : e ≠ End.tangle (A.length + 1) := fun h => h9 (h8 ▸ merge_eq.2 (.inr h))
      obtain rfl : e = End.tangle k := (merge_of_ne h10).symm.trans h8
      have h11 : k ≠ A.length ∧ k ≠ A.length + 1 := ⟨fun h => h9 (h ▸ rfl), fun h => h10 (h ▸ rfl)⟩
      refine ⟨rfl, ?_⟩
      rw [shiftDown_pair]
      rcases Nat.lt_or_ge k A.length with h12 | h12
      · rw [if_neg (by omega), if_neg (by omega), List.getElem?_append_left (by omega),
          List.getElem?_append_left h12]
        rfl
      · rw [if_pos (by omega), if_pos (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_right h12, show k - A.length = k - (1 + 1) - A.length + 2 by omega]
        rfl
    obtain ⟨h8, h9⟩ := hget h5 hn.1 hk
    obtain ⟨h10, h11⟩ := hget h7 hn.2 hm
    rw [h9, h11]
    refine h _ _ ?_
    rw [← h8, ← h10, ← h6]
    exact h4
  · obtain ⟨h4, h5⟩ := List.append_eq_nil_iff.1 (congrArg (fun s => s.2.1) h3).symm
    exact (hK s hs t ht h4 h5 k m (congrArg Prod.fst h3).symm
      (congrArg (fun s => s.2.2) h3).symm hs' ht').elim

/-- A circle in an empty row is read as a closed component. -/
theorem readLayer_circle (k : ℕ) (L : List (Label × List Mark)) :
    readLayer 0 (readLayer 0 (Diagram.mk 0 [] 0 [] [] [], L) ([], Piece.cup (.loop k, true), []))
      ([], Piece.cap (.loop k, false), []) =
      (Diagram.mk 0 [] 0 [] [] [], (.loop k, []) :: L) := by
  rfl

variable {d : Diagram Bool} {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)}
  {row : List (Port × Bool)}

/-- The circles of a Gauss diagram are read as its closed components without crossings. -/
theorem read_circles : read [] (circles d) =
    (Diagram.mk 0 [] 0 [] [] [], (bareLoops d).reverse.map fun k => (.loop k, [])) := by
  have key : ∀ (L : List ℕ) (C : List (Label × List Mark)),
      (L.flatMap fun k => [([], Piece.cup (.loop k, true), []),
        ([], Piece.cap (.loop k, false), [])]).foldl (readLayer 0) (Diagram.mk 0 [] 0 [] [] [], C) =
      (Diagram.mk 0 [] 0 [] [] [], L.reverse.map (fun k => (.loop k, [])) ++ C) := by
    intro L
    induction L with
    | nil => intro C; rfl
    | cons k L ih =>
      intro C
      rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
        readLayer_circle, ih]
      simp
  exact (key _ _).trans (by simp)

/-- A word that draws a Gauss diagram closes no circles without crossings but those at its
beginning. -/
theorem Draws.noBare (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (h : Draws d w l row) : NoBare (read [] w).1 (row.map Prod.snd) ∧
      ∃ N, (∀ a ∈ N, a.2 ≠ []) ∧ (read [] w).2 = N ++ (read [] (TrivalentIsotopy.circles d)).2 := by
  have hlen : ∀ A : List (Port × Bool), (rowEnds d A).length = (A.map Prod.snd).length :=
    fun A => by simp
  have hread : ∀ w m, read [] (w ++ [m]) = readLayer 0 (read [] w) m :=
    fun _ _ => List.foldl_append
  induction h with
  | circles =>
    refine ⟨?_, [], by simp, by simp⟩
    rw [read_circles]
    intro i j hij
    cases hij
  | @cup w s A B p hp h ih =>
    obtain ⟨ih, N, hN, e⟩ := ih
    rw [hread]
    refine ⟨?_, N, hN, e⟩
    rw [List.map_append] at ih
    have := ih.cup (placeEnd d p).2
    rw [← hlen] at this
    simpa [readLayer, Piece.cup] using this
  | @cap w s A B p a b hab h ih =>
    obtain ⟨ih, N, hN, e⟩ := ih
    have h1 := hasSides_read (h.isPath hd hcap hwen)
    rw [rowEnds, List.map_append, List.map_cons, List.map_cons, placeEnd_across hd hwen
      (h.mem_ports hd hcap hwen (p, b) (by simp))] at h1
    rw [List.map_append] at ih
    obtain ⟨h2, h3⟩ := NoBare.cap h1 (hlen A) ih hab
    rw [hread]
    rw [← hlen] at h2 h3
    refine ⟨by simpa [readLayer, Piece.cap] using h2,
      (contract (rowEnds d A).length ((rowEnds d A).length + 1) (read [] w).1).loops.map
        ((placeEnd d p).1, ·) ++ N, fun x hx => ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        exact fun e => h3 (e ▸ hu)
      · exact hN x hx
    · simp [readLayer, Piece.cap, e]
  | @crossing w s A B c hc o i j a b hs h ih =>
    obtain ⟨ih, N, hN, e⟩ := ih
    rw [hread]
    refine ⟨?_, N, hN, e⟩
    rw [List.map_append] at ih
    have := ih.cross o (read [] w).1.chords.length
    rw [← hlen] at this
    simpa [readLayer, Piece.cross, NoBare] using this
  | @vertex w s A B v hv a h ih =>
    obtain ⟨ih, N, hN, e⟩ := ih
    rw [hread]
    refine ⟨?_, N, hN, e⟩
    rw [List.map_append] at ih
    have := ih.vertex (coupon d v)
    rw [← hlen] at this
    simpa [readLayer, Piece.node] using this

end RefinedNotions.TrivalentIsotopy
