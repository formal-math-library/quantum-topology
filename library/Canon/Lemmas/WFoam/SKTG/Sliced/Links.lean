/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Isotopy.Weave

/-!
# A Gauss diagram is determined by its pieces

The marks on the edges and closed components of a Gauss diagram cut them into pieces, and each piece
joins two places. The pieces determine the diagram, up to the starting points of its closed
components, and pieces that join every place once belong to a diagram.

## Main definitions

* `WFoamB.SKTG.places`: the places that pieces join.

## Main results

* `WFoamB.SKTG.strands_subset_of_links`, `WFoamB.SKTG.exists_loop_of_links`: the edges and closed
  components are determined by the pieces.
* `WFoamB.SKTG.exists_links`: there is a diagram with given pieces.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

variable {σ τ : Type} {D : Diagram σ} {D' : Diagram τ}

theorem map_eq_self {α : Type*} {f : α → α} {l : List α} (h : ∀ a ∈ l, f a = a) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id' l)

/-- The pieces of a word before and after one of its marks. -/
theorem wordLinks_append (a b : Port) (u v : List Mark) (x : Mark) :
    wordLinks a (u ++ x :: v) b =
      wordLinks a u (.inl (x, false)) ++ wordLinks (.inl (x, true)) v b := by
  induction u generalizing a with
  | nil => rfl
  | cons y u ih => simp [wordLinks, ih]

/-- The pieces along a word determine it. -/
theorem wordLinks_eq {Λ : List (Port × Port)}
    (hΛ : ∀ {p q q'}, (p, q) ∈ Λ → (p, q') ∈ Λ → q = q') {a b b' : Port} {w w' : List Mark}
    (h : wordLinks a w b ⊆ Λ) (h' : wordLinks a w' b' ⊆ Λ)
    (hb : ∀ x ∈ w', b ≠ .inl (x, false)) (hb' : ∀ x ∈ w, b' ≠ .inl (x, false)) :
    w = w' ∧ b = b' := by
  induction w generalizing a w' with
  | nil =>
    cases w' with
    | nil => exact ⟨rfl, hΛ (h List.mem_cons_self) (h' List.mem_cons_self)⟩
    | cons y w' =>
      exact absurd (hΛ (h List.mem_cons_self) (h' List.mem_cons_self)) (hb y List.mem_cons_self)
  | cons x w ih =>
    cases w' with
    | nil =>
      exact absurd (hΛ (h' List.mem_cons_self) (h List.mem_cons_self)) (hb' x List.mem_cons_self)
    | cons y w' =>
      obtain rfl : x = y := congrArg Prod.fst
        (Sum.inl.inj (hΛ (h List.mem_cons_self) (h' List.mem_cons_self)))
      obtain ⟨rfl, e⟩ := ih (fun _ hl => h (List.mem_cons_of_mem _ hl))
        (fun _ hl => h' (List.mem_cons_of_mem _ hl)) (fun z hz => hb z (List.mem_cons_of_mem _ hz))
        fun z hz => hb' z (List.mem_cons_of_mem _ hz)
      exact ⟨rfl, e⟩

/-- The pieces of a closed component, read from any of its marks. -/
theorem wordLinks_subset_links {u v : List Mark} {x : Mark} (h : u ++ x :: v ∈ D.loops) :
    wordLinks (.inl (x, true)) (v ++ u) (.inl (x, false)) ⊆ links D := by
  intro l hl
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h, ?_⟩)
  rcases u with - | ⟨y, u⟩
  · simpa using hl
  · rw [wordLinks_append] at hl
    show l ∈ wordLinks _ (u ++ x :: v) _
    rw [wordLinks_append]
    exact (List.mem_append.1 hl).elim (List.mem_append_right _) (List.mem_append_left _)

/-- Where the pieces of an edge start. -/
theorem fst_of_mem_wordLinks {a b : Port} {w : List Mark} {l : Port × Port}
    (hl : l ∈ wordLinks a w b) : l.1 = a ∨ ∃ u x v, w = u ++ x :: v ∧ l.1 = .inl (x, true) := by
  induction w generalizing a with
  | nil => exact .inl (congrArg Prod.fst (List.mem_singleton.1 hl))
  | cons x w ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · exact .inl rfl
    · rcases ih hl with h | ⟨u, y, v, rfl, h⟩
      · exact .inr ⟨[], x, w, rfl, h⟩
      · exact .inr ⟨x :: u, y, v, rfl, h⟩

/-- The pieces of the rest of an edge or closed component, after the place where one of its pieces
starts. -/
theorem exists_of_mem_links {l : Port × Port} (hl : l ∈ links D) :
    (∃ s ∈ D.strands, l.1 = .inr s.1) ∨
      (∃ s ∈ D.strands, ∃ u x v, s.2.1 = u ++ x :: v ∧ l.1 = .inl (x, true)) ∨
        ∃ u x v, u ++ x :: v ∈ D.loops ∧ l.1 = .inl (x, true) := by
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨s, hs, hl⟩ := List.mem_flatMap.1 hl
    exact (fst_of_mem_wordLinks hl).imp (fun h => ⟨s, hs, h⟩) fun h => .inl ⟨s, hs, h⟩
  · obtain ⟨w, hw, hl⟩ := List.mem_flatMap.1 hl
    rcases w with - | ⟨x, w⟩
    · cases hl
    · rcases fst_of_mem_wordLinks hl with h | ⟨u, y, v, rfl, h⟩
      · exact .inr (.inr ⟨[], x, w, hw, h⟩)
      · exact .inr (.inr ⟨x :: u, y, v, hw, h⟩)

/-- The places that pieces join. -/
def places (L : List (Port × Port)) : List Port :=
  L.flatMap fun l => [l.1, l.2]

theorem places_cons (l : Port × Port) (L : List (Port × Port)) :
    places (l :: L) = l.1 :: l.2 :: places L :=
  rfl

theorem mem_places {p : Port} {L : List (Port × Port)} :
    p ∈ places L ↔ ∃ l ∈ L, p = l.1 ∨ p = l.2 := by
  simp [places]

theorem perm_places {L L' : List (Port × Port)} (h : L.Perm L') : (places L).Perm (places L') :=
  h.flatMap_right _

/-- Pieces that join different places have no place in common. -/
theorem eq_of_places_nodup {L : List (Port × Port)} (h : (places L).Nodup) {l l' : Port × Port}
    (hl : l ∈ L) (hl' : l' ∈ L) {p : Port} (hp : p = l.1 ∨ p = l.2) (hp' : p = l'.1 ∨ p = l'.2) :
    l = l' := by
  by_contra hne
  have : Std.Symm (Function.onFun (List.Disjoint (α := Port)) fun l : Port × Port => [l.1, l.2]) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hd := (List.nodup_flatMap.1 h).2.forall hl hl' hne
  exact hd (a := p) (by simpa using hp) (by simpa using hp')

/-- A piece starts where a word starts. -/
theorem exists_mem_wordLinks (a b : Port) (w : List Mark) : ∃ q, (a, q) ∈ wordLinks a w b := by
  cases w with
  | nil => exact ⟨b, List.mem_cons_self⟩
  | cons x w => exact ⟨_, List.mem_cons_self⟩

/-- The edges of a diagram are determined by its pieces. -/
theorem strands_subset_of_links (h : links D ⊆ links D') (hn : (places (links D')).Nodup) :
    D.strands ⊆ D'.strands := by
  rintro ⟨a, w, b⟩ hs
  have hw : wordLinks (.inr a) w (.inr b) ⊆ links D' := fun l hl =>
    h (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hs, hl⟩))
  obtain ⟨q, hq⟩ := exists_mem_wordLinks (.inr a) (.inr b) w
  rcases exists_of_mem_links (hw hq) with ⟨⟨a', w', b'⟩, hs', e⟩ | ⟨s, hs', u, x, v, -, e⟩ |
    ⟨u, x, v, -, e⟩
  · cases e
    obtain ⟨rfl, e⟩ := wordLinks_eq (fun hl hl' => congrArg Prod.snd
      (eq_of_places_nodup hn hl hl' (.inl rfl) (.inl rfl))) hw
      (fun l hl => List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hs', hl⟩))
      (fun _ _ => Sum.inr_ne_inl) fun _ _ => Sum.inr_ne_inl
    cases e
    exact hs'
  · cases e
  · cases e

/-- A diagram whose pieces join every place once has every mark once. -/
theorem nodup_marks_of_places (h : (places (links D)).Nodup) : D.marks.Nodup :=
  (List.nodup_flatMap.1 (List.nodup_append.1 ((links_places_perm D).nodup_iff.1 h)).2.1).2.imp
    fun {x y} h => by
      rintro rfl
      exact h (a := .inl (x, false)) List.mem_cons_self List.mem_cons_self

/-- The closed components of a diagram are determined by its pieces, up to their starting
points. -/
theorem exists_loop_of_links (h : links D ⊆ links D') (hn : (places (links D')).Nodup)
    (hD : D.marks.Nodup) {w : List Mark} (hw : w ∈ D.loops) (h0 : w ≠ []) :
    ∃ w' ∈ D'.loops, w ~r w' := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h0
  have hx : x ∉ t := (List.nodup_cons.1 ((List.nodup_flatten.1 hD).1 _
    (List.mem_append_right _ hw))).1
  have ht : wordLinks (.inl (x, true)) t (.inl (x, false)) ⊆ links D' := fun l hl =>
    h (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hw, hl⟩))
  have hne : ∀ {L : List Mark}, x ∉ L → ∀ y ∈ L,
      (Sum.inl (x, false) : Port) ≠ Sum.inl (y, false) := fun hx y hy e => by
    cases e
    exact hx hy
  have hD' := (List.nodup_flatten.1 (nodup_marks_of_places hn)).1
  have hΛ : ∀ {p q q' : Port}, (p, q) ∈ links D' → (p, q') ∈ links D' → q = q' := fun hl hl' =>
    congrArg Prod.snd (eq_of_places_nodup hn hl hl' (.inl rfl) (.inl rfl))
  obtain ⟨q, hq⟩ := exists_mem_wordLinks (.inl (x, true)) (.inl (x, false)) t
  rcases exists_of_mem_links (ht hq) with ⟨s, hs', e⟩ | ⟨s, hs, u, y, v, e', e⟩ |
    ⟨u, y, v, hs, e⟩
  · cases e
  · cases e
    have hv : wordLinks (.inl (x, true)) v (.inr s.2.2) ⊆ links D' := fun l hl => by
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, ?_⟩)
      rw [e', wordLinks_append]
      exact List.mem_append_right _ hl
    have hxv : x ∉ v := by
      have := hD' _ (List.mem_append_left _ (List.mem_map_of_mem hs))
      rw [e'] at this
      exact (List.nodup_cons.1 (List.nodup_append.1 this).2.1).1
    cases (wordLinks_eq hΛ ht hv (hne hxv) fun _ _ => Sum.inr_ne_inl).2
  · cases e
    have hxv : x ∉ v ++ u := fun h => (List.nodup_cons.1 (List.perm_middle.nodup_iff.1
      (hD' _ (List.mem_append_right _ hs)))).1 (List.perm_append_comm.mem_iff.1 h)
    obtain ⟨rfl, -⟩ := wordLinks_eq hΛ ht (wordLinks_subset_links hs) (hne hxv) (hne hx)
    exact ⟨_, hs, List.isRotated_append (l := x :: v) (l' := u)⟩

/-- The place of a piece in a word, and the pieces after a mark is inserted there. -/
theorem exists_cut {a b p q : Port} {w : List Mark} (h : (p, q) ∈ wordLinks a w b) :
    ∃ u v X Y, w = u ++ v ∧ wordLinks a w b = X ++ (p, q) :: Y ∧ ∀ x,
      wordLinks a (u ++ x :: v) b = X ++ (p, .inl (x, false)) :: (.inl (x, true), q) :: Y := by
  induction w generalizing a with
  | nil =>
    cases List.mem_singleton.1 h
    exact ⟨[], [], [], [], rfl, rfl, fun _ => rfl⟩
  | cons y w ih =>
    rcases List.mem_cons.1 h with h | h
    · cases h
      exact ⟨[], y :: w, [], _, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨u, v, X, Y, rfl, h1, h2⟩ := ih h
      exact ⟨y :: u, v, (a, .inl (y, false)) :: X, Y, rfl, congrArg _ h1,
        fun x => congrArg _ (h2 x)⟩

/-- A new mark can be put on any piece of a diagram. -/
theorem exists_insert {p q : Port} {R : List (Port × Port)} (h : (links D).Perm ((p, q) :: R))
    {x : Mark} (hx : x ∉ D.marks) : ∃ D' : Diagram σ, D'.mapWords (List.filter (· ≠ x)) = D ∧
      (links D').Perm ((p, .inl (x, false)) :: (.inl (x, true), q) :: R) := by
  have hD : D.mapWords (List.filter (· ≠ x)) = D := mapWords_eq_self fun w hw =>
    List.filter_eq_self.2 fun y hy => decide_eq_true fun e => hx (e ▸ mem_marks_of_mem_words hw hy)
  have key : ∀ {A B : List (Port × Port)}, (A ++ (p, q) :: B).Perm ((p, q) :: R) →
      (A ++ (p, .inl (x, false)) :: (.inl (x, true), q) :: B).Perm
        ((p, .inl (x, false)) :: (.inl (x, true), q) :: R) := fun h =>
    List.perm_middle.trans ((List.perm_middle.trans
      ((List.perm_middle.symm.trans h).cons_inv.cons _)).cons _)
  rcases List.mem_append.1 (h.symm.subset List.mem_cons_self) with hm | hm
  · obtain ⟨s, hs, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨u, v, X, Y, e, h1, h2⟩ := exists_cut hm
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
    refine ⟨D.setStrands (A ++ (s.1, u ++ x :: v, s.2.2) :: B), ?_, ?_⟩
    · conv_rhs => rw [← hD]
      simp [mapWords, setStrands, setLoops, hAB, e]
    · have := key (A := links (σ := σ) (mk 0 [] 0 A [] []) ++ X)
        (B := Y ++ (links (σ := σ) (mk 0 [] 0 B D.loops [])))
      simp only [links, setStrands, strands_mk, loops_mk, hAB, h1, h2, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
        List.cons_append] at this h ⊢
      exact this h
  · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨y, w, rfl⟩ : ∃ y t, w = y :: t := by
      rcases w with - | ⟨y, t⟩
      exacts [absurd hm List.not_mem_nil, ⟨y, t, rfl⟩]
    obtain ⟨u, v, X, Y, e, h1, h2⟩ := exists_cut hm
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hw
    refine ⟨D.setLoops (A ++ (y :: (u ++ x :: v)) :: B), ?_, ?_⟩
    · conv_rhs => rw [← hD]
      simp [mapWords, setStrands, setLoops, hAB, e, List.filter_cons]
    · have := key (A := links (σ := σ) (mk 0 [] 0 D.strands A []) ++ X)
        (B := Y ++ (links (σ := σ) (mk 0 [] 0 [] B [])))
      simp only [links, setLoops, strands_mk, loops_mk, hAB, h1, h2, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_assoc,
        List.cons_append] at this h ⊢
      exact this h

/-- Pieces that join ends are edges without marks. -/
theorem exists_strands_of_forall {Λ : List (Port × Port)} (h : ∀ x, .inl x ∉ places Λ) :
    ∃ S : List Strand, S.flatMap (fun s => wordLinks (.inr s.1) s.2.1 (.inr s.2.2)) = Λ := by
  induction Λ with
  | nil => exact ⟨[], rfl⟩
  | cons l Λ ih =>
    simp only [places_cons, List.mem_cons, not_or] at h
    obtain ⟨S, rfl⟩ := ih fun x => (h x).2.2
    obtain ⟨a | a, b | b⟩ := l
    exacts [absurd rfl (h a).1, absurd rfl (h a).1, absurd rfl (h b).2.1, ⟨(a, [], b) :: S, rfl⟩]

/-- **There is a diagram with given pieces** when these join every place once, have their marks in
the right direction and meet the two sides of every mark. -/
theorem exists_links (n : ℕ) (vs : List Bool) (cs : List σ) {Λ : List (Port × Port)}
    (hn : (places Λ).Nodup) (hd : ∀ l ∈ Λ, ∀ x, l.1 ≠ .inl (x, false) ∧ l.2 ≠ .inl (x, true))
    (hp : ∀ x, .inl (x, true) ∈ places Λ ↔ .inl (x, false) ∈ places Λ) :
    ∃ D : Diagram σ, D.ends = n ∧ D.vertices = vs ∧ D.caps = 0 ∧ D.chords = cs ∧
      (links D).Perm Λ ∧ [] ∉ D.loops := by
  induction hm : Λ.length using Nat.strong_induction_on generalizing Λ with
  | _ m ih =>
  by_cases hx : ∃ x, .inl (x, false) ∈ places Λ
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨⟨p, _⟩, h0, e⟩ := mem_places.1 hx
    obtain rfl := e.resolve_left (hd _ h0 x).1.symm
    have hR := List.perm_cons_erase h0
    set R := Λ.erase _
    have hd₁ := fun l hl => hd l (hR.symm.subset (List.mem_cons_of_mem _ hl))
    have hp₁ := hp
    simp only [(perm_places hR).mem_iff, (perm_places hR).nodup_iff, places_cons, List.nodup_cons,
      List.mem_cons, not_or] at hn hp₁
    by_cases hpx : p = .inl (x, true)
    · subst hpx
      obtain ⟨D, h2, h3, h4, h5, h6, h7⟩ := ih R.length (by simp [← hm, hR.length_eq]) hn.2.2 hd₁
        (fun y => by
          by_cases hy : y = x
          · subst hy
            exact iff_of_false hn.1.2 hn.2.1
          · simpa [hy] using hp₁ y) rfl
      exact ⟨D.setLoops ([x] :: D.loops), h2, h3, h4, h5,
        List.perm_middle.trans ((h6.cons _).trans hR.symm), by simpa using h7⟩
    · obtain ⟨⟨_, q⟩, hq, e⟩ := mem_places.1
        (((hp₁ x).2 (.inr (.inl rfl))).resolve_left (Ne.symm hpx) |>.resolve_left (by simp))
      obtain rfl := e.resolve_right (hd₁ _ hq x).2.symm
      have hS := List.perm_cons_erase hq
      set S := R.erase _
      simp only [(perm_places hS).mem_iff, (perm_places hS).nodup_iff, places_cons, List.nodup_cons,
        List.mem_cons, not_or] at hn hp₁
      obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, n11⟩ := hn
      have hx₁ : .inl (x, true) ∉ places ((p, q) :: S) := by
        simp [places_cons, Ne.symm n2, n8, n9]
      have hx₂ : .inl (x, false) ∉ places ((p, q) :: S) := by
        simp [places_cons, Ne.symm n1, n6, n7]
      obtain ⟨D, h2, h3, h4, h5, h6, h7⟩ := ih (S.length + 1)
        (by simp [← hm, hR.length_eq, hS.length_eq]) (Λ := (p, q) :: S)
        (by simp [places_cons, n3, n4, n10, n11])
        (List.forall_mem_cons.2 ⟨fun y => ⟨(hd _ h0 y).1, (hd₁ _ hq y).2⟩,
          fun l hl => hd₁ l (hS.symm.subset (List.mem_cons_of_mem _ hl))⟩) (fun y => by
          by_cases hy : y = x
          · subst hy
            exact iff_of_false hx₁ hx₂
          · simpa [places_cons, hy] using hp₁ y) rfl
      obtain ⟨D', hD', h8⟩ := exists_insert h6 (x := x) fun h => hx₁
        ((perm_places h6).subset ((links_places_perm D).symm.subset (List.mem_append_right _
          (List.mem_flatMap.2 ⟨x, h, by simp⟩))))
      exact ⟨D', h2 ▸ hD' ▸ rfl, h3 ▸ hD' ▸ rfl, h4 ▸ hD' ▸ rfl, h5 ▸ hD' ▸ rfl,
        h8.trans ((hS.symm.cons _).trans hR.symm),
        fun h => h7 (hD' ▸ List.mem_map.2 ⟨[], h, rfl⟩)⟩
  · obtain ⟨S, hS⟩ := exists_strands_of_forall (Λ := Λ) fun x h => hx ⟨x.1, by
      obtain ⟨x, - | -⟩ := x
      exacts [h, (hp x).1 h]⟩
    exact ⟨mk n vs 0 S [] cs, rfl, rfl, rfl, rfl, .of_eq ((List.append_nil _).trans hS),
      List.not_mem_nil⟩

end WFoamB.SKTG
