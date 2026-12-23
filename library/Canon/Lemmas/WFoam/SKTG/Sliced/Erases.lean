/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Changes
import Canon.Lemmas.WFoam.SKTG.Sliced.Colours
import Canon.Lemmas.WFoam.SKTG.Sliced.EraseMark

/-!
# Slices that are replaced by others without some of the marks

Some moves of sliced diagrams remove crossings or minima. Then the pieces change as if the marks at
these crossings and minima were erased, and so does the Gauss diagram.

## Main definitions

* `WFoamB.SKTG.Sliced.Erases`: marks are erased from pieces, one after the other.
* `WFoamB.SKTG.Sliced.rest`: the pieces above a horizontal line.
* `WFoamB.SKTG.Sliced.erase`: the diagram without some marks.

## Main results

* `WFoamB.SKTG.Sliced.Erases.cross`: the pieces when a crossing is removed.
* `WFoamB.SKTG.Sliced.Marked.erase`, `WFoamB.SKTG.Sliced.Marked.exists_of_erases`: the Gauss
  diagrams without and with the marks.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*}

/-- Marks in a list are erased from pieces one after the other. -/
inductive Erases : List Mark → List (Port × Port) → List (Port × Port) → Prop
  | nil {Λ Λ' : List (Port × Port)} (h : Λ.Perm Λ') : Erases [] Λ Λ'
  | cons {Λ Λ' Ω : List (Port × Port)} {a : Foot} {x : Mark} {xs : List Mark}
      (h : Λ.Perm (piece a (.inl (x, !a.2)) :: Ω)) (ha : a.1 ≠ .inl (x, a.2))
      (h' : Erases xs (Ω.map (Prod.map (skip x a.2 a.1) (skip x a.2 a.1))) Λ') :
      Erases (x :: xs) Λ Λ'

/-- The pieces that a horizontal line meets or that lie above it, when `L` are their lower ends. -/
def rest (n : ℕ) (L : List Foot) (W : List (SimpleTangle I ℕ × ℕ)) : List (Port × Port) :=
  pieces L W ++ finish n (row L W)

variable {n : ℕ} {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)}

/-- A change of the places below changes the pieces above in the same way. -/
theorem rest_map {φ : Port → Port} (h : Fits L W) (h₀ : ∀ e, φ (.inr e) = .inr e)
    (h₁ : ∀ a ∈ W.flatMap coloured, ∀ b, φ (.inl (a.1, b)) = .inl (a.1, b)) :
    rest n (L.map (Prod.map φ id)) W = (rest n L W).map (Prod.map φ φ) := by
  obtain ⟨h2, h3⟩ := pieces_map h h₀ h₁
  rw [rest, rest, h2, h3, finish_map h₀, List.map_append]

/-- A mark is erased from a piece that a horizontal line meets. -/
theorem Erases.foot {P Q : List Foot} {a : Foot} {x : Mark} {xs : List Mark}
    {Γ Λ Λ' : List (Port × Port)} (h : Erases xs (Γ ++ rest n (P ++ a :: Q) W) Λ')
    (hΛ : Λ.Perm (piece a (.inl (x, !a.2)) ::
      (Γ ++ rest n (P ++ (.inl (x, a.2), a.2) :: Q) W)))
    (hW : Fits (P ++ (.inl (x, a.2), a.2) :: Q) W) (ha : a.1 ≠ .inl (x, a.2))
    (hΓ : .inl (x, a.2) ∉ places Γ) (hPQ : ∀ b ∈ P ++ Q, b.1 ≠ .inl (x, a.2))
    (hx : x ∉ (W.flatMap coloured).map Prod.fst) : Erases (x :: xs) Λ Λ' := by
  refine .cons hΛ ha ?_
  have h1 : ∀ {A : List Foot}, (∀ b ∈ A, b ∈ P ++ Q) →
      A.map (Prod.map (skip x a.2 a.1) id) = A := fun h =>
    map_eq_self fun b hb => Prod.ext (if_neg (hPQ b (h b hb))) rfl
  have h2 := rest_map (n := n) (φ := skip x a.2 a.1) hW (fun e => if_neg Sum.inr_ne_inl)
    fun b hb i => if_neg fun e => hx (by cases e; exact List.mem_map_of_mem hb)
  rw [List.map_append, map_skip hΓ, ← h2, List.map_append, List.map_cons,
    h1 fun b => List.mem_append_left _, h1 fun b => List.mem_append_right _]
  simpa [skip] using h

/-- The number of the simple tangle at which a mark stands. -/
def number : Port → Option ℕ :=
  Sum.elim (fun p => p.1.chord) fun _ => none

theorem ne_of_number {p : Port} {i : ℕ} (h : number p ≠ some i) {x : Mark} (hx : x.chord = some i)
    (k : Bool) : p ≠ .inl (x, k) := by
  rintro rfl
  exact h hx

/-- The marks at some simple tangles have the numbers of these tangles. -/
theorem notMem_coloured {i : ℕ} (h : i ∉ W.map Prod.snd) {x : Mark} (hx : x.chord = some i) :
    x ∉ (W.flatMap coloured).map Prod.fst := fun hm => h (by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.1 ha
  have := chord_of_mem_coloured ha
  rw [hx] at this
  cases this
  exact List.mem_map_of_mem hl)

/-- When both passages through a crossing are erased, the two strands exchange their places. -/
theorem Erases.cross {P Q : List Foot} {a b : Foot} {xs : List Mark} {Γ Λ' : List (Port × Port)}
    {p q : List (TangleEnd I)} {x y : TangleEnd I} {o : Bool} {i : ℕ}
    (h : Erases xs (Γ ++ rest n (P ++ b :: a :: Q) W) Λ') (hP : P.length = p.length)
    (hW : ∀ L : List Foot, L.map Prod.snd = (P ++ b :: a :: Q).map Prod.snd → Fits L W)
    (hΓ : ∀ r ∈ places Γ, number r ≠ some i) (hL : ∀ r ∈ P ++ b :: a :: Q, number r.1 ≠ some i)
    (hi : i ∉ W.map Prod.snd) : Erases (pieceMark o i :: pieceMark (!o) i :: xs)
      (Γ ++ rest n (P ++ a :: b :: Q) (((p, .inr (.inr (.inr (x, y, o))), q), i) :: W)) Λ' := by
  have hc := chord_pieceMark
  have h1 := List.forall_mem_append.1 hL
  have h2 := List.forall_mem_cons.1 h1.2
  have h3 := List.forall_mem_cons.1 h2.2
  have h4 : ∀ k k', (.inl (pieceMark (!o) i, k) : Port) ≠ .inl (pieceMark o i, k') :=
    fun k k' e => by simp [pieceMark_eq_iff] at e
  refine Erases.foot (P := P ++ [(.inl (pieceMark (!o) i, b.2), b.2)]) (Q := Q) (a := a) (n := n)
    (W := W) (Γ := piece b (.inl (pieceMark (!o) i, !b.2)) :: Γ) ?_ ?_ (hW _ (by simp))
    (ne_of_number h3.1 (hc _ _) _) ?_ ?_ (notMem_coloured hi (hc _ _))
  · refine Erases.foot (P := P) (Q := a :: Q) (a := b) (Γ := Γ) (n := n) (W := W) h (by simp)
      (hW _ (by simp)) (ne_of_number h2.1 (hc _ _) _) (fun hm => hΓ _ hm (hc _ _)) ?_
      (notMem_coloured hi (hc _ _))
    exact fun c hc' => ne_of_number (hL c (by simp at hc' ⊢; tauto)) (hc _ _) _
  · rw [rest, pieces_of_length hP, row_of_length hP]
    simp only [ending, feet, rest, List.append_assoc, List.cons_append, List.nil_append]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  · rw [places_cons, List.mem_cons, List.mem_cons, not_or, not_or]
    refine ⟨fun e => ?_, fun e => ?_, fun hm => hΓ _ hm (hc _ _)⟩ <;> unfold piece at e <;>
      split_ifs at e
    exacts [ne_of_number h2.1 (hc _ _) _ e.symm, h4 _ _ e.symm, h4 _ _ e.symm,
      ne_of_number h2.1 (hc _ _) _ e.symm]
  · intro c hc'
    rw [List.append_assoc, List.mem_append, List.cons_append, List.mem_cons] at hc'
    rcases hc' with hc' | rfl | hc'
    exacts [ne_of_number (h1.1 c hc') (hc _ _) _, h4 _ _, ne_of_number (h3.2 c hc') (hc _ _) _]

section Diagrams

variable {σ : Type} {D D' : Diagram σ} {xs : List Mark} {Λ Λ' : List (Port × Port)}

theorem inl_mem_places_links {x : Mark} {k : Bool} :
    .inl (x, k) ∈ places (SKTG.links D) ↔ x ∈ D.marks := by
  refine (links_places_perm D).mem_iff.trans ?_
  cases k <;> simp

/-- A piece of an edge leaves a mark, or arrives at one. -/
theorem ne_of_mem_wordLinks {a b : Port} {w : List Mark} (ha : ∀ x, a ≠ .inl (x, false))
    (hb : ∀ x, b ≠ .inl (x, true)) {l : Port × Port} (hl : l ∈ wordLinks a w b) (x : Mark) :
    l.1 ≠ .inl (x, false) ∧ l.2 ≠ .inl (x, true) := by
  induction w generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.1 hl
    exact ⟨ha x, hb x⟩
  | cons y w ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨ha x, by simp⟩
    · exact ih (by simp) hl

/-- A piece of a diagram leaves a mark, or arrives at one. -/
theorem ne_of_mem_links {l : Port × Port} (hl : l ∈ SKTG.links D) (x : Mark) :
    l.1 ≠ .inl (x, false) ∧ l.2 ≠ .inl (x, true) := by
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨s, -, hl⟩ := List.mem_flatMap.1 hl
    exact ne_of_mem_wordLinks (by simp) (by simp) hl x
  · obtain ⟨w, -, hl⟩ := List.mem_flatMap.1 hl
    rcases w with - | ⟨y, w⟩
    · cases hl
    · exact ne_of_mem_wordLinks (by simp) (by simp) hl x

theorem marks_mapWords_filter (P : Mark → Bool) (D : Diagram σ) :
    (D.mapWords (List.filter P)).marks = D.marks.filter P :=
  marks_filterWords P D

/-- The pieces still join every place once when marks are erased. -/
theorem nodup_places_filter (hn : (places (SKTG.links D)).Nodup) (P : Mark → Bool) :
    (places (SKTG.links (D.mapWords (List.filter P)))).Nodup := by
  refine (links_places_perm _).nodup_iff.2
    (List.Nodup.sublist ?_ ((links_places_perm D).nodup_iff.1 hn))
  rw [marks_mapWords_filter, mapWords_eq_reword, strandEnds_reword]
  exact (List.filter_sublist.flatMap _).append_left _

/-- The diagram without the marks in a list. -/
def erase (xs : List Mark) (D : Diagram σ) : Diagram σ :=
  D.mapWords (List.filter fun x => decide (x ∉ xs))

theorem erase_nil (D : Diagram σ) : erase [] D = D :=
  mapWords_eq_self fun _ _ => by simp

theorem erase_cons (x : Mark) (xs : List Mark) (D : Diagram σ) :
    erase (x :: xs) D = erase xs (D.mapWords (List.filter (· ≠ x))) := by
  unfold erase
  rw [mapWords_mapWords]
  congr 1
  funext w
  rw [Function.comp_apply, List.filter_filter]
  simp [Bool.and_comm]

/-- The pieces of a diagram from which marks are erased. -/
theorem Erases.links (h : Erases xs Λ Λ') (hD : (SKTG.links D).Perm Λ)
    (hn : (places (SKTG.links D)).Nodup) : (SKTG.links (erase xs D)).Perm Λ' := by
  induction h generalizing D with
  | nil h =>
    rw [erase_nil]
    exact hD.trans h
  | cons h ha _ ih =>
    rw [erase_cons]
    exact ih (links_erase hn (hD.trans h) ha) (nodup_places_filter hn _)

/-- Marks are put on the pieces of a diagram. -/
theorem Erases.exists (h : Erases xs Λ Λ') (hD : (SKTG.links D).Perm Λ)
    (hn : (places (SKTG.links D)).Nodup) (hD' : (SKTG.links D').Perm Λ') :
    ∃ D₁ : Diagram σ, erase xs D₁ = D' ∧ (SKTG.links D₁).Perm Λ := by
  induction h generalizing D with
  | nil h => exact ⟨D', erase_nil D', hD'.trans h.symm⟩
  | @cons Λ Λ' Ω a x xs h ha _ ih =>
    have h1 := links_erase hn (hD.trans h) ha
    obtain ⟨D₂, h2, h3⟩ := ih h1 (nodup_places_filter hn _) hD'
    have hx : x ∉ D₂.marks := fun hx => by
      have := ((h3.trans h1.symm).flatMap_right _).subset (inl_mem_places_links (k := true).2 hx)
      rw [← places, inl_mem_places_links, marks_mapWords_filter] at this
      simp at this
    have hp := (hD.trans h).flatMap_right fun l : Port × Port => [l.1, l.2]
    have hm := (hD.trans h).symm.subset List.mem_cons_self
    have h4 := exists_links_insert h3 hx (hp.nodup_iff.1 hn) (fun l hl => ne_of_mem_links
      ((hD.trans h).symm.subset (List.mem_cons_of_mem _ hl)) x) ?_
    · obtain ⟨D₁, h5, h6⟩ := h4
      exact ⟨D₁, by rw [erase_cons, h5, h2], h6.trans h.symm⟩
    · have h5 : .inl (x, a.2) ∈ places (piece a (.inl (x, !a.2)) :: Ω) := hp.subset
        (inl_mem_places_links.2 (inl_mem_places_links.1 (mem_places.2 ⟨_, hm, by
          unfold piece; split_ifs; exacts [.inr rfl, .inl rfl]⟩)))
      rw [places_cons, List.mem_cons, List.mem_cons] at h5
      refine (h5.resolve_left ?_).resolve_left ?_ <;> unfold piece <;> split_ifs <;>
        first | exact ha.symm | simp [*]

/-- Every closed component keeps a mark. -/
theorem Erases.nil_notMem (h : Erases xs Λ Λ') (hD : (SKTG.links D).Perm Λ)
    (hn : (places (SKTG.links D)).Nodup) (h0 : [] ∉ D.loops) : [] ∉ (erase xs D).loops := by
  induction h generalizing D with
  | nil h => rwa [erase_nil]
  | @cons Λ Λ' Ω a x xs h ha _ ih =>
    rw [erase_cons]
    refine ih (links_erase hn (hD.trans h) ha) (nodup_places_filter hn _) fun h1 => ?_
    obtain ⟨w, hw, h2⟩ := List.mem_map.1 h1
    refine singleton_notMem hn (hD.trans h) ha ?_
    have h3 : ∀ y ∈ w, y = x := by simpa using List.filter_eq_nil_iff.1 h2
    have h4 := (List.nodup_flatten.1 (nodup_marks_of_places hn)).1 w (List.mem_append_right _ hw)
    rcases w with - | ⟨y, - | ⟨z, w⟩⟩
    · exact absurd hw h0
    · exact h3 y List.mem_cons_self ▸ hw
    · exact absurd ((h3 y (by simp)).trans (h3 z (by simp)).symm)
        fun e => (List.nodup_cons.1 h4).1 (e ▸ List.mem_cons_self)

end Diagrams

variable {bot top : ℕ → List (TangleEnd I)} {n : ℕ} {vs : List Bool} {c : List I}
  {s t : List (TangleEnd I)} {σ : ℕ → Bool} {W W' : List (SimpleTangle I ℕ × ℕ)}
  {D D' : Diagram Bool} {xs : List Mark}

/-- **The Gauss diagram after some marks are removed** from a sliced diagram. -/
theorem Marked.erase (h : Marked n vs c s σ W D) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (hW : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) {k : ℕ}
    (hv : (nodes W).Perm (List.range k))
    (hE : Erases xs (rest s.length (start s) W) (rest s.length (start s) W'))
    (hc : ∀ a ∈ W.flatMap coloured, a.1 ∉ xs → a ∈ W'.flatMap coloured)
    (hn : (W'.map Prod.snd).Nodup) (hs : signs W' ⊆ signs W) :
    Marked n vs c s σ W' (Sliced.erase xs D) := by
  have hF := (fits_of_isPath hbot htop hW (map_snd_start s)).1
  have hp := (perm_places h.links).nodup_iff.2 (nodup_places hF h.nodup hv)
  have h1 := h.forall_mem hbot htop hW
  refine ⟨h.ends, h.vertices, h.caps, hE.links h.links hp, ?_, hn, fun a ha => h.sign a (hs ha)⟩
  obtain ⟨h2, h3⟩ := (List.forall₂_and_left _ _).1 h1
  have h4 := hE.nil_notMem h.links hp fun h0 => h2 _ h0 rfl
  have h5 : List.Forall₂ (fun w i => w.filter (fun x => decide (x ∉ xs)) ≠ [] ∧
      ∀ x ∈ w, (x, i) ∈ W.flatMap coloured) D.loops c :=
    (List.forall₂_and_left _ _).2 ⟨fun w hw e => h4 (List.mem_map.2 ⟨w, hw, e⟩), h3⟩
  refine List.forall₂_map_left_iff.2 (h5.imp fun w i hw => ?_)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hw.1
  have := List.mem_filter.1 hx
  exact ⟨x, hx, hc _ (hw.2 x this.1) (of_decide_eq_true this.2)⟩

/-- **The Gauss diagram before some marks are removed** from a sliced diagram. -/
theorem Marked.exists_of_erases (h : Marked n vs c s σ W' D') (hF : Fits (start s) W)
    (hn : (W.map Prod.snd).Nodup) {k : ℕ} (hv : (nodes W).Perm (List.range k))
    (hσ : ∀ a ∈ signs W, σ a.1 = a.2)
    (hE : Erases xs (rest s.length (start s) W) (rest s.length (start s) W'))
    (hc : W'.flatMap coloured ⊆ W.flatMap coloured) :
    ∃ D, Sliced.erase xs D = D' ∧ Marked n vs c s σ W D := by
  obtain ⟨_, D₀, h0, -⟩ := exists_marked hF hn hv hσ n vs []
  obtain ⟨D, rfl, h1⟩ := hE.exists h0.links ((perm_places h0.links).nodup_iff.2
    (nodup_places hF hn hv)) h.links
  refine ⟨D, rfl, h.ends, h.vertices, h.caps, h1, ?_, hn, hσ⟩
  refine (List.forall₂_map_left_iff.1 h.loops).imp fun w i hw => ?_
  obtain ⟨x, hx, hi⟩ := hw
  exact ⟨x, (List.mem_filter.1 hx).1, hc hi⟩

end WFoamB.SKTG.Sliced
