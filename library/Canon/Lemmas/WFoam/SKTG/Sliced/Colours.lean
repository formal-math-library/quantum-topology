/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Exists

/-!
# The colours of the closed components of a sliced diagram

The strands of a sliced diagram are coloured. All marks on one closed component of its Gauss diagram
belong to strands of the same colour.

## Main result

* `WFoamB.SKTG.Sliced.Marked.forall_mem`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot top : ℕ → List (TangleEnd I)} {S : List (Mark × I)}

/-- A place at a mark whose strand has the colour `i`, or another place. -/
def Tinted (S : List (Mark × I)) (p : Port) (i : I) : Prop :=
  ∀ x k, p = .inl (x, k) → (x, i) ∈ S

theorem tinted_inl {x : Mark} {k : Bool} {i : I} : Tinted S (.inl (x, k)) i ↔ (x, i) ∈ S :=
  ⟨fun h => h x k rfl, fun h y k' e => by cases e; exact h⟩

theorem tinted_inr (e : End) (i : I) : Tinted S (.inr e) i := fun _ _ h => by cases h

/-- A piece between places of one colour. -/
theorem tinted_piece {a : Foot} {q : Port} {i : I} (ha : Tinted S a.1 i) (hq : Tinted S q i) :
    ∃ i, Tinted S (piece a q).1 i ∧ Tinted S (piece a q).2 i := by
  unfold piece
  split_ifs
  exacts [⟨i, ha, hq⟩, ⟨i, hq, ha⟩]

theorem exists_append_of_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} {u v : List β}
    (h : List.Forall₂ R l (u ++ v)) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ List.Forall₂ R l₁ u ∧ List.Forall₂ R l₂ v :=
  ⟨_, _, (List.take_append_drop u.length l).symm, List.forall₂_take_append _ _ _ h,
    List.forall₂_drop_append _ _ _ h⟩

/-- Along a piece the colour stays the same. -/
theorem tinted_pieces (hbot : ∀ v, (bot v).length = 3) (htop : ∀ v, top v = [])
    {W : List (SimpleTangle I ℕ × ℕ)} {s t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) (hS : W.flatMap coloured ⊆ S)
    {L : List Foot} (hL : List.Forall₂ (fun a e => Tinted S a.1 e.1) L s) :
    (∀ l ∈ pieces L W, ∃ i, Tinted S l.1 i ∧ Tinted S l.2 i) ∧
      List.Forall₂ (fun a e => Tinted S a.1 e.1) (row L W) t := by
  induction W generalizing s L with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, (show s = t from h) ▸ hL⟩
  | cons l W ih =>
    obtain ⟨⟨p, g, q⟩, j⟩ := l
    obtain ⟨rfl, h⟩ := h
    rw [Layer.dom, List.append_assoc] at hL
    obtain ⟨P, R, rfl, hP, hR⟩ := exists_append_of_forall₂ hL
    obtain ⟨X, Q, rfl, hX, hQ⟩ := exists_append_of_forall₂ hR
    have hP' : P.length = p.length := hP.length_eq
    rw [List.flatMap_cons, List.append_subset] at hS
    have key : ∀ {Y : List Foot}, List.Forall₂ (fun a e => Tinted S a.1 e.1) Y
        (g.cod TangleEnd.flip top) →
        (∀ l ∈ pieces (P ++ (Y ++ Q)) W, ∃ i, Tinted S l.1 i ∧ Tinted S l.2 i) ∧
          List.Forall₂ (fun a e => Tinted S a.1 e.1) (row (P ++ (Y ++ Q)) W) t := fun hY =>
      ih h hS.2 (by
        rw [Layer.cod, List.append_assoc]
        exact List.rel_append hP (List.rel_append hY hQ))
    rw [row_of_length hP', pieces_of_length hP', List.forall_mem_append]
    rcases g with v | x | x | ⟨x, y, o⟩
    · obtain ⟨e, f, g, hv⟩ := List.length_eq_three.1 (hbot v)
      have h0 : List.Forall₂ _ X (bot v) := hX
      rw [hv] at h0
      rcases h0 with - | ⟨ha, - | ⟨hb, - | ⟨hc, - | _⟩⟩⟩
      have := key (Y := []) (by simp [Piece.cod, htop])
      refine ⟨⟨?_, this.1⟩, this.2⟩
      exact List.forall_mem_cons.2 ⟨tinted_piece ha (tinted_inr _ _), List.forall_mem_cons.2
        ⟨tinted_piece hb (tinted_inr _ _), List.forall_mem_singleton.2
          (tinted_piece hc (tinted_inr _ _))⟩⟩
    · rcases hX with - | ⟨ha, - | ⟨hb, - | _⟩⟩
      have := key (Y := []) .nil
      refine ⟨⟨?_, this.1⟩, this.2⟩
      exact List.forall_mem_singleton.2 (tinted_piece hb ha)
    · cases hX
      have hx : (.over j, x.1) ∈ S := hS.1 List.mem_cons_self
      have := key (Y := [(.inl (.over j, x.2), x.2), (.inl (.over j, !x.2), !x.2)])
        (.cons (tinted_inl.2 hx) (.cons (tinted_inl.2 hx) .nil))
      exact ⟨⟨fun _ h => absurd h List.not_mem_nil, this.1⟩, this.2⟩
    · rcases hX with - | @⟨a, _, _, _, ha, - | @⟨b, _, _, _, hb, - | _⟩⟩
      have hx : (pieceMark o j, x.1) ∈ S := hS.1 List.mem_cons_self
      have hy : (pieceMark (!o) j, y.1) ∈ S := hS.1 (List.mem_cons_of_mem _ List.mem_cons_self)
      have := key (Y := [(.inl (pieceMark (!o) j, b.2), b.2), (.inl (pieceMark o j, a.2), a.2)])
        (.cons (tinted_inl.2 hy) (.cons (tinted_inl.2 hx) .nil))
      refine ⟨⟨?_, this.1⟩, this.2⟩
      exact List.forall_mem_cons.2 ⟨tinted_piece ha (tinted_inl.2 hx), List.forall_mem_singleton.2
        (tinted_piece hb (tinted_inl.2 hy))⟩

/-- The colour of the pieces at the upper row of ends. -/
theorem tinted_finish (n : ℕ) {L : List Foot} {t : List (TangleEnd I)}
    (hL : List.Forall₂ (fun a e => Tinted S a.1 e.1) L t) :
    ∀ l ∈ finish n L, ∃ i, Tinted S l.1 i ∧ Tinted S l.2 i := by
  intro l hl
  obtain ⟨⟨a, k⟩, ha, rfl⟩ := List.mem_map.1 hl
  have key : ∀ b ∈ L, ∃ i, Tinted S b.1 i := by
    clear ha hl
    induction hL with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons h _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h⟩, ih⟩
  obtain ⟨i, hi⟩ := key a (List.fst_mem_of_mem_zipIdx ha)
  exact tinted_piece hi (tinted_inr _ _)

/-- The strand after a mark has the colour of the mark. -/
theorem mem_of_wordLinks {Λ : List (Port × Port)}
    (hΛ : ∀ l ∈ Λ, ∃ i, Tinted S l.1 i ∧ Tinted S l.2 i) (hS : (S.map Prod.fst).Nodup) {x : Mark}
    {b : Port} {w : List Mark} (h : wordLinks (.inl (x, true)) w b ⊆ Λ) {i : I} (hx : (x, i) ∈ S) :
    ∀ y ∈ w, (y, i) ∈ S := by
  induction w generalizing x with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons y w ih =>
    obtain ⟨j, h1, h2⟩ := hΛ _ (h List.mem_cons_self)
    obtain rfl : i = j := congrArg Prod.snd
      (List.inj_on_of_nodup_map hS hx (tinted_inl.1 h1) rfl)
    exact List.forall_mem_cons.2 ⟨tinted_inl.1 h2,
      ih (fun _ hl => h (List.mem_cons_of_mem _ hl)) (tinted_inl.1 h2)⟩

variable {n : ℕ} {vs : List Bool} {c : List I} {s t : List (TangleEnd I)} {σ : ℕ → Bool}
  {D : Diagram Bool} {W : List (SimpleTangle I ℕ × ℕ)}

/-- A closed component has one colour. -/
theorem Marked.forall_mem (h : Marked n vs c s σ W D) (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) (hW : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) :
    List.Forall₂ (fun w i => w ≠ [] ∧ ∀ x ∈ w, (x, i) ∈ W.flatMap coloured) D.loops c := by
  have h1 := tinted_pieces hbot htop hW (List.Subset.refl _) (L := start s)
    (List.forall₂_iff_zip.2 ⟨by simp [start], fun {a e} h => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.of_mem_zip h).1
      exact tinted_inr _ _⟩)
  have h2 : ∀ l ∈ SKTG.links D, ∃ i, Tinted (W.flatMap coloured) l.1 i ∧
      Tinted (W.flatMap coloured) l.2 i := fun l hl =>
    (List.mem_append.1 (h.links.subset hl)).elim (h1.1 l) (tinted_finish _ h1.2 l)
  refine List.forall₂_iff_zip.2 ⟨h.loops.length_eq, fun {w i} hw => ?_⟩
  obtain ⟨x, hx, hi⟩ := (List.forall₂_iff_zip.1 h.loops).2 hw
  have hw' := (List.of_mem_zip hw).1
  refine ⟨List.ne_nil_of_mem hx, ?_⟩
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  have h3 := mem_of_wordLinks h2 (nodup_coloured h.nodup) (wordLinks_subset_links hw') hi
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact h3 y (List.mem_append_right _ hy)
  · rcases List.mem_cons.1 hy with rfl | hy
    exacts [hi, h3 y (List.mem_append_left _ hy)]

end WFoamB.SKTG.Sliced
