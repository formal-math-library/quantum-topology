/-
Tracked walks: shortcuts through a map of vertices, and their composition.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMoves
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Tracked walks

A map `r` between the nodes of two graphs over one set of vertices is tracked when every node `x`
comes with a walk of vertices, its track, from the vertex of `r x` to that of `x`. A shortcut is
a walk in a graph whose vertices are a given walk up to boundedly many moves. When each step of
the first graph has a shortcut along the tracks in the second, so has every shortcut of the first,
with bounds that multiply.

## Main definitions

* `LowDimensionalTopology.Tower.IsTrack`, `LowDimensionalTopology.Tower.IsShortcut`.

## Main results

* `LowDimensionalTopology.Tower.MovesWithin.of_filled`: a walk in a filled set moves to its two ends.
* `LowDimensionalTopology.Tower.IsShortcut.bind`: shortcuts compose.
* `LowDimensionalTopology.Tower.exists_chain_length_le_card`: short walks in finite graphs.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {F : V → V → V → Prop}

namespace MovesWithin

/-- Moves behind a fixed walk. -/
theorem append_left {n : ℕ} {w w' : List V} (h : MovesWithin F n w w') (u : List V) :
    MovesWithin F n (u ++ w) (u ++ w') := by
  simpa using h.congr u []

/-- The last vertex may be repeated. -/
theorem repeat_last {w : List V} {b : V} (h : w.getLast? = some b) :
    MovesWithin F 1 w (w ++ [b]) := by
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h
  simpa using (of_move (PathMove.repeated (F := F) u [] b)).symm

/-- Two walks meet in their common end or repeat it. -/
theorem repeat_join {w : List V} {b : V} (h : w.getLast? = some b) (v : List V) :
    MovesWithin F 1 (w ++ v) (w ++ b :: v) := by
  simpa using (repeat_last (F := F) h).append_right v

/-- **A walk in a filled set moves to its two ends.** -/
theorem of_filled {S : Set V} (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a b c) :
    ∀ {l : List V} {u v : V}, (∀ x ∈ l, x ∈ S) → l.head? = some u → l.getLast? = some v →
      MovesWithin F l.length l [u, v]
  | [], _, _, _, h, _ => by simp at h
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hu hv
    subst hu hv
    exact (repeat_last (by simp)).mono (by simp)
  | [a, b], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hu hv
    subst hu hv
    exact .refl _ _
  | a :: b :: c :: l, u, v, hmem, hu, hv => by
    have h₁ : MovesWithin F 1 (a :: b :: c :: l) (a :: c :: l) :=
      of_move (by
        simpa using PathMove.face [] l a b c
          (hS a (hmem a (by simp)) b (hmem b (by simp)) c (hmem c (by simp))))
    have h₂ := of_filled hS (l := a :: c :: l) (u := u) (v := v)
      (fun x hx => hmem x (by simp only [List.mem_cons] at hx ⊢; tauto)) (by simpa using hu)
      (by simpa [List.getLast?_cons_cons] using hv)
    exact (h₁.trans h₂).mono (by simp; omega)

end MovesWithin

/-- A walk of at most `B` vertices from `a` to `b` with steps that can be walked back. -/
structure IsTrack (F : V → V → V → Prop) (B : ℕ) (w : List V) (a b : V) : Prop where
  /-- The track starts at `a`. -/
  head : w.head? = some a
  /-- The track ends at `b`. -/
  last : w.getLast? = some b
  /-- Each step and back again is filled, from either end. -/
  chain : w.IsChain fun x y => F x y x ∧ F y x y
  /-- The track is short. -/
  length_le : w.length ≤ B

namespace IsTrack

variable {B B' : ℕ} {w w' : List V} {a b c : V}

/-- The track that stands still. -/
theorem refl (a : V) : IsTrack F 1 [a] a a :=
  ⟨rfl, rfl, List.isChain_singleton a, le_rfl⟩

/-- More vertices may be allowed. -/
theorem mono (h : IsTrack F B w a b) (hB : B ≤ B') : IsTrack F B' w a b :=
  ⟨h.head, h.last, h.chain, h.length_le.trans hB⟩

/-- Tracks follow one another. -/
theorem append (h : IsTrack F B w a b) (h' : IsTrack F B' w' b c) (hF : F b b b) :
    IsTrack F (B + B') (w ++ w') a c := by
  refine ⟨?_, ?_, h.chain.append h'.chain ?_, ?_⟩
  · rw [List.head?_append, h.head]
    rfl
  · rw [List.getLast?_append, h'.last]
    rfl
  · intro x hx y hy
    rw [h.last, Option.mem_def, Option.some.injEq] at hx
    rw [h'.head, Option.mem_def, Option.some.injEq] at hy
    exact ⟨hx ▸ hy ▸ hF, hx ▸ hy ▸ hF⟩
  · rw [List.length_append]
    exact Nat.add_le_add h.length_le h'.length_le

/-- A track and back again moves to its first vertex. -/
theorem moves_append_reverse :
    ∀ {B : ℕ} {w : List V} {a b : V}, IsTrack F B w a b →
      MovesWithin F (2 * B) (w ++ w.reverse) [a]
  | B, [], a, b, h => by simpa using h.head
  | B, [x], a, b, h => by
    obtain rfl : x = a := by simpa using h.head
    have := h.length_le
    exact (MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [] [] x)).mono
      (by simp only [List.length_singleton] at this; omega)
  | B, x :: y :: l, a, b, h => by
    obtain rfl : x = a := by simpa using h.head
    have hlen : l.length + 2 ≤ B := by simpa using h.length_le
    obtain ⟨hxy, hch⟩ := List.isChain_cons_cons.1 h.chain
    have ih := moves_append_reverse (B := l.length + 1) (w := y :: l) (a := y) (b := b)
      ⟨rfl, by simpa [List.getLast?_cons_cons] using h.last, hch, by simp⟩
    have h₁ : MovesWithin F (2 * (l.length + 1)) ((x :: y :: l) ++ (x :: y :: l).reverse)
        [x, y, x] := by
      simpa [List.reverse_cons, List.append_assoc] using ih.congr [x] [x]
    have h₂ : MovesWithin F 1 [x, y, x] [x, x] :=
      MovesWithin.of_move (by simpa using PathMove.face (F := F) [] [] x y x hxy.1)
    have h₃ : MovesWithin F 1 [x, x] [x] :=
      MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [] [] x)
    exact (h₁.trans (h₂.trans h₃)).mono (by omega)

/-- The track backwards. -/
theorem reverse (h : IsTrack F B w a b) : IsTrack F B w.reverse b a :=
  ⟨by simpa using h.last, by simpa using h.head,
    (List.isChain_reverse.2 (h.chain.imp fun _ _ h => And.symm h) : _),
    by simpa using h.length_le⟩

/-- A track backwards and again forwards moves to its last vertex. -/
theorem moves_reverse_append (h : IsTrack F B w a b) :
    MovesWithin F (2 * B) (w.reverse ++ w) [b] := by
  simpa using h.reverse.moves_append_reverse

end IsTrack

variable {α β : Type*}

/-- `u` and `v` are joined in `R` by a walk of at most `B` nodes whose vertices move to the walk
`w` within `B` moves. -/
def IsShortcut (F : V → V → V → Prop) (R : α → α → Prop) (π : α → V) (B : ℕ) (w : List V)
    (u v : α) : Prop :=
  ∃ l : List α, l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain R ∧ l.length ≤ B ∧
    MovesWithin F B (l.map π) w

namespace IsShortcut

variable {R : α → α → Prop} {π : α → V} {B B' : ℕ} {w w' : List V} {u v : α}

/-- Longer walks and more moves may be allowed. -/
theorem mono (h : IsShortcut F R π B w u v) (hB : B ≤ B') : IsShortcut F R π B' w u v := by
  obtain ⟨l, hu, hv, hl, hlen, hmove⟩ := h
  exact ⟨l, hu, hv, hl, hlen.trans hB, hmove.mono hB⟩

/-- The vertices of a shortcut may be moved further. -/
theorem moves (h : IsShortcut F R π B w u v) (hw : MovesWithin F B' w w') :
    IsShortcut F R π (B + B') w' u v := by
  obtain ⟨l, hu, hv, hl, hlen, hmove⟩ := h
  exact ⟨l, hu, hv, hl, hlen.trans (Nat.le_add_right _ _), hmove.trans hw⟩

/-- A walk whose vertices lie in a filled set is a shortcut of its two ends. -/
theorem of_filled {S : Set V} (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a b c) {l : List α}
    (hu : l.head? = some u) (hv : l.getLast? = some v) (hl : l.IsChain R)
    (hlen : l.length ≤ B) (hmem : ∀ x ∈ l, π x ∈ S) :
    IsShortcut F R π B [π u, π v] u v :=
  ⟨l, hu, hv, hl, hlen,
    (MovesWithin.of_filled hS (l := l.map π)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hmem y hy)
      (by rw [List.head?_map, hu]; rfl) (by rw [List.getLast?_map, hv]; rfl)).mono
      (by simpa using hlen)⟩

/-- A shortcut taken along a map. -/
theorem map {R' : β → β → Prop} {π' : β → V} (f : α → β) (hR : ∀ x y, R x y → R' (f x) (f y))
    (hπ : ∀ x, π' (f x) = π x) (h : IsShortcut F R π B w u v) :
    IsShortcut F R' π' B w (f u) (f v) := by
  obtain ⟨l, hu, hv, hl, hlen, hmove⟩ := h
  refine ⟨l.map f, by rw [List.head?_map, hu]; rfl, by rw [List.getLast?_map, hv]; rfl,
    (List.isChain_map f).2 (hl.imp hR), by simpa using hlen, ?_⟩
  rw [List.map_map, show π' ∘ f = π from funext hπ]
  exact hmove

/-- A shortcut runs backwards when steps and faces do. -/
theorem reverse (hR : ∀ x y, R x y → R y x) (hF : ∀ a b c, F a b c → F c b a)
    (h : IsShortcut F R π B w u v) : IsShortcut F R π B w.reverse v u := by
  obtain ⟨l, hu, hv, hl, hlen, hmove⟩ := h
  exact ⟨l.reverse, by rw [List.head?_reverse, hv], by rw [List.getLast?_reverse, hu],
    List.isChain_reverse.2 (hl.imp hR), by simpa using hlen,
    by simpa [List.map_reverse] using hmove.reverse hF⟩

variable {R' : β → β → Prop} {π' : β → V} {r : β → α} {τ : β → List V}

/-- A walk of the first graph, taken step by step. -/
theorem exists_walk (hτ : ∀ x, IsTrack F B (τ x) (π (r x)) (π' x))
    (hR : ∀ x y, R' x y → IsShortcut F R π B (τ x ++ (τ y).reverse) (r x) (r y)) :
    ∀ {l : List β} {x y : β}, l.head? = some x → l.getLast? = some y → l.IsChain R' →
      ∃ m : List α, m.head? = some (r x) ∧ m.getLast? = some (r y) ∧ m.IsChain R ∧
        m.length ≤ B * l.length + 1 ∧
        MovesWithin F ((5 * B + 5) * l.length) (m.map π)
          (τ x ++ (l.map π' ++ (τ y).reverse))
  | [], x, y, hx, _, _ => by simp at hx
  | [z], x, y, hx, hy, _ => by
    obtain rfl : z = x := by simpa using hx
    obtain rfl : z = y := by simpa using hy
    refine ⟨[r z], rfl, rfl, List.isChain_singleton _, by simp, ?_⟩
    have h₁ := (hτ z).moves_append_reverse.symm
    have h₂ := MovesWithin.repeat_join (F := F) (hτ z).last (τ z).reverse
    exact (h₁.trans h₂).mono (by simp; omega)
  | z :: z' :: l, x, y, hx, hy, hl => by
    obtain rfl : z = x := by simpa using hx
    obtain ⟨hstep, hl'⟩ := List.isChain_cons_cons.1 hl
    obtain ⟨s, hs₀, hs₁, hs, hslen, hsmove⟩ := hR _ _ hstep
    obtain ⟨m, hm₀, hm₁, hm, hmlen, hmmove⟩ := exists_walk hτ hR (l := z' :: l) (x := z')
      rfl (by simpa [List.getLast?_cons_cons] using hy) hl'
    obtain ⟨t, rfl⟩ : ∃ t, m = r z' :: t := by
      cases m with
      | nil => simp at hm₀
      | cons a t => exact ⟨t, by simp at hm₀; rw [hm₀]⟩
    refine ⟨s ++ t, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append, hs₀]
      rfl
    · cases t with
      | nil => simpa using hs₁.trans (by simpa using hm₁)
      | cons c t' =>
        rw [List.getLast?_append, show (c :: t').getLast? = some (r y) by
          simpa [List.getLast?_cons_cons] using hm₁]
        rfl
    · refine hs.append (List.IsChain.of_cons hm) fun a ha c hc => ?_
      rw [hs₁, Option.mem_def, Option.some.injEq] at ha
      subst ha
      cases t with
      | nil => simp at hc
      | cons d t' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        exact hc ▸ (List.isChain_cons_cons.1 hm).1
    · simp only [List.length_append, List.length_cons, Nat.mul_succ] at hmlen ⊢
      omega
    · have e₁ : MovesWithin F 1 ((s ++ t).map π) (s.map π ++ (r z' :: t).map π) := by
        simpa using MovesWithin.repeat_join (F := F) (w := s.map π) (b := π (r z'))
          (by rw [List.getLast?_map, hs₁]; rfl) (t.map π)
      have e₂ := (hsmove.append_right ((r z' :: t).map π)).trans
        (hmmove.append_left (τ z ++ (τ z').reverse))
      set rest := l.map π' ++ (τ y).reverse with hrest
      have e₃ : MovesWithin F (2 * B)
          (τ z ++ (τ z').reverse ++ (τ z' ++ ((z' :: l).map π' ++ (τ y).reverse)))
          (τ z ++ (π' z' :: π' z' :: rest)) := by
        simpa [hrest, List.append_assoc] using
          (hτ z').moves_reverse_append.congr (τ z) (π' z' :: rest)
      have e₄ : MovesWithin F 1 (τ z ++ (π' z' :: π' z' :: rest)) (τ z ++ (π' z' :: rest)) :=
        MovesWithin.of_move (PathMove.repeated (F := F) (τ z) rest (π' z'))
      have e₅ : MovesWithin F 1 (τ z ++ (π' z' :: rest))
          (τ z ++ ((z :: z' :: l).map π' ++ (τ y).reverse)) := by
        simpa [hrest] using MovesWithin.repeat_join (F := F) (hτ z).last (π' z' :: rest)
      refine ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅).mono ?_
      simp only [List.length_cons, Nat.mul_succ]
      omega

/-- **Shortcuts compose**, along tracks, with bounds that multiply. -/
theorem bind (hτ : ∀ x, IsTrack F B (τ x) (π (r x)) (π' x))
    (hR : ∀ x y, R' x y → IsShortcut F R π B (τ x ++ (τ y).reverse) (r x) (r y)) {x y : β}
    (h : IsShortcut F R' π' B' w x y) :
    IsShortcut F R π (6 * (B + 1) * (B' + 1)) (τ x ++ (w ++ (τ y).reverse)) (r x) (r y) := by
  obtain ⟨l, hx, hy, hl, hlen, hmove⟩ := h
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmmove⟩ := exists_walk hτ hR hx hy hl
  refine ⟨m, hm₀, hm₁, hm, hmlen.trans ?_,
    (hmmove.trans ((hmove.append_right (τ y).reverse).append_left (τ x))).mono ?_⟩
  · nlinarith
  · nlinarith

end IsShortcut

/-- **Short walks**: joined nodes of a finite symmetric graph are joined by a walk of no more nodes
than there are. -/
theorem exists_chain_length_le_card [Fintype α] {R : α → α → Prop} (hR : ∀ x y, R x y → R y x)
    {u v : α} (h : Relation.EqvGen R u v) :
    ∃ l : List α, l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain R ∧
      l.length ≤ Fintype.card α := by
  classical
  have hreach : (SimpleGraph.fromRel R).Reachable u v := by
    induction h with
    | rel x y hxy =>
      by_cases hne : x = y
      · exact hne ▸ SimpleGraph.Reachable.refl x
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj R x y).2 ⟨hne, Or.inl hxy⟩)
    | refl x => exact SimpleGraph.Reachable.refl x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  refine ⟨p.support, ?_, ?_, ?_, hp.support_nodup.length_le_card⟩
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  · exact (p.isChain_adj_support).imp fun x y hxy =>
      ((SimpleGraph.fromRel_adj R x y).1 hxy).2.elim id (hR y x)

end LowDimensionalTopology.Tower
