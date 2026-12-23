/-
Shortcuts along tracks all of whose steps go to the base point.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Shortcuts

/-!
# Shortcuts along loop-free tracks

Let the points of a graph have tracks from a base point along which every step goes to the base
point by boundedly many moves, as on a disc. If every step has a shortcut in a second graph, then
any two joined points have one whose vertices run back to the base point along the one track and
out along the other.

## Main results

* `LowDimensionalTopology.Tower.IsShortcut.trans`: shortcuts follow one another.
* `LowDimensionalTopology.Tower.IsShortcut.of_tracks`: shortcuts along tracks from a base point.
* `LowDimensionalTopology.Tower.IsShortcut.of_chain`: a chain in a filled set, step by step along tracks.
-/

namespace LowDimensionalTopology.Tower

variable {V α Φ : Type*} {F : V → V → V → Prop}

namespace MovesWithin

/-- A walk standing still moves to its vertex. -/
theorem of_const (c : V) : ∀ {l : List V}, l ≠ [] → (∀ x ∈ l, x = c) →
    MovesWithin F l.length l [c]
  | [], h, _ => absurd rfl h
  | [a], _, hl => by
    obtain rfl := hl a (by simp)
    exact (refl 0 _).mono (Nat.zero_le _)
  | a :: a' :: l, _, hl => by
    obtain rfl := hl a (by simp)
    obtain rfl := hl a' (by simp)
    have h₁ : MovesWithin F 1 (a' :: a' :: l) (a' :: l) :=
      of_move (PathMove.repeated (F := F) [] l a')
    exact (h₁.trans (of_const a' (List.cons_ne_nil _ _)
      fun x hx => hl x (List.mem_cons_of_mem _ hx))).mono (by simp; omega)

/-- Two walks in a filled set with the same ends move to one another. -/
theorem of_filled_pair {S : Set V} (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a b c) {l l' : List V}
    {u v : V} (hl : ∀ x ∈ l, x ∈ S) (hl' : ∀ x ∈ l', x ∈ S) (h₀ : l.head? = some u)
    (h₁ : l.getLast? = some v) (h₀' : l'.head? = some u) (h₁' : l'.getLast? = some v) :
    MovesWithin F (l.length + l'.length) l l' :=
  (of_filled hS hl h₀ h₁).trans (of_filled hS hl' h₀' h₁').symm

end MovesWithin

namespace IsShortcut

variable {R : α → α → Prop} {π : α → V} {B B' : ℕ} {w w' : List V} {u v z : α}

/-- **Shortcuts follow one another.** -/
theorem trans (h : IsShortcut F R π B w u v) (h' : IsShortcut F R π B' w' v z) :
    IsShortcut F R π (B + B' + 1) (w ++ w') u z := by
  obtain ⟨l, hu, hv, hl, hlen, hmove⟩ := h
  obtain ⟨l', hv', hz, hl', hlen', hmove'⟩ := h'
  obtain ⟨t, rfl⟩ : ∃ t, l' = v :: t := by
    cases l' with
    | nil => simp at hv'
    | cons a t => exact ⟨t, by simp at hv'; rw [hv']⟩
  refine ⟨l ++ t, by rw [List.head?_append, hu]; rfl, ?_, ?_, ?_, ?_⟩
  · cases t with
    | nil => simpa using hv.trans (by simpa using hz)
    | cons a t =>
      rw [List.getLast?_append, show (a :: t).getLast? = some z by
        simpa [List.getLast?_cons_cons] using hz]
      rfl
  · refine hl.append (List.IsChain.of_cons hl') fun a ha c hc => ?_
    rw [hv, Option.mem_def, Option.some.injEq] at ha
    subst ha
    cases t with
    | nil => simp at hc
    | cons d t =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
      exact hc ▸ (List.isChain_cons_cons.1 hl').1
  · simp only [List.length_append, List.length_cons] at hlen' ⊢
    omega
  · have e : MovesWithin F 1 ((l ++ t).map π) (l.map π ++ (v :: t).map π) := by
      simpa using MovesWithin.repeat_join (F := F) (w := l.map π) (b := π v)
        (by rw [List.getLast?_map, hv]; rfl) (t.map π)
    exact (e.trans ((hmove.append_right _).trans (hmove'.append_left w))).mono (by omega)

/-- Two shortcuts meeting where the first repeats its last vertex. -/
theorem join {c : V} (h : IsShortcut F R π B (w ++ [c]) u v)
    (h' : IsShortcut F R π B' (c :: w') v z) (hw : w.getLast? = some c) :
    IsShortcut F R π (B + B' + 3) (w ++ w') u z :=
  (h.trans h').moves (B' := 2) (by
    have e₁ : MovesWithin F 1 (w ++ [c] ++ c :: w') (w ++ c :: w') :=
      MovesWithin.of_move (by simpa using PathMove.repeated (F := F) w w' c)
    exact e₁.trans (MovesWithin.repeat_join hw w').symm)

variable {π' : Φ → V} {R' : Φ → Φ → Prop} {r : Φ → α} {τ : Φ → List V} {c : V}

/-- **Joined points have shortcuts along the tracks**: back to the base point along the one and
out along the other. -/
theorem of_tracks {n L : ℕ} (hτ : ∀ q, IsTrack F n (τ q) c (π' q))
    (hloop : ∀ p q, R' p q → MovesWithin F L (τ p ++ (τ q).reverse) [c])
    (hfill : ∀ q, F (π (r q)) (π' q) (π (r q)) ∧ F (π' q) (π (r q)) (π' q))
    (hstep : ∀ p q, R' p q → IsShortcut F R π B [π (r p), π' p, π' q, π (r q)] (r p) (r q))
    {x y : Φ} {l : List Φ} (hl : l.IsChain R') (hx : l.head? = some x)
    (hy : l.getLast? = some y) :
    IsShortcut F R π ((10 * (B + L + n + 4) + 10) * (l.length + 1))
      ([π (r x), π' x] ++ (τ x).reverse ++ τ y ++ [π' y, π (r y)]) (r x) (r y) := by
  have ht : ∀ q, IsTrack F (B + 2) [π (r q), π' q] (π (r q)) (π' q) := fun q =>
    ⟨rfl, rfl, List.isChain_pair.2 (hfill q), by simp⟩
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmmove⟩ := exists_walk (R := R) (r := r) (R' := R')
    (π' := π') (τ := fun q => [π (r q), π' q]) (B := B + 2) ht
    (fun p q e => by simpa using (hstep p q e).mono (Nat.le_add_right B 2)) hx hy hl
  obtain ⟨k, hk₀, -, -, hklen, hkmove⟩ := exists_walk (α := Unit) (R := fun _ _ => True)
    (π := fun _ => c) (r := fun _ : Φ => ()) (R' := R') (π' := π') (τ := τ) (F := F)
    (B := L + n + 2) (fun q => (hτ q).mono (by omega))
    (fun p q e => ⟨[(), ()], rfl, rfl, List.isChain_pair.2 trivial, by simp,
      ((MovesWithin.of_move (PathMove.repeated (F := F) [] [] c)).trans
        (hloop p q e).symm).mono (by omega)⟩) hx hy hl
  -- the vertices of the walk go back to the base point and out again
  have hk : MovesWithin F k.length (k.map fun _ => c) [c] := by
    refine (MovesWithin.of_const c ?_ ?_).mono (by simp)
    · intro e
      rw [List.map_eq_nil_iff.1 e] at hk₀
      simp at hk₀
    · intro a ha
      obtain ⟨-, -, rfl⟩ := List.mem_map.1 ha
      rfl
  have h₁ := ((hkmove.symm.trans hk).congr (τ x).reverse (τ y))
  have hlx : (l.map π').head? = some (π' x) := by rw [List.head?_map, hx]; rfl
  have hly : (l.map π').getLast? = some (π' y) := by rw [List.getLast?_map, hy]; rfl
  have h₂ : MovesWithin F (4 * n + 2)
      ((τ x).reverse ++ (τ x ++ (l.map π' ++ (τ y).reverse)) ++ τ y) (l.map π') := by
    have e₁ := (hτ x).moves_reverse_append.congr [] (l.map π' ++ ((τ y).reverse ++ τ y))
    have e₂ := (hτ y).moves_reverse_append.congr ([π' x] ++ l.map π') []
    obtain ⟨t, ht⟩ : ∃ t, l.map π' = π' x :: t := by
      cases hl' : l.map π' with
      | nil => simp [hl'] at hlx
      | cons a t => exact ⟨t, by simp [hl'] at hlx; rw [hlx]⟩
    have e₃ : MovesWithin F 1 ([π' x] ++ l.map π' ++ [π' y]) (l.map π' ++ [π' y]) := by
      rw [ht]
      exact .of_move (by simpa using PathMove.repeated (F := F) [] (t ++ [π' y]) (π' x))
    have e₄ := (MovesWithin.repeat_last (F := F) hly).symm
    simp only [List.append_assoc, List.nil_append, List.append_nil, List.singleton_append]
      at e₁ e₂ e₃ ⊢
    exact ((e₁.trans e₂).trans (e₃.trans e₄)).mono (by omega)
  have h₃ : MovesWithin F 1 ((τ x).reverse ++ ([c] ++ τ y)) ((τ x).reverse ++ τ y) := by
    simpa using (MovesWithin.repeat_join (F := F) (w := (τ x).reverse) (b := c)
      (by rw [List.getLast?_reverse, (hτ x).head]) (τ y)).symm
  have hlist : MovesWithin F (4 * n + 2 + ((5 * (L + n + 2) + 5) * l.length + k.length) + 1)
      (l.map π') ((τ x).reverse ++ τ y) := by
    refine ((h₂.symm.trans ?_).trans h₃)
    simpa [List.append_assoc] using h₁
  have hlist' : MovesWithin F (4 * n + 2 + ((5 * (L + n + 2) + 5) * l.length + k.length) + 1)
      ([π (r x), π' x] ++ (l.map π' ++ [π (r y), π' y].reverse))
      ([π (r x), π' x] ++ ((τ x).reverse ++ τ y) ++ [π' y, π (r y)]) := by
    simpa [List.append_assoc] using hlist.congr [π (r x), π' x] [π' y, π (r y)]
  have hend := hmmove.trans hlist'
  refine ⟨m, hm₀, hm₁, hm, hmlen.trans ?_, ?_⟩
  · have : 1 ≤ l.length + 1 := by omega
    nlinarith
  · have := hend.mono (n := (10 * (B + L + n + 4) + 10) * (l.length + 1))
      (by nlinarith [hklen, Nat.zero_le (B * l.length), Nat.zero_le (L * l.length),
        Nat.zero_le (n * l.length)])
    simpa [List.append_assoc] using this

/-- **A chain in a filled set, step by step along tracks**, has a shortcut from the track of its
first point to that of its last. -/
theorem of_chain {n : ℕ} (hsymm : ∀ a b c, F a b c → F c b a)
    (hτ : ∀ q, IsTrack F n (τ q) (π (r q)) (π' q))
    (hstep : ∀ p q, R' p q → IsShortcut F R π B (τ p ++ (τ q).reverse) (r p) (r q))
    {S : Set V} (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, F a b c) {x y : Φ} {l : List Φ}
    (hl : l.IsChain R') (hx : l.head? = some x) (hy : l.getLast? = some y)
    (hmem : ∀ q ∈ l, π' q ∈ S) :
    IsShortcut F R π ((6 * (B + n) + 6) * l.length + 2) (τ x ++ (τ y).reverse) (r x) (r y) := by
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmove⟩ := exists_walk (R' := R') (τ := τ) (r := r) (R := R)
    (π := π) (π' := π') (B := B + n) (fun q => (hτ q).mono (Nat.le_add_left n B))
    (fun p q e => (hstep p q e).mono (Nat.le_add_right B n)) hx hy hl
  have e₁ : MovesWithin F l.length (l.map π') [π' x, π' y] :=
    (MovesWithin.of_filled hS (fun v hv => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      exact hmem q hq) (by rw [List.head?_map, hx]; rfl)
      (by rw [List.getLast?_map, hy]; rfl)).mono (by simp)
  have e₂ : MovesWithin F 2 (τ x ++ ([π' x, π' y] ++ (τ y).reverse)) (τ x ++ (τ y).reverse) := by
    have f₁ := (MovesWithin.repeat_join (F := F) (hτ x).last (π' y :: (τ y).reverse)).symm
    have f₂ := ((MovesWithin.repeat_last (F := F) (hτ y).last).reverse hsymm).symm.append_left (τ x)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at f₂
    simpa using f₁.trans f₂
  refine ⟨m, hm₀, hm₁, hm, ?_, (hmove.trans (((e₁.append_right _).append_left _).trans e₂)).mono ?_⟩
  · refine hmlen.trans ?_
    nlinarith [Nat.zero_le l.length]
  · nlinarith [Nat.zero_le l.length]

end IsShortcut

end LowDimensionalTopology.Tower
