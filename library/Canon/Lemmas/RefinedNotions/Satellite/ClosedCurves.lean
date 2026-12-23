/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FoamCategories.Kirby.TangleComplex
import Canon.FoamCategories.Kirby.TangleWord
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The closed curves of a closed word

A closed word of layers with directed strands consists of closed curves.  With the curves as names
it is a framed link diagram.

## Main results

* `RefinedNotions.exists_names`: the closed curves of a closed word.
* `RefinedNotions.exists_framedTangle`: **every closed word is a framed link diagram**.
-/

namespace RefinedNotions

open FoamCat Diagram.Layered

variable {r : ℕ}

/-- An entry of a list put together from three. -/
theorem getElem?_append_three {α : Type*} {A B C : List α} {s : ℕ} {σ : α} :
    (A ++ B ++ C)[s]? = some σ ↔ A[s]? = some σ ∨ (∃ t, s = A.length + t ∧ B[t]? = some σ) ∨
      ∃ t, s = A.length + B.length + t ∧ C[t]? = some σ := by
  rcases lt_or_ge s (A ++ B).length with h | h
  · rw [List.getElem?_append_left h]
    rcases lt_or_ge s A.length with h' | h'
    · rw [List.getElem?_append_left h']
      refine ⟨Or.inl, ?_⟩
      rintro (h₁ | ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩)
      · exact h₁
      · omega
      · omega
    · rw [List.getElem?_append_right h']
      refine ⟨fun h₁ => Or.inr (Or.inl ⟨_, (Nat.add_sub_of_le h').symm, h₁⟩), ?_⟩
      rintro (h₁ | ⟨t, rfl, h₁⟩ | ⟨t, rfl, -⟩)
      · exact absurd (List.getElem?_eq_some_iff.1 h₁).1 (by omega)
      · rwa [Nat.add_sub_cancel_left]
      · simp at h
  · rw [List.getElem?_append_right h, List.length_append] at *
    refine ⟨fun h₁ => Or.inr (Or.inr ⟨_, (Nat.add_sub_of_le h).symm, h₁⟩), ?_⟩
    rintro (h₁ | ⟨t, rfl, h₁⟩ | ⟨t, rfl, h₁⟩)
    · exact absurd (List.getElem?_eq_some_iff.1 h₁).1 (by omega)
    · exact absurd (List.getElem?_eq_some_iff.1 h₁).1 (by omega)
    · rwa [Nat.add_sub_cancel_left]

/-- The strands that enter a layer. -/
abbrev below (l : TangleLayer r) : List (TangleStrand r) := l.dom TangleStrand.reverse PEmpty.elim

/-- The strands that leave a layer. -/
abbrev above (l : TangleLayer r) : List (TangleStrand r) := l.cod TangleStrand.reverse PEmpty.elim

/-- An entry of the first list. -/
theorem getElem?_left {α : Type*} {A B C : List α} {i : ℕ} {x : α} (h : A[i]? = some x) :
    (A ++ B ++ C)[i]? = some x := getElem?_append_three.2 (Or.inl h)

/-- An entry of the second list. -/
theorem getElem?_middle {α : Type*} {A B C : List α} {i : ℕ} {x : α} (h : B[i]? = some x) :
    (A ++ B ++ C)[A.length + i]? = some x := getElem?_append_three.2 (Or.inr (Or.inl ⟨i, rfl, h⟩))

/-- An entry of the third list. -/
theorem getElem?_right {α : Type*} {A B C : List α} {i : ℕ} {x : α} (h : C[i]? = some x) :
    (A ++ B ++ C)[A.length + B.length + i]? = some x :=
  getElem?_append_three.2 (Or.inr (Or.inr ⟨i, rfl, h⟩))

/-- The entry of a list with one. -/
theorem getElem?_one {α : Type*} {a σ : α} {t : ℕ} (h : [a][t]? = some σ) : t = 0 ∧ σ = a := by
  obtain _ | t := t
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp at h

/-- The entries of a list with two. -/
theorem getElem?_two {α : Type*} {a b σ : α} {t : ℕ} (h : [a, b][t]? = some σ) :
    t = 0 ∧ σ = a ∨ t = 1 ∧ σ = b := by
  obtain _ | _ | t := t
  · exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  · simp at h

/-- The head of a segment is an upper end of a strand that runs upwards or a lower end of one that
runs downwards. -/
theorem head_of_segment {l : TangleLayer r} {j s : ℕ} {σ : Segment r}
    (h : (layerSegments l j)[s]? = some σ) :
    (∃ i x, σ.head = (j + 1, i) ∧ (above l)[i]? = some x ∧ x.2 = true) ∨
      ∃ i x, σ.head = (j, i) ∧ (below l)[i]? = some x ∧ x.2 = false := by
  obtain ⟨L, g, R⟩ := l
  rcases g with f | ⟨n, d⟩ | ⟨n, d⟩ | ⟨⟨n, d⟩, ⟨n', d'⟩, o⟩
  · exact f.elim
  all_goals
    simp only [layerSegments, getElem?_append_three, List.getElem?_mapIdx,
      Option.map_eq_some_iff] at h
    rcases h with ⟨⟨m, e⟩, hz, rfl⟩ | ⟨t, -, hx⟩ | ⟨t, -, ⟨m, e⟩, hz, rfl⟩
  any_goals
    cases e
    first
    | exact Or.inr ⟨_, _, rfl, getElem?_left hz, rfl⟩
    | exact Or.inr ⟨_, _, rfl, getElem?_right hz, rfl⟩
    first
    | exact Or.inl ⟨_, _, rfl, getElem?_left hz, rfl⟩
    | exact Or.inl ⟨_, _, rfl, getElem?_right hz, rfl⟩
  · obtain ⟨-, rfl⟩ := getElem?_one hx
    cases d
    · exact Or.inr ⟨_, _, rfl, getElem?_middle (i := 1) rfl, rfl⟩
    · exact Or.inr ⟨_, _, rfl, getElem?_middle (i := 0) rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := getElem?_one hx
    cases d
    · exact Or.inl ⟨_, _, rfl, getElem?_middle (i := 1) rfl, rfl⟩
    · exact Or.inl ⟨_, _, rfl, getElem?_middle (i := 0) rfl, rfl⟩
  · obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := getElem?_two hx
    · cases d
      · exact Or.inr ⟨_, _, rfl, getElem?_middle (i := 0) rfl, rfl⟩
      · exact Or.inl ⟨_, _, rfl, getElem?_middle (i := 1) rfl, rfl⟩
    · cases d'
      · exact Or.inr ⟨_, _, rfl, getElem?_middle (i := 1) rfl, rfl⟩
      · exact Or.inl ⟨_, _, rfl, getElem?_middle (i := 0) rfl, rfl⟩

/-- A strand that runs upwards into a layer begins a segment there. -/
theorem exists_tail_below {l : TangleLayer r} (j : ℕ) {i : ℕ} {x : TangleStrand r}
    (h : (below l)[i]? = some x) (hx : x.2 = true) :
    ∃ (s : ℕ) (σ : Segment r), (layerSegments l j)[s]? = some σ ∧ σ.tail = (j, i) := by
  obtain ⟨L, g, R⟩ := l
  obtain ⟨n, _ | _⟩ := x
  · exact absurd hx Bool.false_ne_true
  rcases g with f | ⟨m, d⟩ | ⟨m, d⟩ | ⟨⟨m, d⟩, ⟨m', d'⟩, o⟩
  · exact f.elim
  all_goals
    obtain hy | ⟨t, rfl, hy⟩ | ⟨t, rfl, hy⟩ := getElem?_append_three.1 h
  any_goals
    first
    | exact ⟨_, _, getElem?_left (List.getElem?_mapIdx.trans (congrArg _ hy)), rfl⟩
    | exact ⟨_, _, getElem?_right (List.getElem?_mapIdx.trans (congrArg _ hy)), rfl⟩
  · obtain ⟨rfl, hz⟩ | ⟨rfl, hz⟩ := getElem?_two hy
    · cases d
      · exact ⟨_, _, getElem?_middle (i := 0) rfl, rfl⟩
      · exact absurd (congrArg Prod.snd hz) (by simp [TangleStrand.reverse])
    · obtain rfl : true = d := congrArg Prod.snd hz
      exact ⟨_, _, getElem?_middle (i := 0) rfl, rfl⟩
  · simp [Piece.dom] at hy
  · obtain ⟨rfl, hz⟩ | ⟨rfl, hz⟩ := getElem?_two hy
    · obtain rfl : true = d := congrArg Prod.snd hz
      exact ⟨_, _, getElem?_middle (i := 0) rfl, rfl⟩
    · obtain rfl : true = d' := congrArg Prod.snd hz
      exact ⟨_, _, getElem?_middle (i := 1) rfl, rfl⟩

/-- A strand that runs downwards into a layer begins a segment there. -/
theorem exists_tail_above {l : TangleLayer r} (j : ℕ) {i : ℕ} {x : TangleStrand r}
    (h : (above l)[i]? = some x) (hx : x.2 = false) :
    ∃ (s : ℕ) (σ : Segment r), (layerSegments l j)[s]? = some σ ∧ σ.tail = (j + 1, i) := by
  obtain ⟨L, g, R⟩ := l
  obtain ⟨n, _ | _⟩ := x
  swap
  · exact absurd hx.symm Bool.false_ne_true
  rcases g with f | ⟨m, d⟩ | ⟨m, d⟩ | ⟨⟨m, d⟩, ⟨m', d'⟩, o⟩
  · exact f.elim
  all_goals
    obtain hy | ⟨t, rfl, hy⟩ | ⟨t, rfl, hy⟩ := getElem?_append_three.1 h
  any_goals
    first
    | exact ⟨_, _, getElem?_left (List.getElem?_mapIdx.trans (congrArg _ hy)), rfl⟩
    | exact ⟨_, _, getElem?_right (List.getElem?_mapIdx.trans (congrArg _ hy)), rfl⟩
  · simp [Piece.cod] at hy
  · obtain ⟨rfl, hz⟩ | ⟨rfl, hz⟩ := getElem?_two hy
    · obtain rfl : false = d := congrArg Prod.snd hz
      exact ⟨_, _, getElem?_middle (i := 0) rfl, rfl⟩
    · cases d
      · exact absurd (congrArg Prod.snd hz) (by simp [TangleStrand.reverse])
      · exact ⟨_, _, getElem?_middle (i := 0) rfl, rfl⟩
  · obtain ⟨rfl, hz⟩ | ⟨rfl, hz⟩ := getElem?_two hy
    · obtain rfl : false = d' := congrArg Prod.snd hz
      exact ⟨_, _, getElem?_middle (i := 1) rfl, rfl⟩
    · obtain rfl : false = d := congrArg Prod.snd hz
      exact ⟨_, _, getElem?_middle (i := 0) rfl, rfl⟩

/-- Segments of one layer with the same head are equal. -/
theorem eq_of_head_eq {l : TangleLayer r} {j s s' : ℕ} {σ σ' : Segment r}
    (h : (layerSegments l j)[s]? = some σ) (h' : (layerSegments l j)[s']? = some σ')
    (e : σ.head = σ'.head) : s = s' := by
  obtain ⟨L, g, R⟩ := l
  rcases g with f | ⟨n, d⟩ | ⟨n, d⟩ | ⟨⟨n, d⟩, ⟨n', d'⟩, o⟩
  · exact f.elim
  all_goals
    simp only [layerSegments, getElem?_append_three, List.getElem?_mapIdx,
      Option.map_eq_some_iff, List.length_mapIdx, List.length_singleton] at h h'
    rcases h with ⟨⟨m, c⟩, hz, rfl⟩ | ⟨t, rfl, hx⟩ | ⟨t, rfl, ⟨m, c⟩, hz, rfl⟩ <;>
    rcases h' with ⟨⟨m', c'⟩, hz', rfl⟩ | ⟨t', rfl, hx'⟩ | ⟨t', rfl, ⟨m', c'⟩, hz', rfl⟩
  all_goals
    try have hl := (List.getElem?_eq_some_iff.1 hz).1
    try have hl' := (List.getElem?_eq_some_iff.1 hz').1
    try cases c
    all_goals try cases c'
    all_goals try cases d
    all_goals try cases d'
  all_goals
    first
    | obtain ⟨rfl, rfl⟩ := getElem?_one hx
    | obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := getElem?_two hx
    | skip
  all_goals
    first
    | obtain ⟨rfl, rfl⟩ := getElem?_one hx'
    | obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := getElem?_two hx'
    | skip
  all_goals
    first
    | rfl
    | (simp [Segment.ofUpward, Segment.head, Piece.dom, Piece.cod] at e <;> omega)

/-- The strands on the line below the layer `j`. -/
def line (ls : List (TangleLayer r)) (j : ℕ) : List (TangleStrand r) := (ls[j]?).elim [] below

/-- Consecutive layers share a line. -/
theorem lines_of_isPath : ∀ {ls : List (TangleLayer r)} {u : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls [] →
      u = line ls 0 ∧ ∀ (j : ℕ) (l : TangleLayer r), ls[j]? = some l → above l = line ls (j + 1)
  | [], _, h => ⟨h, fun j l hl => by simp at hl⟩
  | l :: ls, u, h => by
    obtain ⟨h₁, h₂⟩ := lines_of_isPath h.2
    refine ⟨h.1, fun j l' hl => ?_⟩
    obtain _ | j := j
    · obtain rfl : l = l' := Option.some.inj hl
      exact h₁
    · exact h₂ j l' hl

/-- Layers that share lines fit together. -/
theorem isPath_of_lines : ∀ {ls : List (TangleLayer r)},
    (∀ (j : ℕ) (l : TangleLayer r), ls[j]? = some l → above l = line ls (j + 1)) →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (line ls 0) ls []
  | [], _ => rfl
  | l :: ls, h => by
    refine ⟨rfl, ?_⟩
    have h₁ : above l = line ls 0 := h 0 l rfl
    have h₂ := isPath_of_lines (ls := ls) fun j l' hl => h (j + 1) l' hl
    rwa [← h₁] at h₂

variable {ls : List (TangleLayer r)}

/-- A segment lies in a layer. -/
theorem segmentAt_eq_some {s : ℕ × ℕ} {σ : Segment r} : segmentAt ls s = some σ ↔
    ∃ l, ls[s.1]? = some l ∧ (layerSegments l s.1)[s.2]? = some σ :=
  Option.bind_eq_some_iff

variable (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls [])

include h

/-- Every segment of a closed word is followed by one. -/
theorem exists_follows {s : ℕ × ℕ} {σ : Segment r} (hs : segmentAt ls s = some σ) :
    ∃ t, Follows ls s t := by
  obtain ⟨h₀, h₁⟩ := lines_of_isPath h
  obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
  rcases head_of_segment hσ with ⟨i, x, hi, hx, hd⟩ | ⟨i, x, hi, hx, hd⟩
  · rw [h₁ _ l hl, line] at hx
    obtain hn | ⟨l', hl'⟩ := (ls[s.1 + 1]?).eq_none_or_eq_some
    · simp [hn] at hx
    · rw [hl'] at hx
      obtain ⟨t, τ, ht, e⟩ := exists_tail_below (s.1 + 1) hx hd
      exact ⟨(s.1 + 1, t), σ, τ, hs, segmentAt_eq_some.2 ⟨l', hl', ht⟩, hi.trans e.symm⟩
  · have hx' : (line ls s.1)[i]? = some x := by rwa [line, hl]
    obtain ⟨_ | j, s₂⟩ := s
    · rw [← h₀] at hx'
      simp at hx'
    · obtain ⟨l', hl'⟩ : ∃ l', ls[j]? = some l' := by
        have := (List.getElem?_eq_some_iff.1 hl).1
        exact ⟨_, List.getElem?_eq_getElem (by simp at this; omega)⟩
      rw [← h₁ j l' hl'] at hx'
      obtain ⟨t, τ, ht, e⟩ := exists_tail_above j hx' hd
      exact ⟨(j, t), σ, τ, hs, segmentAt_eq_some.2 ⟨l', hl', ht⟩, hi.trans e.symm⟩

/-- Only one segment of a closed word ends at a point. -/
theorem eq_of_heads {s s' : ℕ × ℕ} {σ σ' : Segment r} (hs : segmentAt ls s = some σ)
    (hs' : segmentAt ls s' = some σ') (e : σ.head = σ'.head) : s = s' := by
  obtain ⟨h₀, h₁⟩ := lines_of_isPath h
  obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
  obtain ⟨l', hl', hσ'⟩ := segmentAt_eq_some.1 hs'
  suffices h₂ : s.1 = s'.1 by
    rw [← h₂] at hl' hσ'
    obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    exact Prod.ext h₂ (eq_of_head_eq hσ hσ' e)
  have key : ∀ {s s' : ℕ × ℕ} {l l' : TangleLayer r} {i i' : ℕ} {x x' : TangleStrand r},
      ls[s.1]? = some l → ls[s'.1]? = some l' → (above l)[i]? = some x → x.2 = true →
        (below l')[i']? = some x' → x'.2 = false → (s.1 + 1, i) ≠ (s'.1, i') := by
    intro s s' l l' i i' x x' hl hl' hx hd hx' hd' e
    rw [Prod.mk.injEq] at e
    rw [h₁ _ l hl, e.1, line, hl', e.2] at hx
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    simp [hd] at hd'
  rcases head_of_segment hσ with ⟨i, x, hi, hx, hd⟩ | ⟨i, x, hi, hx, hd⟩ <;>
  rcases head_of_segment hσ' with ⟨i', x', hi', hx', hd'⟩ | ⟨i', x', hi', hx', hd'⟩ <;>
  rw [hi, hi'] at e
  · simpa using congrArg Prod.fst e
  · exact absurd e (key hl hl' hx hd hx' hd')
  · exact absurd e.symm (key hl' hl hx' hd' hx hd)
  · exact (Prod.mk.inj e).1

/-- The closed curves of a closed word: names of the points, constant along the segments, such that
the segments of one name form one closed curve. -/
theorem exists_names : ∃ (n : ℕ) (ν : ℕ × ℕ → Option (Fin n)),
    (∀ s (σ : Segment r), segmentAt ls s = some σ → ν σ.tail = ν σ.head ∧ (ν σ.head).isSome) ∧
      ∀ i : Fin n, ∃ path : List (ℕ × ℕ), path ≠ [] ∧ path.Nodup ∧
        (∀ s, s ∈ path ↔ ∃ σ : Segment r, segmentAt ls s = some σ ∧ ν σ.head = some i) ∧
          List.IsChain (Follows ls) (path ++ path.take 1) := by
  classical
  let S : Type := {s : ℕ × ℕ // ∃ σ : Segment r, segmentAt ls s = some σ}
  have : Finite S := by
    refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Iio ls.length) fun j _ =>
      (Set.finite_Iio ((ls[j]?).elim [] fun l => layerSegments l j).length).image (Prod.mk j)) ?_
    rintro ⟨j, s⟩ ⟨σ, hσ⟩
    obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ
    refine Set.mem_biUnion (List.getElem?_eq_some_iff.1 hl).1 ⟨s, ?_, rfl⟩
    change s < _
    simp only at hl hs
    rw [hl]
    exact (List.getElem?_eq_some_iff.1 hs).1
  choose g hg using fun s : S => s.2
  have hnext : ∀ s : S, ∃ t : S, (g s).head = (g t).tail := fun s => by
    obtain ⟨t, σ, τ, hσ, hτ, e⟩ := exists_follows h (hg s)
    obtain rfl : g s = σ := Option.some.inj ((hg s).symm.trans hσ)
    have hτ' : g ⟨t, τ, hτ⟩ = τ := Option.some.inj ((hg ⟨t, τ, hτ⟩).symm.trans hτ)
    exact ⟨⟨t, τ, hτ⟩, by rw [hτ', e]⟩
  choose f hf using hnext
  have hhead : ∀ s t : S, (g s).head = (g t).head → s = t := fun s t e =>
    Subtype.ext (eq_of_heads h (hg s) (hg t) e)
  have hinj : Function.Injective f := fun s t e => hhead s t (by rw [hf, hf, e])
  let σ : Equiv.Perm S := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  let e := Finite.equivFin (Quotient (Equiv.Perm.SameCycle.setoid σ))
  let name (s : S) := e (Quotient.mk _ s)
  have hname : ∀ s, name (f s) = name s := fun s =>
    congrArg e (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ s)))
  let ν (p : ℕ × ℕ) : Option (Fin _) :=
    if hp : ∃ s : S, (g s).head = p then some (name hp.choose) else none
  have hν : ∀ s, ν (g s).head = some (name s) := fun s => by
    have hp : ∃ t : S, (g t).head = (g s).head := ⟨s, rfl⟩
    have h₁ : ν (g s).head = some (name hp.choose) := dif_pos hp
    rw [h₁, hhead _ _ hp.choose_spec]
  have hν' : ∀ s, ν (g s).tail = some (name s) := fun s => by
    obtain ⟨t, rfl⟩ := σ.surjective s
    change ν (g (f t)).tail = some (name (f t))
    rw [← hf, hν, hname]
  refine ⟨_, ν, fun s τ hτ => ?_, fun i => ?_⟩
  · have hτ' : g ⟨s, τ, hτ⟩ = τ := Option.some.inj ((hg ⟨s, τ, hτ⟩).symm.trans hτ)
    have h₁ := hν ⟨s, τ, hτ⟩
    have h₂ := hν' ⟨s, τ, hτ⟩
    rw [hτ'] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨rfl, rfl⟩
  · obtain ⟨q, rfl⟩ := e.surjective i
    induction q using Quotient.inductionOn with
    | h s₀ =>
      have hiter : ∀ n, name (f^[n] s₀) = name s₀ := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', hname, ih]
      have hN : 0 < Function.minimalPeriod f s₀ :=
        Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts s₀)
      have hpath : (List.range (Function.minimalPeriod f s₀)).map (fun n => (f^[n] s₀).1) ++
          ((List.range (Function.minimalPeriod f s₀)).map fun n => (f^[n] s₀).1).take 1 =
            (List.range (Function.minimalPeriod f s₀ + 1)).map fun n => (f^[n] s₀).1 := by
        obtain ⟨N, hN'⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        have h₀ : f^[N + 1] s₀ = s₀ := by
          have h₁ := Function.iterate_minimalPeriod (f := f) (x := s₀)
          rwa [hN'] at h₁
        rw [hN', List.range_succ (n := N.succ), List.map_append, List.range_succ_eq_map]
        simp [h₀]
      refine ⟨(List.range (Function.minimalPeriod f s₀)).map fun n => (f^[n] s₀).1, ?_, ?_, ?_, ?_⟩
      · simpa using hN.ne'
      · refine List.Nodup.map_on (fun m hm n hn e => ?_) List.nodup_range
        exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hm) (List.mem_range.1 hn)
          (Subtype.ext e)
      · intro s
        constructor
        · intro hs
          obtain ⟨n, -, rfl⟩ := List.mem_map.1 hs
          exact ⟨_, hg _, by rw [hν, hiter]⟩
        · rintro ⟨τ, hτ, hn⟩
          have hτ' : g ⟨s, τ, hτ⟩ = τ := Option.some.inj ((hg ⟨s, τ, hτ⟩).symm.trans hτ)
          rw [← hτ', hν, Option.some.injEq] at hn
          have hc : σ.SameCycle s₀ ⟨s, τ, hτ⟩ := (Quotient.exact (e.injective hn)).symm
          obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
          refine List.mem_map.2 ⟨n % Function.minimalPeriod f s₀,
            List.mem_range.2 (Nat.mod_lt _ hN), ?_⟩
          rw [Function.iterate_mod_minimalPeriod_eq]
          rw [← Equiv.Perm.iterate_eq_pow] at hn
          exact congrArg Subtype.val hn
      · rw [hpath, List.isChain_map, List.isChain_range_succ]
        intro m _
        refine ⟨_, _, hg _, hg _, ?_⟩
        rw [Function.iterate_succ_apply', hf]

omit h

section Rename

variable {n : ℕ} (ν : ℕ × ℕ → Option (Fin n)) (j : ℕ)

/-- The layer above the line `j` with the names `ν` of its points. -/
def rename (l : TangleLayer r) : TangleLayer n :=
  (l.1.mapIdx fun i x => (ν (j, i), x.2),
    match l.2.1 with
    | .inl f => f.elim
    | .inr (.inl x) => .cap (ν (j, l.1.length + 1), x.2)
    | .inr (.inr (.inl x)) => .cup (ν (j + 1, l.1.length), x.2)
    | .inr (.inr (.inr (x, y, o))) =>
      .cross (ν (j, l.1.length), x.2) (ν (j, l.1.length + 1), y.2) o,
    l.2.2.mapIdx fun i x =>
      (ν (j, l.1.length + (l.2.1.dom TangleStrand.reverse PEmpty.elim).length + i), x.2))

/-- The names do not change the picture. -/
theorem ofLayer_rename (l : TangleLayer r) :
    PlanarPiece.ofLayer (rename ν j l) = PlanarPiece.ofLayer l := by
  obtain ⟨L, g, R⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp [rename, PlanarPiece.ofLayer, Piece.cap, Piece.cup, Piece.cross]

variable {ν j} {l : TangleLayer r}
  (H : ∀ (s : ℕ) (σ : Segment r), (layerSegments l j)[s]? = some σ → ν σ.tail = ν σ.head)

include H

/-- The names of the lower line. -/
theorem below_rename : below (rename ν j l) = (below l).mapIdx fun i x => (ν (j, i), x.2) := by
  obtain ⟨L, g, R⟩ := l
  rcases g with f | ⟨m, d⟩ | ⟨m, d⟩ | ⟨⟨m, d⟩, ⟨m', d'⟩, o⟩
  · exact f.elim
  · have h₁ : ν (j, L.length + 1) = ν (j, L.length) := by
      have h₂ := H _ _ (getElem?_middle (i := 0) rfl)
      cases d
      · exact h₂.symm
      · exact h₂
    simp [below, Layer.dom, rename, Piece.dom, Piece.cap, List.mapIdx_append, TangleStrand.reverse,
      h₁, add_comm, add_left_comm]
  · simp [below, Layer.dom, rename, Piece.dom, Piece.cup, List.mapIdx_append, add_comm]
  · simp [below, Layer.dom, rename, Piece.dom, Piece.cross, List.mapIdx_append, add_comm,
      add_left_comm]

/-- The names of the upper line. -/
theorem above_rename : above (rename ν j l) = (above l).mapIdx fun i x => (ν (j + 1, i), x.2) := by
  obtain ⟨L, g, R⟩ := l
  have hst : ∀ (x : TangleStrand r) (a b : ℕ × ℕ),
      ν (Segment.ofUpward x a b).tail = ν (Segment.ofUpward x a b).head → ν a = ν b := by
    rintro ⟨m, d⟩ a b h
    cases d
    exacts [h.symm, h]
  have hL : (L.mapIdx fun i (x : TangleStrand r) => (ν (j, i), x.2)) =
      L.mapIdx fun i x => (ν (j + 1, i), x.2) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.length_mapIdx] at h₁
    have h₃ := hst _ _ _ (H i _ (getElem?_left (List.getElem?_mapIdx.trans
      (congrArg _ (List.getElem?_eq_getElem h₁)))))
    simp [h₃]
  have hR : (R.mapIdx fun i (x : TangleStrand r) =>
      (ν (j, L.length + (g.dom TangleStrand.reverse PEmpty.elim).length + i), x.2)) =
      R.mapIdx fun i x =>
        (ν (j + 1, L.length + (g.cod TangleStrand.reverse PEmpty.elim).length + i), x.2) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.length_mapIdx] at h₁
    have h₃ := hst _ _ _ (H _ _ (getElem?_right (List.getElem?_mapIdx.trans
      (congrArg _ (List.getElem?_eq_getElem h₁)))))
    simp [h₃]
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · simp only [above, Layer.cod, rename, hL, hR]
    simp [Piece.cod, Piece.cap, List.mapIdx_append, add_comm]
  · have h₁ : ν (j + 1, L.length + 1) = ν (j + 1, L.length) :=
      hst _ _ _ (H _ _ (getElem?_middle (i := 0) rfl))
    simp only [above, Layer.cod, rename, hL, hR]
    simp [Piece.cod, Piece.cup, List.mapIdx_append, TangleStrand.reverse, h₁, add_comm,
      add_left_comm]
  · have h₁ : ν (j, L.length) = ν (j + 1, L.length + 1) :=
      hst _ _ _ (H _ _ (getElem?_middle (i := 0) rfl))
    have h₂ : ν (j, L.length + 1) = ν (j + 1, L.length) :=
      hst _ _ _ (H _ _ (getElem?_middle (i := 1) rfl))
    simp only [above, Layer.cod, rename, hL, hR]
    simp [Piece.cod, Piece.cross, List.mapIdx_append, h₁, h₂, add_comm, add_left_comm]

/-- The segments with their names. -/
theorem layerSegments_rename : layerSegments (rename ν j l) j =
    (layerSegments l j).map fun σ => ((ν σ.head, σ.strand.2), σ.tail, σ.head) := by
  obtain ⟨L, g, R⟩ := l
  have hF : ∀ (x : TangleStrand r) (a b : ℕ × ℕ) (s : ℕ),
      (layerSegments (L, g, R) j)[s]? = some (Segment.ofUpward x a b) →
        Segment.ofUpward (ν a, x.2) a b = ((ν (Segment.ofUpward x a b).head, x.2),
          (Segment.ofUpward x a b).tail, (Segment.ofUpward x a b).head) := by
    rintro ⟨m, d⟩ a b s h
    have h₁ := H _ _ h
    cases d
    · rfl
    · have h₂ : ν a = ν b := h₁
      simp [Segment.ofUpward, Segment.head, Segment.tail, h₂]
  have hS : ∀ (x : TangleStrand r) (a b : ℕ × ℕ), (Segment.ofUpward x a b).strand.2 = x.2 := by
    rintro ⟨m, d⟩ a b
    cases d <;> rfl
  have hL : (L.mapIdx fun i (x : TangleStrand r) =>
      Segment.ofUpward ((ν (j, i), x.2) : TangleStrand n) (j, i) (j + 1, i)) =
      (L.mapIdx fun i x => Segment.ofUpward x (j, i) (j + 1, i)).map
        fun σ => ((ν σ.head, σ.strand.2), σ.tail, σ.head) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.length_mapIdx] at h₁
    have h₃ := hF _ _ _ _ (getElem?_left (List.getElem?_mapIdx.trans
      (congrArg _ (List.getElem?_eq_getElem h₁))))
    simpa [hS] using h₃
  have hR : (R.mapIdx fun i (x : TangleStrand r) => Segment.ofUpward
      ((ν (j, L.length + (g.dom TangleStrand.reverse PEmpty.elim).length + i), x.2) :
        TangleStrand n) (j, L.length + (g.dom TangleStrand.reverse PEmpty.elim).length + i)
        (j + 1, L.length + (g.cod TangleStrand.reverse PEmpty.elim).length + i)) =
      (R.mapIdx fun i x => Segment.ofUpward x
        (j, L.length + (g.dom TangleStrand.reverse PEmpty.elim).length + i)
        (j + 1, L.length + (g.cod TangleStrand.reverse PEmpty.elim).length + i)).map
          fun σ => ((ν σ.head, σ.strand.2), σ.tail, σ.head) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.length_mapIdx] at h₁
    have h₃ := hF _ _ _ _ (getElem?_right (List.getElem?_mapIdx.trans
      (congrArg _ (List.getElem?_eq_getElem h₁))))
    simpa [hS] using h₃
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · have h₁ := hF _ _ _ _ (getElem?_middle (i := 0) rfl)
    simp only [layerSegments, List.map_append, ← hL, ← hR]
    simp [rename, Piece.dom, Piece.cod, Piece.cap, hS, h₁, Function.comp_def]
  · have h₁ := hF _ _ _ _ (getElem?_middle (i := 0) rfl)
    have h₂ := H _ _ (getElem?_middle (i := 0) rfl)
    have h₃ : ν (j + 1, L.length + 1) = ν (j + 1, L.length) := by
      obtain ⟨m, d⟩ := x
      cases d
      exacts [h₂.symm, h₂]
    rw [h₃] at h₁
    simp only [layerSegments, List.map_append, ← hL, ← hR]
    simp [rename, Piece.dom, Piece.cod, Piece.cup, hS, h₁, Function.comp_def]
  · have h₁ := hF _ _ _ _ (getElem?_middle (i := 0) rfl)
    have h₂ := hF _ _ _ _ (getElem?_middle (i := 1) rfl)
    simp only [layerSegments, List.map_append, ← hL, ← hR]
    simp [rename, Piece.dom, Piece.cod, Piece.cross, hS, h₁, h₂, Function.comp_def]

end Rename

/-- **Every closed word of directed strands is a framed link diagram**, the names being the closed
curves. -/
theorem exists_framedTangle (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls []) :
    ∃ (n : ℕ) (T : FramedTangle n [] []),
      T.layers.map PlanarPiece.ofLayer = ls.map PlanarPiece.ofLayer := by
  obtain ⟨n, ν, hν, hpath⟩ := exists_names h
  obtain ⟨h₀, h₁⟩ := lines_of_isPath h
  let ls' := ls.mapIdx (rename ν)
  have hget : ∀ j, ls'[j]? = (ls[j]?).map (rename ν j) := fun j => List.getElem?_mapIdx
  have H : ∀ (j : ℕ) (l : TangleLayer r), ls[j]? = some l → ∀ (s : ℕ) (σ : Segment r),
      (layerSegments l j)[s]? = some σ → ν σ.tail = ν σ.head := fun j l hl s σ hσ =>
    (hν (j, s) σ (segmentAt_eq_some.2 ⟨l, hl, hσ⟩)).1
  have hline : ∀ j, line ls' j = (line ls j).mapIdx fun i x => (ν (j, i), x.2) := fun j => by
    rw [line, line, hget]
    obtain hn | ⟨l, hl⟩ := (ls[j]?).eq_none_or_eq_some
    · simp [hn]
    · simpa [hl] using below_rename (H j l hl)
  have hseg : ∀ s, segmentAt ls' s = (segmentAt ls s).map fun σ =>
      ((ν σ.head, σ.strand.2), σ.tail, σ.head) := fun s => by
    rw [segmentAt, segmentAt, hget]
    obtain hn | ⟨l, hl⟩ := (ls[s.1]?).eq_none_or_eq_some
    · simp [hn]
    · simp [hl, layerSegments_rename (H s.1 l hl)]
  have hfol : ∀ s t, Follows ls s t → Follows ls' s t := by
    rintro s t ⟨σ, τ, hσ, hτ, e⟩
    exact ⟨_, _, (hseg s).trans (congrArg _ hσ), (hseg t).trans (congrArg _ hτ), e⟩
  refine ⟨n, ⟨ls', ?_, fun i => ?_, fun path hp => ?_⟩, ?_⟩
  · have h₂ := isPath_of_lines (ls := ls') fun j l' hl' => by
      rw [hget, Option.map_eq_some_iff] at hl'
      obtain ⟨l, hl, rfl⟩ := hl'
      rw [above_rename (H j l hl), h₁ j l hl, hline]
    rwa [hline, ← h₀] at h₂
  · obtain ⟨path, hne, hnd, hmem, hch⟩ := hpath i
    refine ⟨path, ⟨hne, hnd, fun s hs => ?_, hch.imp fun s t => hfol s t⟩, fun s σ hσ hn => ?_⟩
    · obtain ⟨σ, hσ, hn⟩ := (hmem s).1 hs
      exact ⟨_, (hseg s).trans (congrArg _ hσ), hn⟩
    · rw [hseg, Option.map_eq_some_iff] at hσ
      obtain ⟨σ, hσ, rfl⟩ := hσ
      exact (hmem s).2 ⟨σ, hσ, hn⟩
  · obtain ⟨hne, -, hs, -⟩ := hp
    obtain ⟨s, hs'⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨σ, hσ, hn⟩ := hs s hs'
    rw [hseg, Option.map_eq_some_iff] at hσ
    obtain ⟨σ, hσ, rfl⟩ := hσ
    have h₂ := (hν s σ hσ).2
    rw [show ν σ.head = none from hn] at h₂
    exact absurd h₂ Bool.false_ne_true
  · refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_map, List.getElem?_map, hget, Option.map_map]
    exact congrArg (Option.map · _) (funext fun l => ofLayer_rename ν j l)

end RefinedNotions
