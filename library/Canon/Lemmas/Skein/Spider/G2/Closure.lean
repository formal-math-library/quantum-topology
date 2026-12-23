/-
Every layered G2 web is reducible or grown.
-/
import Canon.Lemmas.Skein.Spider.G2.Recursion

/-!
# Closure of grown webs under layers

A cap, a join or an H-shaped piece on a grown web gives a reducible web or a grown one.  The proof
takes a reduction of the path that leaves the first states `0`, `1` or enters the last states `5`,
`6` next to the piece, and goes through the few ways in which it can meet the piece.  As a
consequence every web with empty bottom has a loop or a small face, or is grown.

## Main results

* `Skein.G2Layers.closed`: grown webs with a piece are good.
* `Skein.G2Layers.good_of_exec`: every web from the empty word is good.
-/

namespace Skein.G2Layers

open PlanarWebSignature
open G2 (Label Fits fits_append)

attribute [local simp] shift_shift

/-- Two pairs of neighbours in one list are equal, meet in one state, or are apart. -/
theorem exists_position {a c u v : List Label} {o₁ o₂ e f : Label}
    (h : a ++ [o₁, o₂] ++ c = u ++ [e, f] ++ v) :
    (∃ m, u = a ++ [o₁, o₂] ++ m ∧ c = m ++ [e, f] ++ v) ∨
      (∃ m, a = u ++ [e, f] ++ m ∧ v = m ++ [o₁, o₂] ++ c) ∨
      (a = u ∧ o₁ = e ∧ o₂ = f ∧ c = v) ∨
      (u = a ++ [o₁] ∧ o₂ = e ∧ c = f :: v) ∨ (a = u ++ [e] ∧ f = o₁ ∧ v = o₂ :: c) := by
  rw [List.append_assoc, List.append_assoc, List.append_eq_append_iff] at h
  rcases h with ⟨d, rfl, h⟩ | ⟨d, rfl, h⟩
  · obtain _ | ⟨d₀, _ | ⟨d₁, d⟩⟩ := d
    · simp_all
    · simp_all
    · refine .inl ⟨d, ?_, ?_⟩ <;> simp_all
  · obtain _ | ⟨d₀, _ | ⟨d₁, d⟩⟩ := d
    · simp_all
    · simp_all
    · refine .inr (.inl ⟨d, ?_, ?_⟩) <;> simp_all

/-- A grown web with a reduction to the right of a state. -/
theorem Grow.split_right {u c : List Label} {e f o : Label} {l : List Label} {g : List Layer}
    (hg : Grow (u ++ [e, f] ++ o :: c) g) (hp : pre f o = some l) :
    ∃ g₀, Grow (u ++ e :: l ++ c) g₀ ∧
      Iso 0 g (g₀ ++ shift u.length (shift 1 (piece l.length))) := by
  obtain ⟨g₀, hg₀, hi⟩ :=
    Grow.exists_split (a := u ++ [e]) (c := c) (by simpa [List.append_assoc] using hg) hp
  exact ⟨g₀, by simpa [List.append_assoc] using hg₀, by simpa using hi⟩

/-- A grown web with a reduction to the left of a state. -/
theorem Grow.split_left {a v : List Label} {o e f : Label} {l : List Label} {g : List Layer}
    (hg : Grow (a ++ [o] ++ [e, f] ++ v) g) (hp : pre o e = some l) :
    ∃ g₀, Grow (a ++ (l ++ [f]) ++ v) g₀ ∧
      Iso 0 g (g₀ ++ PlanarWebSignature.shift a.length (piece l.length)) := by
  obtain ⟨g₀, hg₀, hi⟩ :=
    Grow.exists_split (a := a) (c := f :: v) (by simpa [List.append_assoc] using hg) hp
  exact ⟨g₀, by simpa [List.append_assoc] using hg₀, hi⟩

/-- The pairs that are neither reductions nor reduced: on the first states, on the last ones, or
in the middle. -/
theorem pair_cases : ∀ e f : Label, pre e f = none → (∀ x y : Label, pre x y ≠ some [e, f]) →
    f ≤ 1 ∧ e ≤ 3 ∨ 5 ≤ e ∧ 3 ≤ f ∨ 2 ≤ e ∧ e ≤ 4 ∧ 2 ≤ f ∧ f ≤ 4 := by
  decide +kernel

/-- The pairs without a reduction: on the first states, on the last ones, or in the middle. -/
theorem pair_cases' : ∀ e f : Label, pre e f = none →
    f ≤ 1 ∨ 5 ≤ e ∨ 2 ≤ e ∧ e ≤ 4 ∧ 2 ≤ f ∧ f ≤ 4 := by
  decide +kernel

/-- A reduction into one of the last two states, after one of the first two. -/
theorem pre_first : ∀ f o : Label, f ≤ 1 → 5 ≤ o →
    (f = 0 ∧ o = 6) ∨ ∃ b, pre f o = some [b] ∧
      ∀ e : Label, e ≤ 3 → pre e f = none → (∀ x y : Label, pre x y ≠ some [e, f]) →
        (pre e b).isSome ∧ pre e b ≠ some [] := by
  decide +kernel

/-- A reduction out of one of the first two states, before one of the last two. -/
theorem pre_last : ∀ o e : Label, o ≤ 1 → 5 ≤ e →
    (o = 0 ∧ e = 6) ∨ ∃ a, pre o e = some [a] ∧
      ∀ f : Label, 3 ≤ f → pre e f = none → (∀ x y : Label, pre x y ≠ some [e, f]) →
        (pre a f).isSome ∧ pre a f ≠ some [] := by
  decide +kernel

/-- A reduction out of one of the first two states into one of the middle ones. -/
theorem pre_middle : ∀ o e f : Label, o ≤ 1 → 2 ≤ e → e ≤ 4 → 2 ≤ f → f ≤ 4 → pre e f = none →
    (∃ a, pre o e = some [a] ∧ (pre a f).isSome ∧ pre a f ≠ some []) ∨
      ∃ a b, pre o e = some [a, b] ∧ (pre b f).map List.length = some 2 := by
  decide +kernel

/-- An H-shaped piece on a reduced pair moves no other state. -/
theorem moves_of_pre : ∀ x y e f : Label, pre x y = some [e, f] →
    leftMoves e f = [] ∧ rightMoves e f = [] := by
  decide +kernel

/-- The first states on which an H-shaped piece can stand before `06`. -/
theorem eq_of_first : ∀ e : Label, e ≤ 3 → pre e 0 = none →
    (∀ x y : Label, pre x y ≠ some [e, 0]) → e = 0 ∨ e = 1 := by
  decide +kernel

/-- The last states on which an H-shaped piece can stand after `06`. -/
theorem eq_of_last : ∀ f : Label, 3 ≤ f → pre 6 f = none →
    (∀ x y : Label, pre x y ≠ some [6, f]) → f = 5 ∨ f = 6 := by
  decide +kernel

/-- A stuck pair is neither `00` nor `66`. -/
theorem not_special_of_isStuck : ∀ e f : Label, IsStuck e f →
    (e, f) ∉ ([(0, 0), (6, 6)] : List (Label × Label)) := by
  decide +kernel

/-- An H-shaped piece on the first states, next to a reduction on its right. -/
theorem Grow.hGood_first {u c : List Label} {e f o : Label} {g : List Layer}
    (hg : Grow (u ++ [e, f] ++ o :: c) g) (hn : pre e f = none)
    (hnot : ∀ x y : Label, pre x y ≠ some [e, f]) (hf : f ≤ 1) (he : e ≤ 3) (ho : 5 ≤ o) :
    HGood u e f (o :: c) (g ++ PlanarWebSignature.shift u.length (hPiece 0)) := by
  rcases pre_first f o hf ho with ⟨rfl, rfl⟩ | ⟨b, hb, hbe⟩
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_right (show pre 0 6 = some [] from rfl)
    have hW : Iso 0 (g ++ PlanarWebSignature.shift u.length (hPiece 0))
        (g₀ ++ PlanarWebSignature.shift u.length (fork 0 ++ fork 1)) := by
      simpa using hg₀.iso_local (k := 0) (P := hPiece 0) hi
        (R := fork 0 ++ fork 1) (by simpa [piece, shift] using cup_hPiece_right)
    obtain rfl | rfl := eq_of_first e he hn hnot
    · have h₁ := Grow.extend (a := u) (c := c) (by simpa [List.append_assoc] using hg₀)
        (show pre 0 3 = some [0] from rfl)
      have h₂ := Grow.extend (a := u ++ [0]) (c := c) (by simpa [List.append_assoc] using h₁)
        (show pre 1 5 = some [3] from rfl)
      refine .inr ⟨u, 0, 1, 5 :: c, _, by simpa [List.append_assoc] using h₂, ?_,
        .inr (by simp), ?_, ?_⟩
      · refine hW.trans ?_
        simpa [piece, shift_append, shift_fork, List.append_assoc] using Iso.refl 0 _
      · simp [leftMoves, moved_nil]
      · exact .inr ⟨[], 6, 5, c, by simp [rightMoves], rfl, rfl⟩
    · have h₁ := Grow.extend (a := u) (c := c) (by simpa [List.append_assoc] using hg₀)
        (show pre 0 4 = some [1] from rfl)
      have h₂ := Grow.extend (a := u ++ [0]) (c := c) (by simpa [List.append_assoc] using h₁)
        (show pre 1 6 = some [4] from rfl)
      refine .inr ⟨u, 0, 1, 6 :: c, _, by simpa [List.append_assoc] using h₂, ?_,
        .inr (by simp), ?_, ?_⟩
      · refine hW.trans ?_
        simpa [piece, shift_append, shift_fork, List.append_assoc] using Iso.refl 0 _
      · simp [leftMoves, moved_nil]
      · simp [rightMoves, moved_nil]
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_right hb
    obtain ⟨hl, hne⟩ := hbe e he hn hnot
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
    replace hne : l ≠ [] := fun h => hne (h ▸ hl)
    obtain ⟨g₁, hg₁, hi₁⟩ :=
      Grow.exists_split (a := u) (c := c) (by simpa [List.append_assoc] using hg₀) hl
    have hi₂ : Iso 0 g
        (g₁ ++ PlanarWebSignature.shift u.length (piece l.length ++ fork 1)) := by
      refine (hi.trans (hi₁.append_right _)).trans ?_
      simpa [shift_append, piece, shift_fork, List.append_assoc] using Iso.refl 0 _
    refine .inl ?_
    simpa using hg₁.reducible_local (k := 0) (P := hPiece 0) hi₂ (match l, length_pre hl, hne with
      | [_], _, _ => by simpa [piece] using fork_fork_square_left
      | [_, _], _, _ => by simpa [piece] using hPiece_fork_pentagon_left)

/-- An H-shaped piece on the last states, next to a reduction on its left. -/
theorem Grow.hGood_last {a v : List Label} {o e f : Label} {g : List Layer}
    (hg : Grow (a ++ [o] ++ [e, f] ++ v) g) (hn : pre e f = none)
    (hnot : ∀ x y : Label, pre x y ≠ some [e, f]) (he : 5 ≤ e) (hf : 3 ≤ f) (ho : o ≤ 1) :
    HGood (a ++ [o]) e f v (g ++ PlanarWebSignature.shift (a ++ [o]).length (hPiece 0)) := by
  rcases pre_last o e ho he with ⟨rfl, rfl⟩ | ⟨b, hb, hbf⟩
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left (show pre 0 6 = some [] from rfl)
    have hW : Iso 0 (g ++ PlanarWebSignature.shift (a ++ [0]).length (hPiece 0))
        (g₀ ++ PlanarWebSignature.shift a.length (fork 0 ++ fork 0)) := by
      simpa using hg₀.iso_local (k := 1) (P := hPiece 0) hi
        (R := fork 0 ++ fork 0) (by simpa [piece, shift_hPiece] using cup_hPiece_left)
    obtain rfl | rfl := eq_of_last f hf hn hnot
    · have h₁ := Grow.extend (a := a) (c := v) (by simpa [List.append_assoc] using hg₀)
        (show pre 2 6 = some [5] from rfl)
      have h₂ := Grow.extend (a := a) (c := [6] ++ v) (by simpa [List.append_assoc] using h₁)
        (show pre 0 5 = some [2] from rfl)
      refine .inr ⟨a ++ [0], 5, 6, v, _, by simpa [List.append_assoc] using h₂, ?_,
        .inr (by simp), ?_, ?_⟩
      · refine hW.trans ?_
        simpa [piece, shift_append, shift_fork, List.append_assoc] using Iso.refl 0 _
      · simp [leftMoves, moved_nil]
      · simp [rightMoves, moved_nil]
    · have h₁ := Grow.extend (a := a) (c := v) (by simpa [List.append_assoc] using hg₀)
        (show pre 3 6 = some [6] from rfl)
      have h₂ := Grow.extend (a := a) (c := [6] ++ v) (by simpa [List.append_assoc] using h₁)
        (show pre 1 5 = some [3] from rfl)
      refine .inr ⟨a ++ [1], 5, 6, v, _, by simpa [List.append_assoc] using h₂, ?_,
        .inr (by simp), ?_, ?_⟩
      · refine hW.trans ?_
        simpa [piece, shift_append, shift_fork, List.append_assoc] using Iso.refl 0 _
      · exact .inr ⟨a, 0, 1, [], by simp [leftMoves], rfl, rfl⟩
      · simp [rightMoves, moved_nil]
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hb
    obtain ⟨hl, hne⟩ := hbf f hf hn hnot
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hl
    replace hne : l ≠ [] := fun h => hne (h ▸ hl)
    obtain ⟨g₁, hg₁, hi₁⟩ :=
      Grow.exists_split (a := a) (c := v) (by simpa [List.append_assoc] using hg₀) hl
    have hi₂ : Iso 0 g
        (g₁ ++ PlanarWebSignature.shift a.length (piece l.length ++ fork 0)) := by
      refine (hi.trans (hi₁.append_right _)).trans ?_
      simpa [shift_append, piece, shift_fork, List.append_assoc] using Iso.refl 0 _
    refine .inl ?_
    simpa using hg₁.reducible_local (k := 1) (P := hPiece 0) hi₂ (match l, length_pre hl, hne with
      | [_], _, _ => by simpa [piece, shift_hPiece] using fork_fork_square_right
      | [_, _], _, _ => by simpa [piece, shift_hPiece] using hPiece_fork_pentagon_right)

/-- An H-shaped piece on two middle states, next to a reduction on its left. -/
theorem Grow.reducible_middle {a v : List Label} {o e f : Label} {g : List Layer}
    (hg : Grow (a ++ [o] ++ [e, f] ++ v) g) (hn : pre e f = none) (he : 2 ≤ e) (he' : e ≤ 4)
    (hf : 2 ≤ f) (hf' : f ≤ 4) (ho : o ≤ 1) :
    Reducible 0 (g ++ PlanarWebSignature.shift (a ++ [o]).length (hPiece 0)) := by
  rcases pre_middle o e f ho he he' hf hf' hn with ⟨b, hl, hb, hne⟩ | ⟨b₁, b, hl, hb⟩
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hl
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hb
    replace hne : m ≠ [] := fun h => hne (h ▸ hm)
    obtain ⟨g₁, hg₁, hi₁⟩ :=
      Grow.exists_split (a := a) (c := v) (by simpa [List.append_assoc] using hg₀) hm
    have hi₂ : Iso 0 g (g₁ ++ PlanarWebSignature.shift a.length (piece m.length ++ fork 0)) := by
      refine (hi.trans (hi₁.append_right _)).trans ?_
      simpa [shift_append, piece, shift_fork, List.append_assoc] using Iso.refl 0 _
    simpa using hg₁.reducible_local (k := 1) (P := hPiece 0) hi₂ (match m, length_pre hm, hne with
      | [_], _, _ => by simpa [piece, shift_hPiece] using fork_fork_square_right
      | [_, _], _, _ => by simpa [piece, shift_hPiece] using hPiece_fork_pentagon_right)
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hl
    obtain ⟨m, hm, hm₂⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨g₁, hg₁, hi₁⟩ :=
      Grow.exists_split (a := a ++ [b₁]) (c := v) (by simpa [List.append_assoc] using hg₀) hm
    have hi₂ : Iso 0 g
        (g₁ ++ shift a.length (shift 1 (piece m.length) ++ hPiece 0)) := by
      refine (hi.trans (hi₁.append_right _)).trans ?_
      simpa [shift_append, piece, List.append_assoc] using Iso.refl 0 _
    simpa using Grow.reducible_local (σ := b₁ :: m) (C := v) (k := 1) (P := hPiece 0)
      (by simpa [List.append_assoc] using hg₁) hi₂ (match m, hm₂ with
      | [_, _], _ => by simpa [piece, shift_hPiece] using hPiece_pentagon)

/-- An H-shaped piece on a grown web, if all smaller webs are good and, for `00` and `66`, so are
stuck pairs of the same size. -/
theorem Grow.hGood {u v : List Label} {e f : Label} {g : List Layer}
    (hg : Grow (u ++ [e, f] ++ v) g)
    (H : ClosedBelow (vertices g + 2) (u ++ [e, f] ++ v).length)
    (Hs : ∀ a' e' f' c' g', Grow (a' ++ [e', f'] ++ c') g' → IsStuck e' f' →
      (e, f) ∈ ([(0, 0), (6, 6)] : List (Label × Label)) → vertices g' + 2 = vertices g + 2 →
        (a' ++ [e', f'] ++ c').length = (u ++ [e, f] ++ v).length →
          Reducible 0 (g' ++ PlanarWebSignature.shift a'.length (hPiece 0))) :
    HGood u e f v (g ++ PlanarWebSignature.shift u.length (hPiece 0)) := by
  by_cases hnot : ∀ x y : Label, pre x y ≠ some [e, f]
  swap
  · push Not at hnot
    obtain ⟨x, y, hp⟩ := hnot
    have hne := moves_of_pre x y e f hp
    exact .inr ⟨u, x, y, v, _, hg.extend hp, .refl _ _, .inl hp,
      by rw [hne.1, moved_nil], by rw [hne.2, moved_nil]⟩
  rcases hp : pre e f with _ | l
  swap
  · obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hp
    refine .inl ?_
    simpa using hg₀.reducible_local (k := 0) (P := hPiece 0) hi
      (match l, length_pre hp with
      | [], _ => by simpa [piece] using cup_hPiece_bigon
      | [_], _ => by simpa [piece] using fork_hPiece_triangle
      | [_, _], _ => by simpa [piece] using hPiece_hPiece_square)
  rcases pair_cases e f hp hnot with ⟨hf, he⟩ | ⟨he, hf⟩ | ⟨he, he', hf, hf'⟩
  · obtain ⟨a, x, y, c, h, hx, hy, hle⟩ :=
      exists_pair_after hg.fits (u := u ++ [e]) (e := f) (v := v) (by simp)
        (hf.trans (by decide))
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_five hx hy)
    rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
        (v := v) (by simp [h]) with
      ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩
    · simp at hle
    · exact Grow.hGood_disjoint_right (by simpa [List.append_assoc] using hg) hl
        (by simpa [List.append_assoc] using H) (by simpa [List.append_assoc] using Hs)
    · simp at hle
    · simp at hle
    · exact hg.hGood_first hp hnot hf he hy
  · obtain ⟨a, x, y, c, h, hx, hy, hlt⟩ :=
      exists_pair_before hg.fits (u := u) (e := e) (v := f :: v) (by simp)
        (le_trans (by decide) he)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_one hx hy)
    rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
        (v := v) (by simp [h]) with
      ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · exact Grow.hGood_disjoint_left (by simpa [List.append_assoc] using hg) hl
        (by simpa [List.append_assoc] using H) (by simpa [List.append_assoc] using Hs)
    · simp at hlt
    · simp at hlt
    · exact hg.hGood_last hp hnot he hf hx
    · simp at hlt
  · obtain ⟨a, x, y, c, h, hx, hy, hlt⟩ :=
      exists_pair_before hg.fits (u := u) (e := e) (v := f :: v) (by simp) he
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_one hx hy)
    rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
        (v := v) (by simp [h]) with
      ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · exact Grow.hGood_disjoint_left (by simpa [List.append_assoc] using hg) hl
        (by simpa [List.append_assoc] using H) (by simpa [List.append_assoc] using Hs)
    · simp at hlt
    · simp at hlt
    · exact .inl (hg.reducible_middle hp he he' hf hf' hx)
    · simp at hlt

/-- A join on a good web. -/
theorem Good.join {V n : ℕ} (H : ClosedBelow V n) {l : List Layer} {a c : ℕ} (h : Good l)
    (hl : exec 0 l = some (a + 2 + c)) (hV : vertices l + 1 ≤ V) (hn : a + 2 + c < n) :
    Good (l ++ PlanarWebSignature.shift a (G2Layers.join 0)) := by
  refine h.append hl fun π g hg hπ hg' => ?_
  obtain ⟨u, e, f, v, rfl, rfl⟩ : ∃ u e f v, π = u ++ [e, f] ++ v ∧ u.length = a := by
    obtain ⟨e, r, hr⟩ := List.exists_cons_of_ne_nil (l := π.drop a) (by simp; omega)
    obtain ⟨f, v, rfl⟩ := List.exists_cons_of_ne_nil (l := r) (by
      rintro rfl
      have := congrArg List.length hr
      simp at this
      omega)
    exact ⟨π.take a, e, f, v, by simp [← hr], by simp; omega⟩
  refine (H u e f v g hg).1 1 _ LowerPiece.join ?_
  simp only [vertices_join, List.length_append, List.length_cons, List.length_nil] at hπ ⊢
  omega

/-- A join on a grown web. -/
theorem Grow.good_join {u v : List Label} {e f : Label} {g : List Layer}
    (hg : Grow (u ++ [e, f] ++ v) g)
    (H : ClosedBelow (vertices g + 1) (u ++ [e, f] ++ v).length) :
    Good (g ++ PlanarWebSignature.shift u.length (G2Layers.join 0)) := by
  rcases hp : pre e f with _ | l
  swap
  · obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hp
    refine .inl ?_
    simpa using hg₀.reducible_local (k := 0) (P := G2Layers.join 0) hi
      (match l, length_pre hp with
      | [], _ => by simpa [piece] using cup_join_monogon
      | [_], _ => by simpa [piece] using fork_join_bigon
      | [_, _], _ => by simpa [piece] using hPiece_join_triangle)
  have hP := LowerPiece.join
  rcases pair_cases' e f hp with hf | he | ⟨he, he', hf, hf'⟩
  · obtain ⟨a, x, y, c, h, hx, hy, hle⟩ :=
      exists_pair_after hg.fits (u := u ++ [e]) (e := f) (v := v) (by simp)
        (hf.trans (by decide))
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_five hx hy)
    rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
        (v := v) (by simp [h]) with
      ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩
    · simp at hle
    · exact Grow.good_disjoint_right (by simpa [List.append_assoc] using hg) hl hP
        (by simpa [List.append_assoc] using H)
    · simp at hle
    · simp at hle
    · rcases pre_first f y hf hy with ⟨rfl, rfl⟩ | ⟨b, hb, -⟩
      · obtain ⟨g₀, hg₀, hi⟩ := hg.split_right (show pre 0 6 = some [] from rfl)
        obtain ⟨p, q, hpq⟩ := exists_pre_singleton e
        refine (Grow.extend (a := u) (c := c) (by simpa [List.append_assoc] using hg₀)
          hpq).good.of_iso ?_
        simpa [piece] using hg₀.iso_local (k := 0) (P := G2Layers.join 0) hi (R := fork 0)
          (by simpa [piece, shift] using cup_join_right)
      · obtain ⟨g₀, hg₀, hi⟩ := hg.split_right hb
        have hV : vertices g = vertices g₀ + 1 := by simpa [piece] using hi.vertices_eq
        refine ((H u e b c g₀ (by simpa [List.append_assoc] using hg₀)).2
          (.inr ⟨?_, ?_⟩)).good.of_iso
          (by
            simpa using hg₀.iso_local (k := 0) (P := G2Layers.join 0) hi (R := hPiece 0)
              (by simpa [piece, shift_fork] using fork_join_right))
        · omega
        · simp
  · obtain ⟨a, x, y, c, h, hx, hy, hlt⟩ :=
      exists_pair_before hg.fits (u := u) (e := e) (v := f :: v) (by simp)
        (le_trans (by decide) he)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_one hx hy)
    rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
        (v := v) (by simp [h]) with
      ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · exact Grow.good_disjoint_left (by simpa [List.append_assoc] using hg) hl hP
        (by simpa [List.append_assoc] using H)
    · simp at hlt
    · simp at hlt
    · rcases pre_last x y hx he with ⟨rfl, rfl⟩ | ⟨b, hb, -⟩
      · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left (show pre 0 6 = some [] from rfl)
        obtain ⟨p, q, hpq⟩ := exists_pre_singleton f
        refine (Grow.extend (a := a) (c := v) (by simpa [List.append_assoc] using hg₀)
          hpq).good.of_iso ?_
        simpa [piece] using hg₀.iso_local (k := 1) (P := G2Layers.join 0) hi (R := fork 0)
          (by simpa [piece, shift_join] using cup_join_left)
      · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hb
        have hV : vertices g = vertices g₀ + 1 := by simpa [piece] using hi.vertices_eq
        refine ((H a b f v g₀ (by simpa [List.append_assoc] using hg₀)).2
          (.inr ⟨?_, ?_⟩)).good.of_iso
          (by
            simpa using hg₀.iso_local (k := 1) (P := G2Layers.join 0) hi (R := hPiece 0)
              (by simpa [piece, shift_join, hPiece] using Iso.refl 2 _))
        · omega
        · simp
    · simp at hlt
  · obtain ⟨a, x, y, c, h, hx, hy, hlt⟩ :=
      exists_pair_before hg.fits (u := u) (e := e) (v := f :: v) (by simp) he
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_one hx hy)
    rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
        (v := v) (by simp [h]) with
      ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, -, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · exact Grow.good_disjoint_left (by simpa [List.append_assoc] using hg) hl hP
        (by simpa [List.append_assoc] using H)
    · simp at hlt
    · simp at hlt
    · rcases pre_middle x y f hx he he' hf hf' hp with ⟨b, hb, -, -⟩ | ⟨b₁, b, hb, hm⟩
      · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hb
        have hV : vertices g = vertices g₀ + 1 := by simpa [piece] using hi.vertices_eq
        refine ((H a b f v g₀ (by simpa [List.append_assoc] using hg₀)).2
          (.inr ⟨?_, ?_⟩)).good.of_iso
          (by
            simpa using hg₀.iso_local (k := 1) (P := G2Layers.join 0) hi (R := hPiece 0)
              (by simpa [piece, shift_join, hPiece] using Iso.refl 2 _))
        · omega
        · simp
      · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hb
        obtain ⟨m, hm, hm₂⟩ := Option.map_eq_some_iff.1 hm
        obtain ⟨g₁, hg₁, hi₁⟩ :=
          Grow.exists_split (a := a ++ [b₁]) (c := v) (by simpa [List.append_assoc] using hg₀) hm
        have hi₂ : Iso 0 g
            (g₁ ++ shift a.length (shift 1 (piece m.length) ++ hPiece 0)) := by
          refine (hi.trans (hi₁.append_right _)).trans ?_
          simpa [shift_append, piece, List.append_assoc] using Iso.refl 0 _
        refine .inl ?_
        simpa using Grow.reducible_local (σ := b₁ :: m) (C := v) (k := 1) (P := G2Layers.join 0)
          (by simpa [List.append_assoc] using hg₁) hi₂ (match m, hm₂ with
          | [_, _], _ => by simpa [piece, shift_hPiece, shift_join] using hPiece_join_square)
    · simp at hlt

/-- A cap on a grown web. -/
theorem Grow.good_cap {u v : List Label} {e f : Label} {g : List Layer}
    (hg : Grow (u ++ [e, f] ++ v) g)
    (H : ClosedBelow (vertices g) (u ++ [e, f] ++ v).length) :
    Good (g ++ PlanarWebSignature.shift u.length [(0, .cap ())]) := by
  have hP := LowerPiece.cap
  have h0 : vertices [((0 : ℕ), Piece.cap ())] = 0 := rfl
  obtain ⟨a, x, y, c, l, he, hl⟩ := exists_pre (by simp) hg.fits
  rcases exists_position (a := a) (o₁ := x) (o₂ := y) (c := c) (u := u) (e := e) (f := f)
      (v := v) (by simp [he]) with
    ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Grow.good_disjoint_left (by simpa [List.append_assoc] using hg) hl hP
      (by simpa [List.append_assoc, h0] using H)
  · exact Grow.good_disjoint_right (by simpa [List.append_assoc] using hg) hl hP
      (by simpa [List.append_assoc, h0] using H)
  · obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hl
    refine .inl ?_
    simpa using hg₀.reducible_local (k := 0) (P := [(0, Piece.cap ())]) hi
      (match l, length_pre hl with
      | [], _ => by
        simpa [piece] using ⟨0, 0, 0, _, [], [], Bad.loop, rfl, by simpa using Iso.refl 0 _⟩
      | [_], _ => by
        simpa [piece] using ⟨0, 0, 1, _, [], [], Bad.monogon, rfl, by simpa using Iso.refl 1 _⟩
      | [_, _], _ => by simpa [piece] using hPiece_cap_bigon)
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_left hl
    have hlen := length_pre hl
    have hV : vertices g = vertices g₀ + l.length := by
      simpa [vertices_piece hl] using hi.vertices_eq
    match l, hlen with
    | [], _ =>
      refine hg₀.good.of_iso ?_
      simpa [show ∀ i, shift i ([] : List Layer) = [] from fun _ => rfl] using
        hg₀.iso_local (k := 1) (P := [(0, Piece.cap ())]) hi (R := [])
        (by simpa [piece, shift] using (Iso.zigRight (n := 1) 0 le_rfl))
    | [b], _ =>
      refine ((H a b f v g₀ (by simpa [List.append_assoc] using hg₀)).1 1 _ LowerPiece.join
        (.inr ⟨?_, ?_⟩)).of_iso (by
          simpa using hg₀.iso_local (k := 1) (P := [(0, Piece.cap ())]) hi
            (R := G2Layers.join 0) (by simpa [piece, shift, G2Layers.join] using Iso.refl 2 _))
      · simp at hV ⊢; omega
      · simp
    | [b₁, b₂], _ =>
      have h₁ := (H (a ++ [b₁]) b₂ f v g₀ (by simpa [List.append_assoc] using hg₀)).1 1 _
        LowerPiece.join (.inl (by simp at hV ⊢; omega))
      refine (h₁.join H (a := a.length) (c := v.length) ?_ ?_ ?_).of_iso ?_
      · refine exec_append_some hg₀.exec_eq ?_
        have := exec_shift (show exec 2 (G2Layers.join 0) = some 1 from rfl) (a.length + 1) v.length
        simpa [Nat.add_assoc, Nat.add_comm 2, Nat.add_comm 3] using this
      · simp at hV ⊢; omega
      · simp; omega
      · simpa [shift_append, List.append_assoc, shift_join] using
          hg₀.iso_local (k := 1) (P := [(0, Piece.cap ())]) hi
            (R := G2Layers.join 1 ++ G2Layers.join 0)
            (by simpa [piece, shift] using hPiece_cap_right)
  · obtain ⟨g₀, hg₀, hi⟩ := hg.split_right hl
    have hlen := length_pre hl
    have hV : vertices g = vertices g₀ + l.length := by
      simpa [vertices_piece hl] using hi.vertices_eq
    match l, hlen with
    | [], _ =>
      refine hg₀.good.of_iso ?_
      simpa [show ∀ i, shift i ([] : List Layer) = [] from fun _ => rfl] using
        hg₀.iso_local (k := 0) (P := [(0, Piece.cap ())]) hi (R := [])
        (by simpa [piece, shift] using (Iso.zigLeft (n := 1) 0 le_rfl))
    | [b], _ =>
      refine ((H u e b c g₀ (by simpa [List.append_assoc] using hg₀)).1 1 _ LowerPiece.join
        (.inr ⟨?_, ?_⟩)).of_iso (by
          simpa using hg₀.iso_local (k := 0) (P := [(0, Piece.cap ())]) hi
            (R := G2Layers.join 0) (by
            simpa [piece, shift_fork, G2Layers.join] using fork_cap.symm))
      · simp at hV ⊢; omega
      · simp
    | [b₁, b₂], _ =>
      have h₁ := (H u e b₁ (b₂ :: c) g₀ (by simpa [List.append_assoc] using hg₀)).1 1 _
        LowerPiece.join (.inl (by simp at hV ⊢; omega))
      refine (h₁.join H (a := u.length) (c := c.length) ?_ ?_ ?_).of_iso ?_
      · refine exec_append_some hg₀.exec_eq ?_
        have := exec_shift (show exec 2 (G2Layers.join 0) = some 1 from rfl) u.length (c.length + 1)
        rw [show (u ++ e :: [b₁, b₂] ++ c).length = u.length + 2 + (c.length + 1) by simp; omega,
          this]
        congr 1
        omega
      · simp at hV ⊢; omega
      · simp; omega
      · simpa [shift_append, List.append_assoc] using
          hg₀.iso_local (k := 0) (P := [(0, Piece.cap ())]) hi
            (R := G2Layers.join 0 ++ G2Layers.join 0)
            (by simpa [piece, shift_hPiece] using hPiece_cap_left)

/-- Grown webs with a piece are good. -/
theorem closed : ∀ V n : ℕ, ClosedBelow V n := by
  intro V
  induction V using Nat.strong_induction_on with
  | _ V IH =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH' =>
      intro a e f c g hg
      have down : ∀ V' n', (V' < V ∨ V' = V ∧ n' < n) → ClosedBelow V' n' := by
        rintro V' n' (h | ⟨rfl, h⟩)
        · exact IH V' h n'
        · exact IH' n' h
      refine ⟨fun k P hP hlt => ?_, fun hlt => ?_⟩
      · have H := down _ _ hlt
        cases hP with
        | cap =>
          exact hg.good_cap (by simpa [vertices, Piece.numVertices] using H)
        | join => exact hg.good_join (by simpa using H)
      · refine hg.hGood (down _ _ hlt) fun a' e' f' c' g' hg' hs hef hV hn => ?_
        refine HGood.reducible (Grow.hGood hg' ?_ fun _ _ _ _ _ _ _ hmem _ _ => ?_) hs
        · rw [hV, hn]
          exact down _ _ hlt
        · exact absurd hmem (not_special_of_isStuck e' f' hs)

/-- A layer on a good web gives a good web. -/
theorem Good.append_layer {l : List Layer} {m m' : ℕ} {s : Layer} (h : Good l)
    (hl : exec 0 l = some m) (hs : act m s = some m') : Good (l ++ [s]) := by
  obtain ⟨i, k⟩ := s
  obtain ⟨hi, -⟩ := act_eq_some.1 hs
  refine h.append hl fun π g hg hπ _ => ?_
  subst hπ
  simp only at hi
  have hcut : π = π.take i ++ π.drop i := (List.take_append_drop i π).symm
  cases k with
  | cup _ =>
    have := Grow.extend (a := π.take i) (c := π.drop i) (by simpa using hg)
      (show pre 0 6 = some [] from rfl)
    have hlen : (π.take i).length = i := by simp [Piece.dom] at hi ⊢; omega
    simpa [piece, shift, hlen] using this.good
  | vertex _ =>
    have hlen : (π.take i).length = i := by simp [Piece.dom] at hi ⊢; omega
    have h₁ := Grow.extend (a := π.take i) (c := π.drop i) (by simpa using hg)
      (show pre 0 6 = some [] from rfl)
    have h₂ := Grow.extend (a := π.take i) (c := 6 :: π.drop i)
      (by simpa [List.append_assoc] using h₁) (show pre 0 3 = some [0] from rfl)
    refine h₂.good.of_iso ?_
    simp only [Piece.dom] at hi
    have := (cup_fork_vert.symm.shift i (π.length - i)).append_left (n := 0) (p := g)
      (by rw [hg.exec_eq]; congr 1; omega)
    simpa [piece, shift, Nat.min_eq_left (show i ≤ π.length by omega), shift_fork, fork,
      List.append_assoc] using this
  | cap _ =>
    obtain ⟨e, r, hr⟩ := List.exists_cons_of_ne_nil (l := π.drop i) (by
      simp [Piece.dom] at hi ⊢; omega)
    obtain ⟨f, c, rfl⟩ := List.exists_cons_of_ne_nil (l := r) (by
      rintro rfl
      have := congrArg List.length hr
      simp [Piece.dom] at hi this
      omega)
    have hlen : (π.take i).length = i := by simp [Piece.dom] at hi ⊢; omega
    have hg' : Grow (π.take i ++ [e, f] ++ c) g := by
      rw [hcut, hr] at hg
      simpa using hg
    have := (closed (vertices g + 1) 0 _ e f c g hg').1 0 _ LowerPiece.cap
      (.inl (by simp [vertices, Piece.numVertices]))
    simpa [shift, hlen] using this

/-- Every web from the empty word is reducible or grown. -/
theorem good_of_exec {l : List Layer} {m : ℕ} (h : exec 0 l = some m) : Good l := by
  induction l using List.reverseRecOn generalizing m with
  | nil => exact Grow.nil.good
  | append_singleton l s ih =>
    rw [exec_append] at h
    obtain ⟨m', hm, hs⟩ := Option.bind_eq_some_iff.1 h
    rw [exec_single] at hs
    exact (ih hm).append_layer hm hs

end Skein.G2Layers
