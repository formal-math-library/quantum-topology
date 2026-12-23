/-
How an H-shaped piece moves the states of a grown G2 web.
-/
import Canon.Lemmas.Skein.Spider.G2.Growth

/-!
# States under an H-shaped piece

An H-shaped piece on two states of a grown web gives a reducible web, or a grown web whose path
differs at the two states and, for the pairs `00` and `66`, at one further state on one side,
which moves by one step.  For thirteen pairs the web is always reducible.

## Main definitions

* `Skein.G2Layers.Moved`: one state moved by a list of allowed moves.
* `Skein.G2Layers.Target`, `Skein.G2Layers.HGood`: what an H-shaped piece can do.

## Main results

* `Skein.G2Layers.pre_moved`: a reduction with a moved state.
-/

namespace Skein.G2Layers

open PlanarWebSignature
open G2 (Label Fits fits_append)

attribute [local simp] shift_shift

/-- The pairs on which an H-shaped piece always gives a reducible web, apart from those with a
reduction. -/
def IsStuck (e f : Label) : Prop :=
  (e, f) ∈ ([(0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2), (4, 3), (4, 4), (5, 3),
    (5, 4), (5, 5), (5, 6)] : List (Label × Label))

instance (e f : Label) : Decidable (IsStuck e f) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- The moves of a state to the right of the two ends of an H-shaped piece. -/
def rightMoves (e f : Label) : List (Label × Label) :=
  if (e, f) = (0, 0) then [(1, 0), (3, 2), (4, 3), (6, 5)] else []

/-- The moves of a state to the left of the two ends of an H-shaped piece. -/
def leftMoves (e f : Label) : List (Label × Label) :=
  if (e, f) = (6, 6) then [(0, 1), (2, 3), (3, 4), (5, 6)] else []

/-- The states of two ends after an H-shaped piece, if the web is not reducible. -/
def Target (e f e' f' : Label) : Prop :=
  pre e' f' = some [e, f] ∨ ((e, f), (e', f')) ∈
    ([((1, 0), (0, 1)), ((0, 0), (0, 1)), ((6, 5), (5, 6)), ((6, 6), (5, 6))] :
      List ((Label × Label) × (Label × Label)))

/-- Two lists are equal if there are no moves, and differ by one move otherwise. -/
def Moved (r : List (Label × Label)) (v v' : List Label) : Prop :=
  r = [] ∧ v' = v ∨ ∃ p x y q, (x, y) ∈ r ∧ v = p ++ x :: q ∧ v' = p ++ y :: q

/-- Nothing moves if there are no moves. -/
theorem moved_nil {v v' : List Label} : Moved [] v v' ↔ v' = v := by
  simp [Moved]

/-- A move keeps the number of states. -/
theorem Moved.length_eq {r : List (Label × Label)} {v v' : List Label} (h : Moved r v v') :
    v'.length = v.length := by
  rcases h with ⟨-, rfl⟩ | ⟨p, x, y, q, -, rfl, rfl⟩ <;> simp

/-- A move inside a longer list. -/
theorem Moved.context {r : List (Label × Label)} {v v' : List Label} (h : Moved r v v')
    (a c : List Label) : Moved r (a ++ v ++ c) (a ++ v' ++ c) := by
  rcases h with ⟨hr, rfl⟩ | ⟨p, x, y, q, hm, rfl, rfl⟩
  · exact .inl ⟨hr, rfl⟩
  · exact .inr ⟨a ++ p, x, y, q ++ c, hm, by simp, by simp⟩

/-- A move in a concatenation is a move in one of the parts. -/
theorem Moved.append_cases {r : List (Label × Label)} {a b w : List Label}
    (h : Moved r (a ++ b) w) :
    (∃ a', w = a' ++ b ∧ Moved r a a') ∨ ∃ b', w = a ++ b' ∧ Moved r b b' := by
  rcases h with ⟨hr, rfl⟩ | ⟨p, x, y, q, hm, he, rfl⟩
  · exact .inl ⟨a, rfl, .inl ⟨hr, rfl⟩⟩
  · rcases List.append_eq_append_iff.1 he with ⟨d, rfl, hb⟩ | ⟨d, rfl, hd⟩
    · exact .inr ⟨d ++ y :: q, by simp, .inr ⟨d, x, y, q, hm, hb, rfl⟩⟩
    · obtain _ | ⟨d₀, d⟩ := d
      · exact .inr ⟨y :: q, by simp, .inr ⟨[], x, y, q, hm, by simpa using hd.symm, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ : x = d₀ ∧ q = d ++ b := by simpa using hd
        exact .inl ⟨p ++ y :: d, by simp, .inr ⟨p, x, y, d, hm, rfl, rfl⟩⟩

/-- A moved list of one state. -/
theorem Moved.singleton {r : List (Label × Label)} {b : Label} {l : List Label} (hr : r ≠ [])
    (h : Moved r [b] l) : ∃ y, (b, y) ∈ r ∧ l = [y] := by
  rcases h with ⟨h, -⟩ | ⟨p, x, y, q, hm, he, rfl⟩
  · exact absurd h hr
  · obtain ⟨rfl, h⟩ | ⟨-, h, -⟩ := List.singleton_eq_append_iff.1 he
    simp_all

/-- A moved list of two states. -/
theorem Moved.pair {r : List (Label × Label)} {a b : Label} {l : List Label} (hr : r ≠ [])
    (h : Moved r [a, b] l) :
    (∃ y, (a, y) ∈ r ∧ l = [y, b]) ∨ ∃ y, (b, y) ∈ r ∧ l = [a, y] := by
  rcases h with ⟨h, -⟩ | ⟨p, x, y, q, hm, he, rfl⟩
  · exact absurd h hr
  · obtain _ | ⟨p₀, _ | ⟨p₁, p⟩⟩ := p <;> simp at he
    · obtain ⟨rfl, rfl⟩ := he
      exact .inl ⟨y, hm, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := he
      exact .inr ⟨y, hm, rfl⟩

/-- A single state that a pair reduces to, moved. -/
theorem pre_moved_fork : ∀ r ∈ [rightMoves 0 0, leftMoves 6 6], ∀ z ∈ r, ∀ x y : Label,
    pre x y = some [z.1] → ∃ t ∈ r,
      (x = t.1 ∧ pre t.2 y = some [z.2]) ∨ (y = t.1 ∧ pre x t.2 = some [z.2]) := by
  decide +kernel

/-- The first of two states that a pair reduces to, moved. -/
theorem pre_moved_fst : ∀ r ∈ [rightMoves 0 0, leftMoves 6 6], ∀ z ∈ r, ∀ w x y : Label,
    pre x y = some [z.1, w] → IsStuck z.2 w ∨ ∃ t ∈ r,
      (x = t.1 ∧ pre t.2 y = some [z.2, w]) ∨ (y = t.1 ∧ pre x t.2 = some [z.2, w]) := by
  decide +kernel

/-- The second of two states that a pair reduces to, moved. -/
theorem pre_moved_snd : ∀ r ∈ [rightMoves 0 0, leftMoves 6 6], ∀ z ∈ r, ∀ w x y : Label,
    pre x y = some [w, z.1] → IsStuck w z.2 ∨ ∃ t ∈ r,
      (x = t.1 ∧ pre t.2 y = some [w, z.2]) ∨ (y = t.1 ∧ pre x t.2 = some [w, z.2]) := by
  decide +kernel

/-- One state of a reduction moved beside `00` or `66`: the moved reduction is again one, or the
H-shaped piece of it is stuck. -/
theorem pre_moved {r : List (Label × Label)} (hr : r = rightMoves 0 0 ∨ r = leftMoves 6 6)
    {x y : Label} {l l' : List Label} (h : pre x y = some l) (hm : Moved r l l') :
    (∃ x' y', pre x' y' = some l' ∧ Moved r [x, y] [x', y']) ∨
      ∃ a b, l' = [a, b] ∧ IsStuck a b := by
  have hr' : r ∈ [rightMoves 0 0, leftMoves 6 6] := by simpa using hr
  have hne : r ≠ [] := by rcases hr with rfl | rfl <;> simp [rightMoves, leftMoves]
  have wrap : ∀ {m : List Label}, (∃ t ∈ r,
      (x = t.1 ∧ pre t.2 y = some m) ∨ (y = t.1 ∧ pre x t.2 = some m)) →
      ∃ x' y', pre x' y' = some m ∧ Moved r [x, y] [x', y'] := by
    rintro m ⟨⟨c, d⟩, ht, ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
    · exact ⟨d, y, hp, .inr ⟨[], _, d, [y], ht, rfl, rfl⟩⟩
    · exact ⟨x, d, hp, .inr ⟨[x], _, d, [], ht, rfl, rfl⟩⟩
  match l, length_pre h with
  | [], _ => rcases hm with ⟨hr₀, -⟩ | ⟨p, a, b, q, -, he, -⟩ <;> simp_all
  | [a], _ =>
    obtain ⟨b, hb, rfl⟩ := hm.singleton hne
    exact .inl (wrap (pre_moved_fork r hr' _ hb x y h))
  | [a, c], _ =>
    rcases hm.pair hne with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (pre_moved_fst r hr' _ hb c x y h).symm.imp wrap fun hs => ⟨b, c, rfl, hs⟩
    · exact (pre_moved_snd r hr' _ hb a x y h).symm.imp wrap fun hs => ⟨a, b, rfl, hs⟩

end Skein.G2Layers
