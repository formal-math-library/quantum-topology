/-
The state sum of a tangle diagram code closed up by a pairing of its end points, and its behaviour
under the operations that close a tangle diagram up to a link diagram.
-/
import Canon.Lemmas.Tangle.Raw.KauffmanBracket
import Canon.Lemmas.Tangle.ClosureCode
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# The state sum of a closed-up tangle diagram code

For a tangle diagram code `D` and a pairing `κ` of its end points, `TangleB.RawPD.closedSum D κ` is
the sum over the resolutions of `D` of `(-q⁻¹) ^ i * (q + q⁻¹) ^ j`, where `i` is the number of
crossings with the `1`-resolution and `j` the number of closed curves of the resolution closed up by
`κ`.  It is the value on `κ` of the linear functional on combinations of pairings that the bracket
of `D` defines.

## Main definitions

* `TemperleyLiebB.cupCapAt`: the pairing obtained from a pairing by joining two points to each
  other and their former partners to each other.
* `TemperleyLiebB.cupsPerm`: the pairing of `2 N` bottom points in consecutive pairs.
* `TangleB.RawPD.swapWord`: crossings added one after the other at neighbouring bottom end points,
  along a word of positions and strands in front; `TangleB.RawPD.Orientation.swapWord`.
* `TangleB.RawPD.swapLetter`, `TangleB.RawPD.swapLetters`: the same for words of natural numbers
  acting on a diagram together with an orientation; `TangleB.RawPD.swapLetters_eq` compares the two.
* `TangleB.RawPD.closedSum`: the state sum of a diagram closed up by a pairing of its end points.
-/

open Equiv LaurentPolynomial

namespace TemperleyLiebB

/-- The pairing obtained from the pairing `κ` by a cup and a cap at the points `u` and `v`: the
points `u` and `v` are joined to each other, and so are the points that `κ` joined to them.  If
`κ` joins `u` to `v` already, nothing changes. -/
def cupCapAt {α : Type*} [DecidableEq α] (u v : α) (κ : Perm α) : Perm α :=
  swap (κ u) v * κ * swap (κ u) v

/-- The point joined to a given one when `2 N` points on a line are joined in consecutive
pairs: the point `2 j` to the point `2 j + 1`. -/
def cupsFun (N : ℕ) (i : Fin (2 * N)) : Fin (2 * N) :=
  ⟨if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1, by have := i.isLt; split <;> omega⟩

/-- Joining in consecutive pairs is an involution. -/
theorem cupsFun_cupsFun (N : ℕ) (i : Fin (2 * N)) : cupsFun N (cupsFun N i) = i := by
  apply Fin.ext
  simp only [cupsFun]
  have := i.isLt
  split <;> split <;> omega

/-- The pairing of `2 N` points on the bottom line and none on the top line that joins the points
`2 j` and `2 j + 1` for all `j`. -/
def cupsPerm (N : ℕ) : Perm (Fin (2 * N) ⊕ Fin 0) :=
  Equiv.sumCongr ⟨cupsFun N, cupsFun N, cupsFun_cupsFun N, cupsFun_cupsFun N⟩ (Equiv.refl _)

/-- The consecutive pairs on the bottom points. -/
theorem cupsPerm_inl (N : ℕ) (i : Fin (2 * N)) : cupsPerm N (Sum.inl i) = Sum.inl (cupsFun N i) :=
  rfl

/-- The point `2 j` is joined to the point `2 j + 1`. -/
theorem cupsPerm_even (N : ℕ) (j : ℕ) (h : 2 * j + 1 < 2 * N) :
    cupsPerm N (Sum.inl ⟨2 * j, by omega⟩) = Sum.inl ⟨2 * j + 1, h⟩ := by
  rw [cupsPerm_inl]
  refine congrArg Sum.inl (Fin.ext ?_)
  simp [cupsFun]

/-- The point `2 j + 1` is joined to the point `2 j`. -/
theorem cupsPerm_odd (N : ℕ) (j : ℕ) (h : 2 * j + 1 < 2 * N) :
    cupsPerm N (Sum.inl ⟨2 * j + 1, h⟩) = Sum.inl ⟨2 * j, by omega⟩ := by
  rw [cupsPerm_inl]
  refine congrArg Sum.inl (Fin.ext ?_)
  simp [cupsFun]

/-- The consecutive pairs form a pairing. -/
theorem cupsPerm_cupsPerm (N : ℕ) (x : Fin (2 * N) ⊕ Fin 0) : cupsPerm N (cupsPerm N x) = x := by
  rcases x with i | i
  · rw [cupsPerm_inl, cupsPerm_inl, cupsFun_cupsFun]
  · exact isEmptyElim i

/-- No point is joined to itself. -/
theorem cupsPerm_ne (N : ℕ) (x : Fin (2 * N) ⊕ Fin 0) : cupsPerm N x ≠ x := by
  rcases x with i | i
  · intro h
    rw [cupsPerm_inl] at h
    have h' := congrArg Fin.val (Sum.inl_injective h)
    simp only [cupsFun] at h'
    have := i.isLt
    split at h' <;> omega
  · exact isEmptyElim i

end TemperleyLiebB

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- A crossing added between the strands that end at the bottom end points `x.1` and `x.1 + 1`;
the strand from the upper left to the lower right is in front when `x.2` is true. -/
def swapAt (D : RawPD a b) (x : Fin (a - 1) × Bool) : RawPD a b :=
  D.swap x.1 (by have := x.1.isLt; omega) x.2

/-- Crossings added one after the other at neighbouring bottom end points: the first letter of
the word gives the first crossing, next to the diagram, and the last letter the crossing next to
the bottom line. -/
def swapWord : List (Fin (a - 1) × Bool) → RawPD a b → RawPD a b
  | [], D => D
  | x :: w, D => swapWord w (D.swapAt x)

/-- The orientation of the diagram with a crossing added. -/
def Orientation.swapAt {D : RawPD a b} (o : D.Orientation) (x : Fin (a - 1) × Bool) :
    (D.swapAt x).Orientation :=
  o.swap x.1 (by have := x.1.isLt; omega) x.2

/-- The orientation of the diagram with crossings added along a word. -/
def Orientation.swapWord : ∀ (w : List (Fin (a - 1) × Bool)) {D : RawPD a b} (_ : D.Orientation),
    (D.swapWord w).Orientation
  | [], _, o => o
  | x :: w, _, o => Orientation.swapWord w (o.swapAt x)

/-- The empty word adds no crossing. -/
@[simp]
theorem swapWord_nil (D : RawPD a b) : D.swapWord [] = D := rfl

/-- A word adds the crossing of its first letter, then those of the other letters. -/
@[simp]
theorem swapWord_cons (D : RawPD a b) (x : Fin (a - 1) × Bool) (w : List (Fin (a - 1) × Bool)) :
    D.swapWord (x :: w) = (D.swapAt x).swapWord w := rfl

/-- The crossings of a concatenated word are added one word after the other. -/
theorem swapWord_append (D : RawPD a b) (w w' : List (Fin (a - 1) × Bool)) :
    D.swapWord (w ++ w') = (D.swapWord w).swapWord w' := by
  induction w generalizing D with
  | nil => rfl
  | cons x w ih => exact ih (D.swapAt x)

/-- The word that adds crossings at the positions `a - 2`, …, `1`, `0` in turn, each with the
strand from the upper left in front: the strand from the last end point is carried to the
first place, in front of all the others. -/
def sweep (a : ℕ) : List (Fin (a - 1) × Bool) :=
  (List.finRange (a - 1)).reverse.map fun k => (k, true)

/-- The word that adds two crossings, each with the strand from the upper left in front, at
every position of a list: a full twist of two neighbouring strands for every letter. -/
def doubled (u : List (Fin (a - 1))) : List (Fin (a - 1) × Bool) :=
  u.flatMap fun k => [(k, true), (k, true)]

/-! ### Words of positions given by natural numbers -/

/-- A crossing added to an oriented diagram between the strands that end at the bottom end points
`x.1` and `x.1 + 1`, with the strand from the upper left in front when `x.2` is true; a letter
whose position is not that of two bottom end points does nothing. -/
def swapLetter (X : Σ D : RawPD a b, D.Orientation) (x : ℕ × Bool) :
    Σ D : RawPD a b, D.Orientation :=
  if hk : x.1 + 1 < a then ⟨X.1.swap x.1 hk x.2, X.2.swap x.1 hk x.2⟩ else X

/-- Crossings added to an oriented diagram one after the other along a word, the first letter
first. -/
def swapLetters (X : Σ D : RawPD a b, D.Orientation) (w : List (ℕ × Bool)) :
    Σ D : RawPD a b, D.Orientation :=
  w.foldl swapLetter X

/-- The letters of a word whose positions are those of two bottom end points. -/
def finWord (a : ℕ) (w : List (ℕ × Bool)) : List (Fin (a - 1) × Bool) :=
  w.filterMap fun x => if h : x.1 < a - 1 then some (⟨x.1, h⟩, x.2) else none

/-- The letters at positions of bottom end points, of a concatenated word. -/
theorem finWord_append (a : ℕ) (w w' : List (ℕ × Bool)) :
    finWord a (w ++ w') = finWord a w ++ finWord a w' :=
  List.filterMap_append

/-- Adding crossings to an oriented diagram along a word adds them to the diagram and carries
the orientation along. -/
theorem swapLetters_eq (X : Σ D : RawPD a b, D.Orientation) (w : List (ℕ × Bool)) :
    swapLetters X w = ⟨X.1.swapWord (finWord a w), X.2.swapWord (finWord a w)⟩ := by
  induction w generalizing X with
  | nil => rfl
  | cons x w ih =>
    show swapLetters (swapLetter X x) w = _
    rw [ih]
    by_cases hk : x.1 + 1 < a
    · have hk' : x.1 < a - 1 := by omega
      have e : finWord a (x :: w) = (⟨x.1, hk'⟩, x.2) :: finWord a w := by
        simp [finWord, hk']
      rw [e, swapLetter, dif_pos hk]
      rfl
    · have hk' : ¬ x.1 < a - 1 := by omega
      have e : finWord a (x :: w) = finWord a w := by
        simp [finWord, hk']
      rw [e, swapLetter, dif_neg hk]

/-- A word of positions of bottom end points is recovered from its positions as natural
numbers. -/
theorem finWord_map_val (a : ℕ) (w : List (Fin (a - 1) × Bool)) :
    finWord a (w.map fun x : Fin (a - 1) × Bool => (x.1.val, x.2)) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx : (x.1 : ℕ) < a - 1 := x.1.isLt
    have e : finWord a ((x.1.val, x.2) :: w.map fun x : Fin (a - 1) × Bool => (x.1.val, x.2)) =
        x :: finWord a (w.map fun x : Fin (a - 1) × Bool => (x.1.val, x.2)) := by
      simp [finWord, hx]
    rw [List.map_cons, e, ih]

/-- The sweep as a word of natural numbers: crossings at the positions `a - 2`, …, `1`, `0` in
turn, each with the strand from the upper left in front. -/
def sweepWord (a : ℕ) : List (ℕ × Bool) :=
  (sweep a).map fun x : Fin (a - 1) × Bool => (x.1.val, x.2)

/-- All letters of the sweep word are at positions of bottom end points. -/
theorem finWord_sweepWord (a : ℕ) : finWord a (sweepWord a) = sweep a :=
  finWord_map_val a (sweep a)

/-- The doubled word of a list of positions, from the word of natural numbers in which every
position is written twice with the strand from the upper left in front. -/
theorem finWord_flatMap_pair (a : ℕ) (u : List (Fin (a - 1))) :
    finWord a ((u.map fun k : Fin (a - 1) => (k.val, true, true)).flatMap
      fun x => [(x.1, x.2.1), (x.1, x.2.2)]) = doubled u := by
  have e : ((u.map fun k : Fin (a - 1) => (k.val, true, true)).flatMap
      fun x => [(x.1, x.2.1), (x.1, x.2.2)]) =
        (doubled u).map fun x : Fin (a - 1) × Bool => (x.1.val, x.2) := by
    induction u with
    | nil => rfl
    | cons k u ih =>
      simp only [List.map_cons, List.flatMap_cons, ih, doubled, List.map_append]
      rfl
  rw [e, finWord_map_val]

/-- The state sum of the diagram `D` closed up by the pairing `κ` of its end points: the sum over
all resolutions `s` of `(-q⁻¹) ^ i * (q + q⁻¹) ^ j`, where `i` is the number of crossings with the
`1`-resolution and `j` the number of closed curves of the resolution closed up by `κ`, the closed
components without crossings included.  The closed curves are the classes of the darts under the
arcs of the diagram, the arcs of the resolution at the crossings and `κ` at the end points. -/
noncomputable def closedSum (D : RawPD a b) (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) : ℤ[T;T⁻¹] :=
  ∑ s : D.State, (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
    (T 1 + T (-1)) ^ (D.loops + StateCircles.numCircles D.edge (Sum.map (D.smooth s) κ))

end RawPD

end TangleB
