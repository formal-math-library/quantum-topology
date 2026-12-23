/-
The Verma-type state sum of quantum sl(2) on a (generalised) braid word.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# The state sum of quantum `sl(2)` on a braid word

The state sum is stated over an arbitrary commutative ring with two units `t` and `Q`: `Q` is the
variable of the Jones polynomial and `t = Q ^ N` for the `N`-dimensional representation.

## Main definitions

* `MelvinMorton.gaussBinom`: Gaussian binomial coefficients.
* `MelvinMorton.Crossing`: a crossing of a generalised braid word.
* `MelvinMorton.amp`: the amplitude of a word between two labellings.
* `MelvinMorton.stateSum`, `MelvinMorton.normalisedStateSum`: the partial state sums.
-/

namespace MelvinMorton

universe u v

variable {ι : Type u} [DecidableEq ι] {R : Type v} [CommRing R]

/-- The Gaussian binomial coefficient `[n choose k]` evaluated at an element `Q` of a
commutative ring, by the Pascal rule `[n+1, k+1] = [n, k] + Q ^ (k+1) * [n, k+1]`. -/
def gaussBinom (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussBinom Q n k + Q ^ (k + 1) * gaussBinom Q n (k + 1)

/-- At `Q = 1` the Gaussian binomial coefficient is the binomial coefficient. -/
theorem gaussBinom_one (n k : ℕ) : gaussBinom (1 : R) n k = (n.choose k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussBinom]
  | succ n ih =>
    cases k with
    | zero => simp [gaussBinom]
    | succ k => simp [gaussBinom, ih, Nat.choose_succ_succ]

/-- Gaussian binomial coefficients commute with ring homomorphisms. -/
theorem map_gaussBinom {S : Type*} [CommRing S] (f : R →+* S) (Q : R) (n k : ℕ) :
    f (gaussBinom Q n k) = gaussBinom (f Q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussBinom]
  | succ n ih =>
    cases k with
    | zero => simp [gaussBinom]
    | succ k => simp [gaussBinom, ih]

/-- A crossing of a generalised braid word on strand positions `ι`: the two positions
that it exchanges (`left ≠ right`) and its sign (`pos = true` for a positive crossing). -/
structure Crossing (ι : Type u) where
  /-- the first position -/
  left : ι
  /-- the second position -/
  right : ι
  /-- the two positions differ -/
  ne : left ≠ right
  /-- the sign of the crossing -/
  pos : Bool

namespace Crossing

/-- The largest number of units that the crossing `c` can move in the labelling `s`:
the label of the strand that loses them. -/
def bound (c : Crossing ι) (s : ι → ℕ) : ℕ :=
  if c.pos then s c.left else s c.right

/-- The labelling after the crossing `c` when `n` units change strands: a positive
crossing sends the labels `(k, l)` at `(left, right)` to `(l + n, k - n)`, a negative one
to `(l - n, k + n)`. -/
def move (c : Crossing ι) (s : ι → ℕ) (n : ℕ) : ι → ℕ :=
  if c.pos then
    Function.update (Function.update s c.left (s c.right + n)) c.right (s c.left - n)
  else
    Function.update (Function.update s c.left (s c.right - n)) c.right (s c.left + n)

/-- The weight of the crossing `c` in the labelling `s` when `n` units change strands.
With `k`, `l` the labels at `left`, `right`: for a positive crossing
`t ^ l * Q ^ (-l * (k + 1)) * [l + n choose n]_Q * ∏ a < n, (1 - t * Q ^ (a - k))`, for a
negative one `t ^ (-k) * Q ^ (k * (l - n + 1)) * [k + n choose n]_Q *
∏ a < n, (1 - t⁻¹ * Q ^ (l - a))`. -/
def weight (t Q : Rˣ) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) : R :=
  if c.pos then
    (t : R) ^ s c.right * ((Q⁻¹ : Rˣ) : R) ^ (s c.right * (s c.left + 1)) *
      gaussBinom (Q : R) (s c.right + n) n *
      ∏ a ∈ Finset.range n, (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (s c.left - a))
  else
    ((t⁻¹ : Rˣ) : R) ^ s c.left * (Q : R) ^ (s c.left * (s c.right - n + 1)) *
      gaussBinom (Q : R) (s c.left + n) n *
      ∏ a ∈ Finset.range n, (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (s c.right - a))

/-- The transposition of the two positions of a crossing. -/
def swap (c : Crossing ι) : Equiv.Perm ι := Equiv.swap c.left c.right

/-- The sign of a crossing as an integer: `1` or `-1`. -/
def sign (c : Crossing ι) : ℤ := if c.pos then 1 else -1

end Crossing

/-- The weight of a positive crossing in terms of the labels `k`, `l` at its left and right
position and the number `n` of units moved:
`t ^ l * Q ^ (-l * (k + 1)) * [l + n choose n]_Q * ∏ a < n, (1 - t * Q ^ (a - k))`. -/
def wpos (t Q : Rˣ) (k l n : ℕ) : R :=
  (t : R) ^ l * ((Q⁻¹ : Rˣ) : R) ^ (l * (k + 1)) * gaussBinom (Q : R) (l + n) n *
    ∏ a ∈ Finset.range n, (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (k - a))

/-- The weight of a negative crossing in terms of the labels `k`, `l` at its left and right
position and the number `n` of units moved:
`t ^ (-k) * Q ^ (k * (l - n + 1)) * [k + n choose n]_Q * ∏ a < n, (1 - t⁻¹ * Q ^ (l - a))`. -/
def wneg (t Q : Rˣ) (k l n : ℕ) : R :=
  ((t⁻¹ : Rˣ) : R) ^ k * (Q : R) ^ (k * (l - n + 1)) * gaussBinom (Q : R) (k + n) n *
    ∏ a ∈ Finset.range n, (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (l - a))

omit [DecidableEq ι] in
/-- The weight of a crossing depends only on the labels at its two positions: it is `wpos`
for a positive and `wneg` for a negative crossing. -/
theorem Crossing.weight_eq (t Q : Rˣ) (c : Crossing ι) (s : ι → ℕ) (n : ℕ) :
    c.weight t Q s n =
      if c.pos then wpos t Q (s c.left) (s c.right) n else wneg t Q (s c.left) (s c.right) n :=
  rfl

variable [Fintype ι]

/-- The amplitude of a word `w` of crossings (the first crossing of the list acts first)
between a labelling `s` below and a labelling `s'` above, for an arbitrary weight function
`W c s n` of the crossing `c`, the labelling `s` below it and the number `n` of units moved:
the sum over all ways to move units at the crossings of the product of the weights. -/
def ampOf (W : Crossing ι → (ι → ℕ) → ℕ → R) : List (Crossing ι) → (ι → ℕ) → (ι → ℕ) → R
  | [], s, s' => if s = s' then 1 else 0
  | c :: w, s, s' =>
    ∑ n ∈ Finset.range (c.bound s + 1), W c s n * ampOf W w (c.move s n) s'

/-- The amplitude of the empty word. -/
theorem ampOf_nil (W : Crossing ι → (ι → ℕ) → ℕ → R) (s s' : ι → ℕ) :
    ampOf W [] s s' = if s = s' then 1 else 0 := by
  rw [ampOf]

/-- The amplitude of a word for the weights `Crossing.weight t Q` of quantum `sl(2)`. -/
def amp (t Q : Rˣ) (w : List (Crossing ι)) (s s' : ι → ℕ) : R :=
  ampOf (fun c => c.weight t Q) w s s'

/-- The amplitude of the empty word is the Kronecker delta. -/
theorem amp_nil (t Q : Rˣ) (s s' : ι → ℕ) :
    amp t Q ([] : List (Crossing ι)) s s' = if s = s' then 1 else 0 := rfl

/-- The amplitude of a word unfolds along its first crossing. -/
theorem amp_cons (t Q : Rˣ) (c : Crossing ι) (w : List (Crossing ι)) (s s' : ι → ℕ) :
    amp t Q (c :: w) s s' =
      ∑ n ∈ Finset.range (c.bound s + 1), c.weight t Q s n * amp t Q w (c.move s n) s' := rfl

/-- The permutation of the strand positions induced by a word: the strand that starts at
position `x` below ends at position `wordPerm w x` above. -/
def wordPerm : List (Crossing ι) → Equiv.Perm ι
  | [] => 1
  | c :: w => wordPerm w * c.swap

/-- The exponent sum of a word: the number of positive minus the number of negative
crossings. -/
def exponentSum (w : List (Crossing ι)) : ℤ := (w.map Crossing.sign).sum

/-- The labellings with all labels at most `M` and label `0` at the base position `o`. -/
def box (o : ι) (M : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (M + 1)).filter fun s => s o = 0

/-- The partial state sum of a word: the sum over the labellings `s` in `box o M` of
`Q ^ (∑ i, s i) * amp t Q w s s` (the strand at `o` is cut open and labelled `0`, the
others are closed up). -/
def stateSum (t Q : Rˣ) (w : List (Crossing ι)) (o : ι) (M : ℕ) : R :=
  ∑ s ∈ box o M, (Q : R) ^ (∑ i, s i) * amp t Q w s s

/-- The normalised partial state sum: `stateSum` times `(Q / t) ^ ((m - 1 - e) / 2)`,
`m` the number of strands and `e` the exponent sum of the word. For a braid word whose
closure is a knot, `t = Q ^ N` and `M ≥ N - 1` this is the coloured Jones polynomial of the
closure in the normalisation with value `1` on the unknot. -/
def normalisedStateSum (t Q : Rˣ) (w : List (Crossing ι)) (o : ι) (M : ℕ) : R :=
  ((Q * t⁻¹) ^ (((Fintype.card ι : ℤ) - 1 - exponentSum w) / 2) : Rˣ) * stateSum t Q w o M

end MelvinMorton
