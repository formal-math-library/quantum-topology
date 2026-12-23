/-
The biangle invariant of Bonahon and Wong on pictures: definitions.
-/
import Canon.QuantumTrace.Trace

/-!
# The biangle invariant on pictures

Bonahon and Wong attach a scalar to every stated tangle of a biangle (Proposition 13 of *Quantum
traces*).  They compute it from a picture of the tangle in bridge position: the biangle, drawn as
a vertical strip whose two edges are oriented in parallel, is swept from the left edge to the
right edge and cut into slices, each of which holds one elementary piece beside through strands,
and the scalar is the sum, over all the states of the cuts, of the products of the values of the
slices.

This file defines that state sum with no topology.  A picture is a word of slices
(`List Skein.Biangle.Slice`); the states of the ends on an edge or on a cut are a list of signs,
from the lowest end to the highest; a slice acts on the free module over these lists, a word acts
by the composite, and `Skein.Biangle.eval w W s t` is a coefficient of that composite.  The
parameters are those of Proposition 26 of the paper: `A = w⁻²`, `α = -w⁻⁵`, `β = w⁻¹`, so that
the value of an arc returning to the left edge is `Skein.IsQuantumTrace.returnValue`.

## Main definitions

* `Skein.Biangle.Piece`, `Skein.Biangle.Slice`: the elementary pieces and the slices.
* `Skein.Biangle.returnRightValue`, `Skein.Biangle.crossValue`, `Skein.Biangle.crossInvValue`:
  the values of Lemmas 14 and 22 of the paper.
* `Skein.Biangle.op w W`: the operator of the word `W`.
* `Skein.Biangle.eval w W s t`: the invariant of the picture `W` with the states `s` and `t`.
* `Skein.Biangle.shift`, `Skein.Biangle.Fits`, `Skein.Biangle.raise`: the change of the number
  of ends along a word, the words that find the ends they need, and the word pushed up.
-/

open Skein.IsQuantumTrace (returnValue)

noncomputable section

namespace Skein

namespace Biangle

/-- The elementary pieces of a picture of a biangle in bridge position: an arc returning to the
left edge, an arc returning to the right edge, a crossing, and the opposite crossing. -/
inductive Piece
  /-- An arc with both ends on the left edge (Figure 5(b) of Bonahon–Wong). -/
  | returnLeft
  /-- An arc with both ends on the right edge (Figure 5(c) of Bonahon–Wong). -/
  | returnRight
  /-- The crossing whose resolution into two through strands has the coefficient `A`
  (Figure 12 of Bonahon–Wong). -/
  | cross
  /-- The crossing whose resolution into two through strands has the coefficient `A⁻¹`. -/
  | crossInv
  deriving DecidableEq

/-- The number of ends of a piece on the left edge. -/
def Piece.source : Piece → ℕ
  | .returnRight => 0
  | _ => 2

/-- The number of ends of a piece on the right edge. -/
def Piece.target : Piece → ℕ
  | .returnLeft => 0
  | _ => 2

/-- The lists of states that the ends of a piece on the right edge can carry, each from the
lower end to the higher. -/
def Piece.outStates : Piece → List (List ℤˣ)
  | .returnLeft => [[]]
  | _ => [[1, 1], [1, -1], [-1, 1], [-1, -1]]

/-- A slice of a picture of a biangle in bridge position: `below` through strands, then the
piece, then any number of through strands above it. -/
structure Slice where
  /-- The number of through strands below the piece. -/
  below : ℕ
  /-- The piece of the slice. -/
  piece : Piece
  deriving DecidableEq

variable {R : Type*} [CommRing R]

/-- The value of an arc returning to the right edge of a biangle, with the state `ε₁` at its
higher end and `ε₂` at its lower end (Lemma 14 of Bonahon–Wong): `-A⁻³ = -w⁶` times the value
of the arc returning to the left edge with the same states. -/
def returnRightValue (w : Rˣ) (ε₁ ε₂ : ℤˣ) : R :=
  -((w ^ 6 : Rˣ) : R) * returnValue w ε₁ ε₂

/-- The value of the crossing `Skein.Biangle.Piece.cross` (Lemma 22 of Bonahon–Wong) with the
states `ε₁` (higher end) and `ε₂` (lower end) on the left edge, `ε₁'` (higher end) and `ε₂'`
(lower end) on the right edge: `A` times the value of two through strands plus `A⁻¹` times the
value of the two returning arcs, for `A = w⁻²`. -/
def crossValue (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ) : R :=
  (if ε₁ = ε₁' ∧ ε₂ = ε₂' then ((w⁻¹ ^ 2 : Rˣ) : R) else 0) +
    ((w ^ 2 : Rˣ) : R) * (returnValue w ε₁ ε₂ * returnRightValue w ε₁' ε₂')

/-- The value of the crossing `Skein.Biangle.Piece.crossInv`, with the states as in
`Skein.Biangle.crossValue`: `A⁻¹` times the value of two through strands plus `A` times the
value of the two returning arcs, for `A = w⁻²`. -/
def crossInvValue (w : Rˣ) (ε₁ ε₂ ε₁' ε₂' : ℤˣ) : R :=
  (if ε₁ = ε₁' ∧ ε₂ = ε₂' then ((w ^ 2 : Rˣ) : R) else 0) +
    ((w⁻¹ ^ 2 : Rˣ) : R) * (returnValue w ε₁ ε₂ * returnRightValue w ε₁' ε₂')

/-- The value of a piece whose ends carry the states `s` on the left edge and `t` on the right
edge, each list from the lower end to the higher; `0` for lists of the wrong lengths. -/
def Piece.weight (w : Rˣ) : Piece → List ℤˣ → List ℤˣ → R
  | .returnLeft, [ε₂, ε₁], [] => returnValue w ε₁ ε₂
  | .returnRight, [], [ε₂, ε₁] => returnRightValue w ε₁ ε₂
  | .cross, [ε₂, ε₁], [ε₂', ε₁'] => crossValue w ε₁ ε₂ ε₁' ε₂'
  | .crossInv, [ε₂, ε₁], [ε₂', ε₁'] => crossInvValue w ε₁ ε₂ ε₁' ε₂'
  | _, _, _ => 0

/-- The image of the state `s` of the left edge under a slice: the combination of the states of
the right edge that agree with `s` on the through strands, with the values of the piece as
coefficients.  It is `0` when the slice does not fit on `s.length` ends. -/
def Slice.apply (w : Rˣ) (x : Slice) (s : List ℤˣ) : List ℤˣ →₀ R :=
  if x.below + x.piece.source ≤ s.length then
    (x.piece.outStates.map fun v =>
      Finsupp.single (s.take x.below ++ v ++ s.drop (x.below + x.piece.source))
        (x.piece.weight w ((s.drop x.below).take x.piece.source) v)).sum
  else 0

/-- The operator of a slice on the free module over the states of an edge. -/
def Slice.op (w : Rˣ) (x : Slice) : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) :=
  Finsupp.lift (List ℤˣ →₀ R) R (List ℤˣ) (x.apply w)

/-- The operator of a word of slices, read from the left edge to the right edge: the first
slice acts first. -/
def op (w : Rˣ) : List Slice → ((List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R))
  | [] => LinearMap.id
  | x :: W => op w W ∘ₗ x.op w

/-- The biangle invariant of the picture `W` with the states `s` on the left edge and `t` on
the right edge: the state sum of Bonahon and Wong (Proposition 13 and formula (1) of *Quantum
traces*, at `A = w⁻²`, `α = -w⁻⁵`, `β = w⁻¹`). -/
def eval (w : Rˣ) (W : List Slice) (s t : List ℤˣ) : R :=
  op w W (Finsupp.single s 1) t

/-- The change of the number of ends along a word: the number of ends on the right edge minus
the number of ends on the left edge. -/
def shift (W : List Slice) : ℤ :=
  (W.map fun x => (x.piece.target : ℤ) - x.piece.source).sum

/-- The word `W` fits on a left edge with `n` ends: every slice finds the ends it needs. -/
def Fits : ℕ → List Slice → Prop
  | _, [] => True
  | n, x :: W => x.below + x.piece.source ≤ n ∧ Fits (n - x.piece.source + x.piece.target) W

/-- The word `W` with `a` more through strands below every slice. -/
def raise (a : ℕ) (W : List Slice) : List Slice :=
  W.map fun x => ⟨x.below + a, x.piece⟩

/-! ### The pieces -/

@[simp] theorem Piece.source_returnLeft : Piece.returnLeft.source = 2 := rfl
@[simp] theorem Piece.source_returnRight : Piece.returnRight.source = 0 := rfl
@[simp] theorem Piece.source_cross : Piece.cross.source = 2 := rfl
@[simp] theorem Piece.source_crossInv : Piece.crossInv.source = 2 := rfl
@[simp] theorem Piece.target_returnLeft : Piece.returnLeft.target = 0 := rfl
@[simp] theorem Piece.target_returnRight : Piece.returnRight.target = 2 := rfl
@[simp] theorem Piece.target_cross : Piece.cross.target = 2 := rfl
@[simp] theorem Piece.target_crossInv : Piece.crossInv.target = 2 := rfl

/-- The lists of states of the right ends of a piece are the lists of the right length. -/
theorem Piece.mem_outStates (p : Piece) (v : List ℤˣ) :
    v ∈ p.outStates ↔ v.length = p.target := by
  have h2 : ∀ ε : ℤˣ, ε = 1 ∨ ε = -1 := Int.units_eq_one_or
  cases p <;> constructor
  · intro h; simp [Piece.outStates] at h; simp [h]
  · intro h
    simp only [Piece.target_returnLeft, List.length_eq_zero_iff] at h
    simp [Piece.outStates, h]
  all_goals first
    | (intro h; simp only [Piece.outStates, List.mem_cons, List.not_mem_nil, or_false] at h
       rcases h with h | h | h | h <;> simp [h])
    | (intro h
       match v, h with
       | [a, b], _ =>
         rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [Piece.outStates])

theorem Piece.nodup_outStates (p : Piece) : p.outStates.Nodup := by
  cases p <;> simp [Piece.outStates]

/-- The value of a piece vanishes unless the lists of states have the lengths of the piece. -/
theorem Piece.weight_eq_zero_of_length_source (w : Rˣ) (p : Piece) (u v : List ℤˣ)
    (h : u.length ≠ p.source) : p.weight (R := R) w u v = 0 := by
  cases p <;> unfold Piece.weight <;> split <;> simp_all

theorem Piece.weight_eq_zero_of_length_target (w : Rˣ) (p : Piece) (u v : List ℤˣ)
    (h : v.length ≠ p.target) : p.weight (R := R) w u v = 0 := by
  cases p <;> unfold Piece.weight <;> split <;> simp_all

/-! ### The slices -/

/-- A slice kills the states of an edge on which it does not fit. -/
theorem Slice.apply_of_length_lt (w : Rˣ) (x : Slice) (s : List ℤˣ)
    (h : s.length < x.below + x.piece.source) : x.apply (R := R) w s = 0 := by
  simp [Slice.apply, Nat.not_le.mpr h]

/-- The image of a state under a slice, with the state written as the through strands below
the piece, the ends of the piece and the through strands above it. -/
theorem Slice.apply_append (w : Rˣ) (k : ℕ) (p : Piece) (a u b : List ℤˣ) (ha : a.length = k)
    (hu : u.length = p.source) :
    Slice.apply (R := R) w ⟨k, p⟩ (a ++ u ++ b) =
      (p.outStates.map fun v => Finsupp.single (a ++ v ++ b) (p.weight w u v)).sum := by
  subst ha
  have h : List.drop (a.length + u.length) a = [] :=
    List.drop_eq_nil_of_le (Nat.le_add_right _ _)
  simp [Slice.apply, List.drop_append, ← hu, h]

/-- An arc returning to the left edge joins two consecutive ends and multiplies by its value. -/
theorem Slice.apply_returnLeft (w : Rˣ) (k : ℕ) (a b : List ℤˣ) (ε₂ ε₁ : ℤˣ)
    (ha : a.length = k) :
    Slice.apply (R := R) w ⟨k, .returnLeft⟩ (a ++ ε₂ :: ε₁ :: b) =
      Finsupp.single (a ++ b) (returnValue w ε₁ ε₂) := by
  have h := Slice.apply_append (R := R) w k .returnLeft a [ε₂, ε₁] b ha rfl
  simpa [Piece.outStates, Piece.weight] using h

/-- An arc returning to the right edge creates two consecutive ends with opposite states. -/
theorem Slice.apply_returnRight (w : Rˣ) (k : ℕ) (a b : List ℤˣ) (ha : a.length = k) :
    Slice.apply (R := R) w ⟨k, .returnRight⟩ (a ++ b) =
      Finsupp.single (a ++ 1 :: -1 :: b) (returnRightValue w (-1) 1) +
        Finsupp.single (a ++ -1 :: 1 :: b) (returnRightValue w 1 (-1)) := by
  have h := Slice.apply_append (R := R) w k .returnRight a [] b ha rfl
  simpa [Piece.outStates, Piece.weight, returnRightValue, returnValue] using h

/-- A crossing acts on two consecutive ends by its four values with given states on the left. -/
theorem Slice.apply_cross (w : Rˣ) (k : ℕ) (a b : List ℤˣ) (ε₂ ε₁ : ℤˣ) (ha : a.length = k) :
    Slice.apply (R := R) w ⟨k, .cross⟩ (a ++ ε₂ :: ε₁ :: b) =
      Finsupp.single (a ++ 1 :: 1 :: b) (crossValue w ε₁ ε₂ 1 1) +
        (Finsupp.single (a ++ 1 :: -1 :: b) (crossValue w ε₁ ε₂ (-1) 1) +
          (Finsupp.single (a ++ -1 :: 1 :: b) (crossValue w ε₁ ε₂ 1 (-1)) +
            Finsupp.single (a ++ -1 :: -1 :: b) (crossValue w ε₁ ε₂ (-1) (-1)))) := by
  have h := Slice.apply_append (R := R) w k .cross a [ε₂, ε₁] b ha rfl
  simpa [Piece.outStates, Piece.weight] using h

/-- The opposite crossing acts on two consecutive ends by its four values with given states on
the left. -/
theorem Slice.apply_crossInv (w : Rˣ) (k : ℕ) (a b : List ℤˣ) (ε₂ ε₁ : ℤˣ) (ha : a.length = k) :
    Slice.apply (R := R) w ⟨k, .crossInv⟩ (a ++ ε₂ :: ε₁ :: b) =
      Finsupp.single (a ++ 1 :: 1 :: b) (crossInvValue w ε₁ ε₂ 1 1) +
        (Finsupp.single (a ++ 1 :: -1 :: b) (crossInvValue w ε₁ ε₂ (-1) 1) +
          (Finsupp.single (a ++ -1 :: 1 :: b) (crossInvValue w ε₁ ε₂ 1 (-1)) +
            Finsupp.single (a ++ -1 :: -1 :: b) (crossInvValue w ε₁ ε₂ (-1) (-1)))) := by
  have h := Slice.apply_append (R := R) w k .crossInv a [ε₂, ε₁] b ha rfl
  simpa [Piece.outStates, Piece.weight] using h

/-- A state of an edge with at least `k + n` ends is the `k` lowest ends, then `n` ends, then
the others. -/
theorem exists_eq_append_of_le (s : List ℤˣ) (k n : ℕ) (h : k + n ≤ s.length) :
    ∃ a u b : List ℤˣ, s = a ++ u ++ b ∧ a.length = k ∧ u.length = n :=
  ⟨s.take k, (s.drop k).take n, s.drop (k + n), by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop],
    by simp; omega, by simp; omega⟩

@[simp] theorem Slice.op_single (w : Rˣ) (x : Slice) (s : List ℤˣ) (c : R) :
    x.op w (Finsupp.single s c) = c • x.apply w s := by
  simp [Slice.op]

/-! ### Words -/

@[simp] theorem op_nil (w : Rˣ) : op (R := R) w [] = LinearMap.id := rfl

@[simp] theorem op_cons (w : Rˣ) (x : Slice) (W : List Slice) :
    op (R := R) w (x :: W) = op w W ∘ₗ x.op w := rfl

theorem op_singleton (w : Rˣ) (x : Slice) : op (R := R) w [x] = x.op w := by
  simp

/-- The operator of a concatenation of words is the composite of the operators, the first word
acting first. -/
theorem op_append (w : Rˣ) (W₁ W₂ : List Slice) :
    op (R := R) w (W₁ ++ W₂) = op w W₂ ∘ₗ op w W₁ := by
  induction W₁ with
  | nil => simp
  | cons x W ih => simp [ih, LinearMap.comp_assoc]

/-- The invariant of the empty picture: the through strands keep their states. -/
theorem eval_nil (w : Rˣ) (s t : List ℤˣ) :
    eval (R := R) w [] s t = if s = t then 1 else 0 := by
  simp [eval, Finsupp.single_apply]

/-- The invariant of a picture in terms of the operator of its first slice. -/
theorem eval_cons (w : Rˣ) (x : Slice) (W : List Slice) (s t : List ℤˣ) :
    eval (R := R) w (x :: W) s t = op w W (x.apply w s) t := by
  simp [eval]

@[simp] theorem shift_nil : shift [] = 0 := rfl

@[simp] theorem shift_cons (x : Slice) (W : List Slice) :
    shift (x :: W) = (x.piece.target : ℤ) - x.piece.source + shift W := by
  simp [shift]

@[simp] theorem shift_append (W₁ W₂ : List Slice) : shift (W₁ ++ W₂) = shift W₁ + shift W₂ := by
  simp [shift]

@[simp] theorem fits_nil (n : ℕ) : Fits n [] := trivial

@[simp] theorem fits_cons (n : ℕ) (x : Slice) (W : List Slice) :
    Fits n (x :: W) ↔
      x.below + x.piece.source ≤ n ∧ Fits (n - x.piece.source + x.piece.target) W :=
  Iff.rfl

@[simp] theorem raise_nil (a : ℕ) : raise a [] = [] := rfl

@[simp] theorem raise_cons (a : ℕ) (x : Slice) (W : List Slice) :
    raise a (x :: W) = ⟨x.below + a, x.piece⟩ :: raise a W := rfl

@[simp] theorem raise_append (a : ℕ) (W₁ W₂ : List Slice) :
    raise a (W₁ ++ W₂) = raise a W₁ ++ raise a W₂ := by
  simp [raise]

@[simp] theorem shift_raise (a : ℕ) (W : List Slice) : shift (raise a W) = shift W := by
  simp [shift, raise, Function.comp_def]

end Biangle

end Skein
