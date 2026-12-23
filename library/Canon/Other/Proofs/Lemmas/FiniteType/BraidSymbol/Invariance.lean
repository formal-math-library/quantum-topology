import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Functions of chord lists that can be closed up

A list of horizontal chords on `m` strands, numbered by their bottom ends and read from the top,
with a permutation with one orbit, stands for a closed braid with that many double points. This
file records what a function of such lists satisfies when it comes from an invariant of knots of
order at most the number of chords: it sees the list only in the algebra of horizontal chords, it
is unchanged by conjugation of the braid, which renumbers the strands or moves the top chord to
the bottom, and by stabilisation, which adds a strand without chords.

## Main definitions

* `Canon.FiniteType.IsClosableList`: lists of `n` chords on strands with one orbit.
* `Canon.FiniteType.IsClosureInvariant`: functions of them with these properties.
-/

noncomputable section

namespace Canon.FiniteType

/-- A list of `n` chords between distinct strands with a permutation of one orbit. -/
def IsClosableList (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin m)) (l : List (Fin m × Fin m)) : Prop :=
  (∀ i j, π.SameCycle i j) ∧ l.length = n ∧ ∀ p ∈ l, p.1 ≠ p.2

/-- The strand numbers after a strand has been added on the right with one crossing at the
bottom: the last strand takes the new number, and the new strand sits in the last but one
place. -/
def stabilizeStrand {k : ℕ} (i : Fin (k + 1)) : Fin (k + 2) :=
  Equiv.swap (Fin.last k).castSucc (Fin.last (k + 1)) i.castSucc

variable {A : Type*} [AddCommGroup A]

/-- A function of permutations and lists of chords that behaves as the value of an invariant of
order at most `n` on closed braids with `n` double points. -/
structure IsClosureInvariant (n : ℕ)
    (F : ∀ m : ℕ, Equiv.Perm (Fin m) → List (Fin m × Fin m) → A) : Prop where
  /-- A vanishing combination of products of chords has vanishing combination of values. -/
  linear {m : ℕ} (π : Equiv.Perm (Fin m)) (s : List (ℤ × List (Fin m × Fin m))) :
    (∀ x ∈ s, IsClosableList n π x.2) →
      (s.map fun x => x.1 •
        ((x.2.map fun p => chord p.1 p.2).prod : HorizontalChordAlgebra ℤ m)).sum = 0 →
        (s.map fun x => x.1 • F m π x.2).sum = 0
  /-- Conjugation by a braid without double points renumbers the strands. -/
  relabel {m : ℕ} (π τ : Equiv.Perm (Fin m)) (l : List (Fin m × Fin m)) :
    IsClosableList n π l → F m (τ * π * τ⁻¹) (l.map (Prod.map τ τ)) = F m π l
  /-- The top chord can be moved round the closure to the bottom. -/
  rotate {m : ℕ} (π : Equiv.Perm (Fin m)) (p : Fin m × Fin m) (l : List (Fin m × Fin m)) :
    IsClosableList n π (p :: l) → F m π (p :: l) = F m π (l ++ [(π p.1, π p.2)])
  /-- Stabilisation adds a strand without chords. -/
  stabilize {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (π' : Equiv.Perm (Fin (k + 2)))
    (l : List (Fin (k + 1) × Fin (k + 1))) : IsClosableList n π l →
      (∀ i, π' (stabilizeStrand i) = (π i).castSucc) →
        π' (Fin.last k).castSucc = Fin.last (k + 1) →
          F (k + 2) π' (l.map (Prod.map stabilizeStrand stabilizeStrand)) = F (k + 1) π l

end Canon.FiniteType

end
