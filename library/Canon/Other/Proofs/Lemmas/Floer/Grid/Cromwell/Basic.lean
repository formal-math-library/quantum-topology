import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Floer.Grid.Moves
import Mathlib.Data.List.Basic

/-!
# The closed braid of a grid diagram

Let every horizontal segment of a grid diagram run to the right, round the cylinder if need be.
The rows crossed by a line between two columns are the active ones, and their number does not
depend on the line. In each column the strand of the `X`-marking jumps over those between to the
row of the `O`-marking, so the columns read off a word of jumps and hence a braid word.
-/

namespace Canon

namespace BraidWord

/-- The letter with the given position and sign, if there is one. -/
def letterAt (b k : ℕ) (positive : Bool) : Option (Fin (b - 1) × Bool) :=
  if h : k < b - 1 then some (⟨k, h⟩, positive) else none

theorem letterAt_of_lt {b k : ℕ} (hk : k < b - 1) (o : Bool) :
    letterAt b k o = some (⟨k, hk⟩, o) := dif_pos hk

/-- The strand in position `i` passes over those between and arrives in position `j`. -/
def jumpWord (b i j : ℕ) : BraidWord b :=
  if i ≤ j then (List.range' i (j - i)).filterMap fun k => letterAt b k false
  else (List.range' j (i - j)).reverse.filterMap fun k => letterAt b k true

/-- The word of a sequence of jumps. -/
def ofJumps (b : ℕ) (l : List (ℕ × ℕ)) : BraidWord b :=
  l.flatMap fun p => jumpWord b p.1 p.2

end BraidWord

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The line left of the column `t` crosses the segment of the row `r` that runs rightwards from
the `O`-marking to the `X`-marking. -/
def IsActive (t r : Fin n) : Prop :=
  InOpenArc (G.O.symm r) (G.X.symm r) t ∨ t = G.X.symm r

instance (t r : Fin n) : Decidable (G.IsActive t r) := inferInstanceAs (Decidable (_ ∨ _))

/-- The rows that cross the line left of a column. -/
def activeRows (t : Fin n) : Finset (Fin n) := Finset.univ.filter (G.IsActive t)

/-- The number of strands of the closed braid of a grid diagram. -/
def numStrands : ℕ := (G.activeRows ⟨0, G.pos⟩).card

/-- The position, counted from below, of the strand that jumps in the column `t`. -/
def jumpSource (t : Fin n) : ℕ := {r ∈ G.activeRows t | r < G.X t}.card

/-- The position in which the strand that jumps in the column `t` lands. -/
def jumpTarget (t : Fin n) : ℕ := {r ∈ G.activeRows t | r ≠ G.X t ∧ r < G.O t}.card

/-- The jumps of the columns from left to right. -/
def jumps : List (ℕ × ℕ) := List.ofFn fun t => (G.jumpSource t, G.jumpTarget t)

/-- The braid word read from the columns of a grid diagram. -/
def closureWord : BraidWord G.numStrands := BraidWord.ofJumps _ G.jumps

/-- The grid diagram has `b` strands and the jumps `l`. -/
def Realizes (b : ℕ) (l : List (ℕ × ℕ)) : Prop := G.numStrands = b ∧ G.jumps = l

/-- Two grid diagrams are connected by grid moves. -/
abbrev MoveReachable {m : ℕ} (H : GridDiagram m) : Prop :=
  Relation.ReflTransGen GridMove ⟨n, G⟩ ⟨m, H⟩

end GridDiagram

/-- Every grid diagram with the jumps `p.2` on `p.1` strands is connected by moves to one with
the jumps `q.2` on `q.1` strands. -/
def JumpsLead (p q : ℕ × List (ℕ × ℕ)) : Prop :=
  ∀ (n : ℕ) (G : GridDiagram n), G.Realizes p.1 p.2 →
    ∃ (m : ℕ) (H : GridDiagram m), H.Realizes q.1 q.2 ∧ G.MoveReachable H

/-- Every position is moved to itself, from the top down and then from the bottom up. -/
def padJumps (b : ℕ) : List (ℕ × ℕ) :=
  ((List.range b).reverse ++ List.range b).map fun k => (k, k)

end Canon
