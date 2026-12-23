import Canon.Other.Proofs.Floer.Grid.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Grid moves

Cyclic permutations, commutations, stabilisations and destabilisations of grid diagrams. A single
move of cyclic permutation carries one outer row or column to the opposite side.
Commutations of rows are those of columns reflected in the diagonal of the square.
-/

namespace Canon

open Equiv

namespace GridDiagram

variable {n : ℕ}

/-- The reflection of a grid diagram in the diagonal of the square, exchanging rows and columns.
The markings keep their kinds. -/
def transpose (G : GridDiagram n) : GridDiagram n where
  O := G.O.symm
  X := G.X.symm
  O_ne_X i h := G.O_ne_X (G.O.symm i) <| by
    rw [G.O.apply_symm_apply, h, G.X.apply_symm_apply]
  pos := G.pos

/-- `G'` arises from `G` by cyclically permuting the rows and cyclically permuting the columns.

-/
def IsCyclicPermutation (G G' : GridDiagram n) : Prop :=
  ∃ a b : Fin n, ∀ i, G'.O i = G.O (i + a) + b ∧ G'.X i = G.X (i + a) + b

instance (G G' : GridDiagram n) : Decidable (G.IsCyclicPermutation G') := by
  unfold IsCyclicPermutation
  infer_instance

/-- `G'` arises from `G` by moving an outer row or column with its markings to the opposite side:
every row, or every column, is shifted cyclically by one step up or down, or left or right.


-/
def IsCyclicShift (G G' : GridDiagram n) : Prop :=
  (G'.O = finRotate n * G.O ∧ G'.X = finRotate n * G.X) ∨
    (G'.O = (finRotate n)⁻¹ * G.O ∧ G'.X = (finRotate n)⁻¹ * G.X) ∨
    (G'.O = G.O * finRotate n ∧ G'.X = G.X * finRotate n) ∨
    (G'.O = G.O * (finRotate n)⁻¹ ∧ G'.X = G.X * (finRotate n)⁻¹)

instance (G G' : GridDiagram n) : Decidable (G.IsCyclicShift G') := by
  unfold IsCyclicShift
  infer_instance

/-- Whether `c` is strictly inside the arc of the circle `Fin n` which runs upwards from `a` to
`b`. -/
def InOpenArc (a b c : Fin n) : Prop :=
  0 < (c - a).val ∧ (c - a).val < (b - a).val

instance (a b c : Fin n) : Decidable (InOpenArc a b c) := by
  unfold InOpenArc
  infer_instance

/-- The two points `a` and `b` of the circle `Fin n` do not interleave with `c` and `d`: the
latter two are both strictly inside the same one of the two arcs into which the former two
divide the circle. -/
def NonInterleaved (a b c d : Fin n) : Prop :=
  (InOpenArc a b c ∧ InOpenArc a b d) ∨ (InOpenArc b a c ∧ InOpenArc b a d)

instance (a b c d : Fin n) : Decidable (NonInterleaved a b c d) := by
  unfold NonInterleaved
  infer_instance

/-- `G'` arises from `G` by exchanging two columns that follow one another cyclically and whose
pairs of markings do not interleave. -/
def IsColumnCommutation (G G' : GridDiagram n) : Prop :=
  ∃ i j : Fin n, (j - i).val = 1 ∧ NonInterleaved (G.O i) (G.X i) (G.O j) (G.X j) ∧
    G'.O = G.O * swap i j ∧ G'.X = G.X * swap i j

instance (G G' : GridDiagram n) : Decidable (G.IsColumnCommutation G') := by
  unfold IsColumnCommutation
  infer_instance

/-- `G'` arises from `G` by a commutation: an exchange of two adjacent columns, or of two
adjacent rows, whose pairs of markings do not interleave.


-/
def IsCommutation (G G' : GridDiagram n) : Prop :=
  G.IsColumnCommutation G' ∨ G.transpose.IsColumnCommutation G'.transpose

instance (G G' : GridDiagram n) : Decidable (G.IsCommutation G') := by
  unfold IsCommutation
  infer_instance

/-- `H` arises from `G` by splitting the row `j` into the rows `j.castSucc` and `j.succ` and
inserting a column `c`. Of these two rows, `p` receives the `X`-marking of row `j` and the new
`O`-marking, and `q` receives the `O`-marking of row `j` and the new `X`-marking. -/
def IsSplitting (G : GridDiagram n) (H : GridDiagram (n + 1)) (j : Fin n)
    (c p q : Fin (n + 1)) : Prop :=
  ((p = j.castSucc ∧ q = j.succ) ∨ (p = j.succ ∧ q = j.castSucc)) ∧
    H.O c = p ∧ H.X c = q ∧
    ∀ i, H.O (c.succAbove i) = p.succAbove (G.O i) ∧ H.X (c.succAbove i) = q.succAbove (G.X i)

instance (G : GridDiagram n) (H : GridDiagram (n + 1)) (j : Fin n) (c p q : Fin (n + 1)) :
    Decidable (G.IsSplitting H j c p q) := by
  unfold IsSplitting
  infer_instance

/-- `H` arises from `G` by a stabilisation: a row `j` is split in two with its two markings
separated, and a column is inserted immediately left or right of the column `i` of one of these
markings; it carries an `O` in the row of the old `X` and an `X` in the row of the old `O`.


-/
def IsStabilization (G : GridDiagram n) (H : GridDiagram (n + 1)) : Prop :=
  ∃ j i : Fin n, (G.O i = j ∨ G.X i = j) ∧
    ∃ c : Fin (n + 1), (c = i.castSucc ∨ c = i.succ) ∧
      ∃ p q : Fin (n + 1), G.IsSplitting H j c p q

instance (G : GridDiagram n) (H : GridDiagram (n + 1)) :
    Decidable (G.IsStabilization H) := by
  unfold IsStabilization
  infer_instance

end GridDiagram

/-- One grid move between grid diagrams of arbitrary grid numbers: a cyclic permutation by one
line, a commutation, a stabilisation, or a destabilisation, which is the inverse of a stabilisation.

-/
inductive GridMove : (Σ n, GridDiagram n) → (Σ n, GridDiagram n) → Prop
  | cyclicPermutation {n : ℕ} {G G' : GridDiagram n} :
      G.IsCyclicShift G' → GridMove ⟨n, G⟩ ⟨n, G'⟩
  | commutation {n : ℕ} {G G' : GridDiagram n} :
      G.IsCommutation G' → GridMove ⟨n, G⟩ ⟨n, G'⟩
  | stabilization {n : ℕ} {G : GridDiagram n} {H : GridDiagram (n + 1)} :
      G.IsStabilization H → GridMove ⟨n, G⟩ ⟨n + 1, H⟩
  | destabilization {n : ℕ} {G : GridDiagram n} {H : GridDiagram (n + 1)} :
      G.IsStabilization H → GridMove ⟨n + 1, H⟩ ⟨n, G⟩

end Canon
