import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.DeriveFintype

/-!
# Grid diagrams, grid states and rectangles

Vertical circles and columns, horizontal circles and rows of an `n × n` grid are all indexed by
`Fin n`: circle `i` is the line of coordinate `i` and the cell `(i, j)` is
`[i, i + 1] × [j, j + 1]` on the torus.
-/

namespace Canon

open Equiv

/-- A grid diagram of grid number `n > 0`: each column `i` carries an `O`-marking in the row `O i`
and an `X`-marking in the row `X i`, every row and every column carries exactly one marking of
each kind, and no cell carries both. The same data give the planar diagram and, after gluing
opposite sides of the square, the toroidal one.


-/
structure GridDiagram (n : ℕ) where
  /-- The row of the `O`-marking in a given column. -/
  O : Perm (Fin n)
  /-- The row of the `X`-marking in a given column. -/
  X : Perm (Fin n)
  /-- No cell carries two markings. -/
  O_ne_X : ∀ i, O i ≠ X i
  /-- The grid number is positive. -/
  pos : 0 < n

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The successor of a column along the oriented link of a grid diagram: the vertical segment of
column `i` ends at its `O`, and the horizontal segment of that row leads from this `O` to the `X`
in column `componentPerm i`. -/
def componentPerm : Perm (Fin n) :=
  G.O.trans G.X.symm

/-- The components of the link of a grid diagram: classes of columns under following the
vertical segment from `X` to `O` and then the horizontal segment from `O` to `X`.

-/
def Component : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid G.componentPerm)

/-- The component through column `i`; both markings of that column lie on it.

-/
def component (i : Fin n) : G.Component :=
  Quotient.mk _ i

theorem component_surjective : Function.Surjective G.component :=
  Quotient.mk_surjective

instance : DecidableEq G.Component :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel G.componentPerm.SameCycle))

instance : Fintype G.Component :=
  Fintype.ofSurjective G.component G.component_surjective

theorem component_eq_iff {i j : Fin n} :
    G.component i = G.component j ↔ G.componentPerm.SameCycle i j :=
  Quotient.eq

/-- A choice of one `O`-marking on each component of the link of a grid diagram, given by the
column of the chosen marking.

-/
def MarkingChoice : Type :=
  {u : G.Component → Fin n // ∀ c, G.component (u c) = c}

end GridDiagram

/-- A grid state of an `n × n` toroidal grid: a one-to-one correspondence between the vertical
and horizontal circles. It is seen as the `n` points `(i, x i)` of intersection.

-/
abbrev GridState (n : ℕ) : Type :=
  Perm (Fin n)

/-- A rectangle on the `n × n` toroidal grid together with the state from which it starts.
Its left and right edges lie on the distinct vertical circles `left` and `right`, its bottom edge
on the horizontal circle `src left` and its top edge on `src right`; so the initial state occupies
the lower left and upper right corners, and the boundary orientation runs along horizontal edges
from the initial state to the final state.

-/
@[ext]
structure GridRectangle (n : ℕ) where
  /-- The state from which the rectangle starts. -/
  src : GridState n
  /-- The vertical circle of the left edge. -/
  left : Fin n
  /-- The vertical circle of the right edge, reached from `left` by moving rightwards. -/
  right : Fin n
  /-- The two vertical edges lie on different circles. -/
  left_ne_right : left ≠ right
deriving Fintype

namespace GridRectangle

variable {n : ℕ} (r : GridRectangle n)

instance : DecidableEq (GridRectangle n) := fun r s ↦
  decidable_of_iff (r.src = s.src ∧ r.left = s.left ∧ r.right = s.right) GridRectangle.ext_iff.symm

/-- The state at which a rectangle ends: it agrees with the initial one outside the two vertical
circles of the rectangle, where the two heights are exchanged.

-/
def tgt : GridState n :=
  r.src * swap r.left r.right

/-- The number of columns of cells covered by a rectangle. -/
def width : ℕ :=
  (r.right - r.left).val

/-- The number of rows of cells covered by a rectangle. -/
def height : ℕ :=
  (r.src r.right - r.src r.left).val

/-- Whether the rectangle covers the cell with lower left corner `(i, j)`. -/
def CoversCell (i j : Fin n) : Prop :=
  (i - r.left).val < r.width ∧ (j - r.src r.left).val < r.height

instance (i j : Fin n) : Decidable (r.CoversCell i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The two-chain underlying a rectangle: the multiplicity, zero or one, of each cell. -/
def domain (i j : Fin n) : ℕ :=
  if r.CoversCell i j then 1 else 0

/-- Whether the intersection point `(i, j)` of two circles is in the interior of the rectangle. -/
def InteriorContains (i j : Fin n) : Prop :=
  (0 < (i - r.left).val ∧ (i - r.left).val < r.width) ∧
    0 < (j - r.src r.left).val ∧ (j - r.src r.left).val < r.height

instance (i j : Fin n) : Decidable (r.InteriorContains i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A rectangle is empty if no point of its initial state lies in its interior.

-/
def IsEmpty : Prop :=
  ∀ i, ¬ r.InteriorContains i (r.src i)

instance : Decidable r.IsEmpty :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The number of times a rectangle covers the `O`-marking of column `i`. -/
def oMultiplicity (G : GridDiagram n) (i : Fin n) : ℕ :=
  r.domain i (G.O i)

/-- The number of times a rectangle covers the `X`-marking of column `i`. -/
def xMultiplicity (G : GridDiagram n) (i : Fin n) : ℕ :=
  r.domain i (G.X i)

end GridRectangle

/-- The empty rectangles of an `n × n` toroidal grid, over all initial and final states.

-/
abbrev EmptyRectangle (n : ℕ) : Type :=
  {r : GridRectangle n // r.IsEmpty}

end Canon
