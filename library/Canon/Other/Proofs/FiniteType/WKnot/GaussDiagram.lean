import Canon.Other.Proofs.FiniteType.WKnot.ArrowWord
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Long w-knots

Long w-knots in the form of signed Gauss diagrams on a line, semi-virtual crossings, and the
Vassiliev filtration that they define on the span of long w-knots.

In Gauss diagrams the virtual moves are invisible, so only the spun first Reidemeister move, the
second and third moves and the commutation of overcrossings are imposed.
-/

namespace Canon.FiniteType.WKnot

/-- A signed Gauss diagram on a line: an arrow word whose arrows carry signs. An arrow runs from
the upper strand of its crossing to the lower one and its sign is the sign of the crossing.

-/
structure GaussDiagram where
  /-- The end points in the order of the line. -/
  ends : List (EndPoint ℕ)
  /-- The signs of the crossings. -/
  sign : ℕ → ℤˣ
  isArrowWord : IsArrowWord ends

namespace GaussDiagram

/-- The arrows of a Gauss diagram. -/
def arrows (D : GaussDiagram) : Finset ℕ := (tails D.ends).toFinset

/-- Removes the arrows in `T`, that is, makes these crossings virtual. -/
def deleteArrows (D : GaussDiagram) (T : Finset ℕ) : GaussDiagram where
  ends := D.ends.filter fun e => decide (e.1 ∉ T)
  sign := D.sign
  isArrowWord := D.isArrowWord.filter fun a => decide (a ∉ T)

open ArrowEnd in
/-- The elementary steps between diagrams of one long w-knot: renaming arrows (`relabel`), the
spun first Reidemeister move (`r1s`: an isolated arrow changes its direction and keeps its
sign), the second move (`r2`), the third move (`r3`) and the overcrossings commute relation
(`oc`: two neighbouring tails change places). The first Reidemeister move and the commutation
of undercrossings are not imposed.

-/
inductive Step : GaussDiagram → GaussDiagram → Prop
  | relabel (D D' : GaussDiagram) (f : ℕ → ℕ) (inj : Set.InjOn f ↑D.arrows)
      (ends_eq : D'.ends = rename f D.ends) (sign_eq : ∀ a ∈ D.arrows, D'.sign (f a) = D.sign a) :
      Step D D'
  | r1s (D D' : GaussDiagram) (u v : List (EndPoint ℕ)) (a : ℕ)
      (ends_eq : D.ends = u ++ [(a, tail), (a, head)] ++ v)
      (ends_eq' : D'.ends = u ++ [(a, head), (a, tail)] ++ v) (sign_eq : D'.sign = D.sign) :
      Step D D'
  | r2 (D D' : GaussDiagram) (outer : Fin 4 → List (EndPoint ℕ)) (order : Equiv.Perm (Fin 3))
      (a b : ℕ) (under : List (EndPoint ℕ))
      (under_eq : under = [(a, head), (b, head)] ∨ under = [(b, head), (a, head)])
      (ends_eq : D.ends = insertAt outer order ![[(a, tail), (b, tail)], under, []])
      (ends_eq' : D'.ends = insertAt outer order ![[], [], []])
      (opposite : D.sign a = -D.sign b) (sign_eq : D'.sign = D.sign) :
      Step D D'
  | r3 (D D' : GaussDiagram) (outer : Fin 4 → List (EndPoint ℕ)) (order : Equiv.Perm (Fin 3))
      (a b c : ℕ) (top middle bottom : List (EndPoint ℕ))
      (top_eq : top =
        if D.sign a = D.sign b then [(a, tail), (b, tail)] else [(b, tail), (a, tail)])
      (middle_eq : middle =
        if D.sign a = D.sign c then [(a, head), (c, tail)] else [(c, tail), (a, head)])
      (bottom_eq : bottom =
        if D.sign b = D.sign c then [(b, head), (c, head)] else [(c, head), (b, head)])
      (ends_eq : D.ends = insertAt outer order ![top, middle, bottom])
      (ends_eq' : D'.ends = insertAt outer order ![top.reverse, middle.reverse, bottom.reverse])
      (sign_eq : D'.sign = D.sign) :
      Step D D'
  | oc (D D' : GaussDiagram) (u v : List (EndPoint ℕ)) (a b : ℕ)
      (ends_eq : D.ends = u ++ [(a, tail), (b, tail)] ++ v)
      (ends_eq' : D'.ends = u ++ [(b, tail), (a, tail)] ++ v) (sign_eq : D'.sign = D.sign) :
      Step D D'

end GaussDiagram

/-- A long w-knot: a Gauss diagram on a line up to the equivalence that the steps generate.
These are framed: the first Reidemeister move is not imposed.
-/
def LongWKnot : Type := Quot GaussDiagram.Step

/-- The long w-knot of a Gauss diagram.
-/
def GaussDiagram.knot (D : GaussDiagram) : LongWKnot := Quot.mk _ D

/-- A long w-knot diagram some of whose crossings are semi-virtual. A semi-virtual crossing of
sign `+` stands for positive minus virtual, one of sign `-` for virtual minus negative.

-/
structure SingularDiagram where
  /-- The Gauss diagram, with the signs of the semi-virtual crossings too. -/
  diagram : GaussDiagram
  /-- The arrows of the semi-virtual crossings. -/
  semiVirtual : Finset ℕ
  subset_arrows : semiVirtual ⊆ diagram.arrows

/-- The signed alternating sum of the resolutions of a singular diagram, in the span of long
w-knots over a commutative ring `R`: over all sets `T` of semi-virtual crossings made virtual,
with coefficient the product of the signs of all semi-virtual crossings times `(-1) ^ #T`.

-/
noncomputable def SingularDiagram.resolution (R : Type*) [CommRing R] (S : SingularDiagram) :
    LongWKnot →₀ R :=
  ∑ T ∈ S.semiVirtual.powerset,
    Finsupp.single (S.diagram.deleteArrows T).knot
      ((-1) ^ T.card * ∏ a ∈ S.semiVirtual, ((S.diagram.sign a : ℤ) : R))

/-- The Vassiliev filtration: the subspace spanned by the resolutions of the diagrams with at
least `m` semi-virtual crossings.

-/
noncomputable def vassilievFiltration (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (LongWKnot →₀ R) :=
  Submodule.span R {x | ∃ S : SingularDiagram, m ≤ S.semiVirtual.card ∧ S.resolution R = x}

theorem SingularDiagram.resolution_mem {R : Type*} [CommRing R] (S : SingularDiagram) {m : ℕ}
    (h : m ≤ S.semiVirtual.card) : S.resolution R ∈ vassilievFiltration R m :=
  Submodule.subset_span ⟨S, h, rfl⟩

/-- The graded piece of degree `m` of the Vassiliev filtration, `F m` modulo `F (m + 1)`: the
`m`-th factor of this decreasing filtration.

-/
abbrev GradedPiece (m : ℕ) : Type :=
  ↥(vassilievFiltration ℚ m) ⧸
    (vassilievFiltration ℚ (m + 1)).comap (vassilievFiltration ℚ m).subtype

end Canon.FiniteType.WKnot
