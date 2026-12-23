/-
The HOMFLY-PT polynomial of an oriented link diagram, by Kauffman's skein-template algorithm.
-/
import Canon.Diagram.Code

/-!
# The HOMFLY-PT polynomial of an oriented link diagram

The polynomial is computed by Kauffman's skein-template algorithm, in the form in which Burton
states it: the diagram is walked through along its orientation, starting again and again at the
lowest arc not yet walked; a crossing met for the first time on its over strand is left alone, a
crossing met for the first time on its under strand is either switched or spliced, and every
complete run of choices (a leaf of the decision tree) contributes one term.

## Main definitions

* `LinkPoly.skeinTemplateLeaves`: the leaves of the decision tree of the algorithm for a given
  numbering of the arcs, each with the data that determine its term.
* `LinkPoly.homflyPT`: the HOMFLY-PT polynomial of an oriented diagram, in `ℤ[a, a⁻¹][z, z⁻¹]`.
-/

namespace LinkPoly

open Diagram

/-- The first dart of the list `ord` at which an arc not listed in `tr` starts. -/
def firstFreeDart (D : PD) (o : D.Orientation) (ord tr : List D.Dart) : Option D.Dart :=
  ord.find? fun d => o.out d && !decide (d ∈ tr)

/-- The dart at which a strand arriving at the dart `e` leaves a spliced crossing: the outgoing
dart of the other strand through that crossing. -/
def spliceExit (D : PD) (o : D.Orientation) (e : D.Dart) : D.Dart :=
  if o.out (e.1, e.2 + 1) then (e.1, e.2 + 1) else (e.1, e.2 - 1)

/-- The leaves of the decision tree below a partial walk through the diagram.  The walk has
spliced the crossings in `sp`, has met the crossings in `vis`, has walked along the arcs starting
at the darts in `tr`, and is about to walk along the arc starting at the dart `d`.  So far it has
made `t` splices, `tm` of them at negative crossings, has changed the writhe by `w` and has
counted `c` components.  The first argument bounds the number of arcs still to be walked. -/
def skeinTemplateLeavesAux (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    ℕ → List D.Crossing → List D.Crossing → List D.Dart → D.Dart → ℕ × ℕ × ℤ × ℕ →
      List (ℕ × ℕ × ℤ × ℕ)
  | 0, _, _, _, _, _ => []
  | fuel + 1, sp, vis, tr, d, (t, tm, w, c) =>
    let e := D.edge d
    let x := e.1
    let go := fun (sp' : List D.Crossing) (d' : D.Dart) (l : ℕ × ℕ × ℤ × ℕ) =>
      if d' ∈ d :: tr then
        match firstFreeDart D o ord (d :: tr) with
        | some d'' =>
          skeinTemplateLeavesAux D o ord fuel sp' (x :: vis) (d :: tr) d'' (l.1, l.2.1, l.2.2.1, l.2.2.2 + 1)
        | none => [(l.1, l.2.1, l.2.2.1, l.2.2.2 + 1)]
      else skeinTemplateLeavesAux D o ord fuel sp' (x :: vis) (d :: tr) d' l
    if x ∈ sp then go sp (spliceExit D o e) (t, tm, w, c)
    else if x ∈ vis ∨ D.isOver e = true then go sp (D.opp e) (t, tm, w, c)
    else
      go sp (D.opp e) (t, tm, w - 2 * D.sign o x, c) ++
        go (x :: sp) (spliceExit D o e)
          (t + 1, tm + (if D.sign o x = -1 then 1 else 0), w - D.sign o x, c)

/-- The leaves of the decision tree of Kauffman's skein-template algorithm for an oriented
diagram whose arcs are numbered with the help of the list `ord`: first the arcs that start at the
darts of `ord`, in this order, then the others in the lexicographic order of their starting darts.
The walk starts along the lowest arc and follows the orientation.  At a crossing met for the first
time it passes straight through if it arrives on the over strand; if it arrives on the under
strand the tree forks: on one branch the crossing is switched and passed straight through, on the
other it is spliced and left along the other strand.  A crossing met for the second time is passed
straight through, or along the splice if it was spliced.  When the walk returns to an arc already
walked, a component of the modified diagram is closed and the walk starts again along the lowest
arc not yet walked; when no arc is left, a leaf is reached.

A leaf is recorded as `(t, t₋, w - w₀, c)`: the number `t` of splices on its branch, the number
`t₋` of those at negative crossings, the writhe of the modified diagram minus that of the given
one, and the number `c` of components of the modified diagram, those without crossings included.

See more: burton-homfly-pt-fpt p.4
See more: burton-homfly-pt-fpt p.5
Convention: the numbering of the arcs is given by the argument ord, completed by the lexicographic order; leaves are listed with the switching branch of each fork first. -/
def skeinTemplateLeaves (D : PD) (o : D.Orientation) (ord : List D.Dart) : List (ℕ × ℕ × ℤ × ℕ) :=
  match firstFreeDart D o (ord ++ D.dartList) [] with
  | some d =>
    skeinTemplateLeavesAux D o (ord ++ D.dartList) (D.numCrossings + D.numCrossings) [] [] [] d
      (0, 0, 0, D.loops)
  | none => [(0, 0, 0, D.loops)]

open LaurentPolynomial in
/-- The sum of the terms of the leaves of the decision tree of Kauffman's skein-template algorithm
for the numbering of the arcs given by `ord`: the leaf `(t, t₋, w - w₀, c)` has the term
`(-1) ^ t₋ * z ^ t * a ^ (w - w₀) * δ ^ (c - 1)` with `δ = (a - a⁻¹) * z⁻¹`.  Here `z` is the
variable of the outer Laurent polynomials and `a` the variable of their coefficients: the monomial
`a ^ i * z ^ j` is `C (T i) * T j`. -/
noncomputable def skeinTemplateSum (D : PD) (o : D.Orientation) (ord : List D.Dart) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  ((skeinTemplateLeaves D o ord).map fun (t, tm, w, c) =>
    (-1) ^ tm * T (t : ℤ) * C (T w : LaurentPolynomial ℤ) *
      (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (c - 1)).sum

/-- The HOMFLY-PT polynomial of an oriented link diagram, as a Laurent polynomial in a variable
`z` whose coefficients are Laurent polynomials with integer coefficients in a variable `a`: the
monomial `a ^ i * z ^ j` is `C (T i) * T j`.  It is the sum, over the leaves of the decision tree
of Kauffman's skein-template algorithm, of the terms `(-1) ^ t₋ * z ^ t * a ^ (w - w₀) * δ ^ (c - 1)`,
where `t` is the number of splices made on the way to the leaf, `t₋` the number of those made at
negative crossings, `w - w₀` the change of the writhe, `c` the number of components of the
modified diagram, and `δ = (a - a⁻¹) * z⁻¹`.  The normalisation is the one in which the unknot
has the polynomial `1` and the skein relation reads `a * P(L₊) - a⁻¹ * P(L₋) = z * P(L₀)`.

See more: burton-homfly-pt-fpt p.4
See more: burton-homfly-pt-fpt p.5
Convention: the arcs are numbered by their starting darts in lexicographic order; the diagram without components gets the value 1. -/
noncomputable def homflyPT (D : PD) (o : D.Orientation) : LaurentPolynomial (LaurentPolynomial ℤ) :=
  skeinTemplateSum D o []

end LinkPoly
