/-
The state sum that evaluates plane webs in the calculus of Murakami, Ohtsuki and Yamada.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# The MOY evaluation of a plane web

Each segment of a web receives a set of colours out of `N`, as many as its thickness, so that the
sets are carried through every point without loss or repetition.  For two colours `i < j` the
segments that carry exactly one of them form closed curves, directed along the web where they
carry `i` and against it where they carry `j`.  A colouring weighs `q` to the sum of the rotation
numbers of all these curves, and the evaluation is the sum of the weights.

## Main definitions

* `GlFoam.PlaneWeb.IsColouring`: a colouring of a web by subsets of `Fin N`.
* `GlFoam.PlaneWeb.bichromeRotation`: the rotation number of the curves of two colours.
* `GlFoam.PlaneWeb.moyEvaluation`: the state sum, a Laurent polynomial in `q`.
-/

namespace GlFoam

/-- The cross product of two vectors of the plane, positive when the second is to the left of the
first. -/
def planeCross (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- The direction `u` has its angle in `[π, 2π)`: it points below the horizontal, or to the left
along it. -/
def PointsDown (u : ℝ × ℝ) : Prop :=
  u.2 < 0 ∨ (u.2 = 0 ∧ u.1 < 0)

open Classical in
/-- The signed number of times that a direction passes the angle `0` when it turns from `u` to
`v` by less than a half turn: `1` for a passage to the left, `-1` for one to the right. -/
noncomputable def passage (u v : ℝ × ℝ) : ℤ :=
  if PointsDown u ∧ ¬ PointsDown v ∧ 0 < planeCross u v then 1
  else if ¬ PointsDown u ∧ PointsDown v ∧ planeCross u v < 0 then -1
  else 0

namespace PlaneWeb

variable {N : ℕ}

/-- A colouring of a web by `N` colours: each segment receives as many colours as its thickness,
the segments that come in at a point have no colour in common, neither have those that go out,
and together the former have the same colours as the latter.  So at a vertex the colours of the
thick edge are the disjoint union of those of the two thin edges.

See more: robert-wagner-closed-formula-evaluation p.15
See more: Murakami, Ohtsuki, Yamada, Homfly polynomial via an invariant of colored plane graphs, §1 -/
def IsColouring (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) : Prop :=
  (∀ e, (c e).card = Γ.thickness e) ∧
    (∀ e e', e ≠ e' → Γ.head e = Γ.head e' → Disjoint (c e) (c e')) ∧
    (∀ e e', e ≠ e' → Γ.tail e = Γ.tail e' → Disjoint (c e) (c e')) ∧
    ∀ p i, (∃ e, Γ.head e = p ∧ i ∈ c e) ↔ ∃ e, Γ.tail e = p ∧ i ∈ c e

/-- Where the curves of the colours `i` and `j` enter the segment `e`: its tail if it carries
`i`, its head otherwise. -/
def bichromeSource (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) (i : Fin N)
    (e : Fin Γ.numEdges) : ℝ × ℝ :=
  if i ∈ c e then Γ.tail e else Γ.head e

/-- Where the curves of the colours `i` and `j` leave the segment `e`. -/
def bichromeTarget (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) (i : Fin N)
    (e : Fin Γ.numEdges) : ℝ × ℝ :=
  if i ∈ c e then Γ.head e else Γ.tail e

/-- The segment `e` carries exactly one of the colours `i` and `j`. -/
def IsBichrome (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) (i j : Fin N)
    (e : Fin Γ.numEdges) : Prop :=
  ¬ (i ∈ c e ↔ j ∈ c e)

open Classical in
/-- The rotation number of the curves formed by the segments that carry exactly one of the
colours `i` and `j`, directed along the web where the colour is `i` and against it where it is
`j`: the signed count, over consecutive segments, of the times that the direction passes the
angle `0`.  It counts a circle directed anticlockwise as `1`.

See more: Robert, A new way to evaluate MOY graphs, §2
See more: Murakami, Ohtsuki, Yamada, Homfly polynomial via an invariant of colored plane graphs, §1
Convention: for two colours the curves are directed by the one named first, which in the evaluation is the smaller. -/
noncomputable def bichromeRotation (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N))
    (i j : Fin N) : ℤ :=
  ∑ e, ∑ e',
    if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
        Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
    then passage (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)
      (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e')
    else 0

/-- The exponent of `q` in the weight of a colouring: the sum of the rotation numbers of the
curves of all pairs of colours `i < j`. -/
noncomputable def colouringDegree (Γ : PlaneWeb) (c : Fin Γ.numEdges → Finset (Fin N)) : ℤ :=
  ∑ i, ∑ j, if i < j then Γ.bichromeRotation c i j else 0

open Classical in
/-- The colourings of a web by `N` colours, as a finite set. -/
noncomputable def colourings (Γ : PlaneWeb) (N : ℕ) :
    Finset (Fin Γ.numEdges → Finset (Fin N)) :=
  Finset.univ.filter fun c => Γ.IsColouring c

/-- The evaluation of a plane web in the calculus of Murakami, Ohtsuki and Yamada for `gl_N`, as
a state sum: over all colourings, `q` to the sum over pairs of colours `i < j` of the rotation
number of their curves.  It gives the quantum binomial `[N choose k]` to a circle of thickness
`k`, and `1` to the empty web.

See more: robert-wagner-closed-formula-evaluation p.31
See more: Murakami, Ohtsuki, Yamada, Homfly polynomial via an invariant of colored plane graphs, §1
See more: Robert, A new way to evaluate MOY graphs, §2
Convention: the variable is the `q` for which a circle of thickness `1` has the value `(q ^ N - q⁻¹ ^ N) / (q - q⁻¹)`, the square root of the variable of Murakami, Ohtsuki and Yamada; a web with a thickness above `N` has no colouring, so its value is `0`. -/
noncomputable def moyEvaluation (Γ : PlaneWeb) (N : ℕ) : LaurentPolynomial ℤ :=
  ∑ c ∈ Γ.colourings N, LaurentPolynomial.T (Γ.colouringDegree c)

end PlaneWeb

end GlFoam
