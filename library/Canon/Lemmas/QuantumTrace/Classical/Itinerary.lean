/-
The matrix product read along the itinerary of a closed curve through the faces of an ideal
triangulation.
-/
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The itinerary trace of a cut curve

A closed curve which crosses the edges of an ideal triangulation transversally is cut by them
into pieces (`Surface.IdealTriangulation.IsCutStructure`): the piece `j` lies in the face `f j`,
enters it through the side `a j` and leaves it through the side `b j`.  To such an itinerary and
to positive numbers `x e` on the edges one attaches a product of two by two matrices, one
diagonal matrix for every edge crossed and one unipotent or quarter-turn matrix for every
piece.  Its trace is the common value of the two sides of the classical limit of the quantum
trace (Bonahon–Wong, *Quantum traces*, Lemma 3 and §1): the trace of the holonomy of the
hyperbolic metric with shear coordinates `x` along the curve, and the value of the quantum trace
at `ω = 1` on the knot over the curve.

The rows and columns are indexed by the two states, `0` for `+` and `1` for `-`.

## Main definitions

* `Teichmuller.shearMatrix x`: the diagonal matrix with entries `√x` and `1 / √x`.
* `Teichmuller.turnMatrix a b first`: the matrix of a piece entering a face through the side
  `a` and leaving it through the side `b`.
* `Teichmuller.itineraryTrace lam x m t f a b y`: the trace of the product along the itinerary.
-/

open Matrix

namespace Teichmuller

/-- The diagonal matrix with entries `√x` and `1 / √x`: in `SL(2, ℝ)` it is the hyperbolic
translation `z ↦ x z` along the geodesic from `0` to `∞`. -/
noncomputable def shearMatrix (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt x, 0; 0, (Real.sqrt x)⁻¹]

/-- The matrix of a piece of a curve in a face of an ideal triangulation which enters through
the side `a` and leaves through the side `b`: the lower unipotent matrix if `b = a + 1`, the
piece then turning to the left around the vertex `a + 1`; the upper unipotent matrix if
`b = a + 2`, the piece turning to the right around the vertex `a`; and for a piece which comes
back to the side `a`, a quarter turn matrix, which depends on whether the entry point comes
`first`, before the exit point, when the side is run through counterclockwise.  The entry
`(ε, ε')` is the value at `ω = 1` which the Elementary Cases of the quantum trace give to the
piece with the state `ε` at its entry and `ε'` at its exit, up to the monomial. -/
def turnMatrix (a b : Fin 3) (first : Prop) [Decidable first] : Matrix (Fin 2) (Fin 2) ℝ :=
  if b = a + 1 then !![1, 0; 1, 1]
  else if b = a + 2 then !![1, 1; 0, 1]
  else if first then !![0, -1; 1, 0]
  else !![0, 1; -1, 0]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*}

open Classical in
/-- The *itinerary trace* of a closed curve with the cut structure `(m, t, f, a, b, y)`
(`Surface.IdealTriangulation.IsCutStructure`) for the numbers `x e` on the edges: the trace of
the product, over the pieces `j = 0, …, m - 1` of one period, of the matrix
`Teichmuller.shearMatrix` of the number of the edge through which the piece enters its face and
of the matrix `Teichmuller.turnMatrix` of the piece.  For a piece which comes back to the side
through which it entered, the entry point comes first if its parameter along the side, the
barycentric coordinate `a j + 1`, is the smaller one. -/
noncomputable def itineraryTrace (lam : Surface.IdealTriangulation S F E) (x : E → ℝ) (m : ℕ)
    (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) : ℝ :=
  Matrix.trace (List.ofFn fun j : Fin m =>
    shearMatrix (x (lam.side (f j) (a j))) *
      turnMatrix (a j) (b j) (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1))).prod

end Teichmuller
