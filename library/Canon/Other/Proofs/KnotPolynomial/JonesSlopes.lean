import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.QuasiPolynomial

/-!
# Jones slopes of knots and the slope properties

The slopes and linear terms of the extreme degrees of the coloured Jones polynomial of a knot,
and the properties of a knot that the slope conjecture and the strong slope conjecture assert.

A knot gets its coloured Jones degrees through its diagrams. Nothing is chosen: a set attached to
a knot collects the values over the diagrams that represent it, and a property of a knot asks for
one diagram whose degrees have that property.
-/

noncomputable section

open Filter Topology

namespace Canon

/-- The highest degree in `q` of the coloured Jones polynomial of a diagram with colour `n`. -/
def diagramMaxDegree (D : LinkDiagram) (n : ℕ) : ℚ :=
  maxQDegree (D.coloredJones n)

/-- The lowest degree in `q` of the coloured Jones polynomial of a diagram with colour `n`. -/
def diagramMinDegree (D : LinkDiagram) (n : ℕ) : ℚ :=
  minQDegree (D.coloredJones n)

/-- The cluster points of `4 d₊[J_D(n)] / n²` for a diagram `D`. -/
def diagramMaxSlopes (D : LinkDiagram) : Set ℝ :=
  degreeSlopes (diagramMaxDegree D)

/-- The Jones slopes `js_K`: the cluster points of `4 d₊[J_K(n)] / n²`, where `d₊` is the highest
degree in `q` of the coloured Jones polynomial with colour `n`.


-/
def Knot.maxJonesSlopes (K : Knot) : Set ℝ :=
  {x | ∃ D : LinkDiagram, D.Represents K.1 ∧ x ∈ diagramMaxSlopes D}

/-- The lower Jones slopes `js*_K`: the cluster points of `4 d₋[J_K(n)] / n²`, where `d₋` is the
lowest degree in `q` of the coloured Jones polynomial with colour `n`.


-/
def Knot.minJonesSlopes (K : Knot) : Set ℝ :=
  {x | ∃ D : LinkDiagram, D.Represents K.1 ∧ x ∈ degreeSlopes (diagramMinDegree D)}

/-- The cluster points of `2 f(n + 1) / n²`, for a degree `f` indexed by the dimension. -/
def halvedShiftedSlopes (f : ℕ → ℚ) : Set ℝ :=
  {x | MapClusterPt x atTop fun n : ℕ ↦ ((2 * f (n + 1) / (n : ℚ) ^ 2 : ℚ) : ℝ)}

/-- Garoufalidis's Jones slopes: the cluster points of `2 δ(n) / n²`, where `δ(n)` is the highest
degree in `q` of the reduced coloured Jones polynomial for the `(n + 1)`-dimensional
representation.


-/
def Knot.halvedJonesSlopes (K : Knot) : Set ℝ :=
  {x | ∃ D : LinkDiagram, D.Represents K.1 ∧ x ∈ halvedShiftedSlopes D.reducedColoredJonesMaxDegree}

/-- Every slope of the highest and of the lowest degree of `D` is a rational number in
`S ⊆ ℚ ∪ {∞}`. -/
def ExtremeSlopesIn (S : Set (OnePoint ℚ)) (D : LinkDiagram) : Prop :=
  ∀ x ∈ degreeSlopes (diagramMaxDegree D) ∪ degreeSlopes (diagramMinDegree D),
    ∃ r : ℚ, (r : ℝ) = x ∧ (r : OnePoint ℚ) ∈ S

/-- A knot satisfies the slope conjecture when all of its Jones slopes, from the highest and from
the lowest degree, are boundary slopes.


-/
def Knot.SatisfiesSlopeConjecture (K : Knot) : Prop :=
  ∃ D : LinkDiagram, D.Represents K.1 ∧
    ExtremeSlopesIn (boundarySlopes K.1.sphereImage) D

/-- The slope conjecture holds for a knot, boundary slopes being those of connected orientable
surfaces: every Jones slope, from the highest or from the lowest degree, is the slope of the
boundary of a connected orientable incompressible and boundary-incompressible surface.


-/
def Knot.SatisfiesOrientableSlopeConjecture (K : Knot) : Prop :=
  ∃ D : LinkDiagram, D.Represents K.1 ∧
    ExtremeSlopesIn (orientableBoundarySlopes K.1.sphereImage) D

/-- Every slope of the sequence `δ` is a rational number that is in the relation `R` to some
linear term of `δ`. -/
def SlopesRealized (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) : Prop :=
  ∀ y ∈ degreeSlopes δ, ∃ r : ℚ, (r : ℝ) = y ∧ ∃ x ∈ degreeLinearTerms δ, R r x

/-- A knot satisfies the strong slope conjecture when each Jones slope from the highest degree is
some `a / b` in lowest terms with `b > 0` for which an essential surface `S` in the exterior has
boundary slope `a / b` and `χ(S) / (|∂S| b)` in the set `jx` of linear terms.


-/
def Knot.SatisfiesStrongSlopeConjecture (K : Knot) : Prop :=
  ∃ D : LinkDiagram, D.Represents K.1 ∧
    SlopesRealized (HasSurfaceOfSlopeAndRatio K.1.sphereImage) (diagramMaxDegree D)

/-- Every slope of the lowest degree of `D` is a rational number in the relation `R` to minus
some linear term of that degree, the sign being that of the mirror image. -/
def MinSlopesRealized (R : ℚ → ℚ → Prop) (D : LinkDiagram) : Prop :=
  SlopesRealized (fun r x ↦ R r (-x)) (diagramMinDegree D)

/-- A knot satisfies the lower half of the strong slope conjecture when each Jones slope from the
lowest degree is some `a / b` in lowest terms with `b > 0` for which an essential surface `S` in
the exterior has boundary slope `a / b` and `-χ(S) / (|∂S| b)` in the set `jx*` of linear terms of
the lowest degree.


-/
def Knot.SatisfiesLowerStrongSlopeConjecture (K : Knot) : Prop :=
  ∃ D : LinkDiagram, D.Represents K.1 ∧
    MinSlopesRealized (HasSurfaceOfSlopeAndRatio K.1.sphereImage) D

/-- Every branch `a(n) n² + b(n) n + c(n)` of the sequence `δ` has its pair `(4 a(n), 2 b(n))` in
the relation `R`, and `δ` is eventually of this form. -/
def BranchesRealized (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) : Prop :=
  ∃ a b c : ℕ → ℚ, IsEventuallyQuadraticQuasiPolynomial δ a b c ∧ ∀ n, R (4 * a n) (2 * b n)

/-- Each branch of the highest degree of the coloured Jones polynomial is realised by a surface:
that degree is eventually a quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`, and for every
`n` some essential surface has slope `4 a(n) = α / β` and `χ(S) / (|∂S| β) = 2 b(n)`.


-/
def Knot.HasMaxDegreeSurfaces (K : Knot) : Prop :=
  ∃ D : LinkDiagram, D.Represents K.1 ∧
    BranchesRealized (HasSurfaceOfSlopeAndRatio K.1.sphereImage) (diagramMaxDegree D)

/-- Every branch of the lowest degree of `D` has its pair `(4 a(n), -2 b(n))` in the relation
`R`, the sign of the linear term being that of the mirror image. -/
def MinBranchesRealized (R : ℚ → ℚ → Prop) (D : LinkDiagram) : Prop :=
  BranchesRealized (fun r x ↦ R r (-x)) (diagramMinDegree D)

/-- Each branch of the lowest degree of the coloured Jones polynomial is realised by a surface:
that degree is eventually a quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`, and for every
`n` some essential surface has slope `4 a(n) = α / β` and `χ(S) / (|∂S| β) = -2 b(n)`.


-/
def Knot.HasMinDegreeSurfaces (K : Knot) : Prop :=
  ∃ D : LinkDiagram, D.Represents K.1 ∧
    MinBranchesRealized (HasSurfaceOfSlopeAndRatio K.1.sphereImage) D

end Canon

end
