/-
Essential surfaces that realise the degrees of the coloured Jones polynomials of a knot.
-/
import Canon.Slope.StrongSlopeConjectureBranchwise

/-!
# Surfaces realising the branches of the degree of the coloured Jones polynomial

For large `n` the highest power of `q` in the `n`-th coloured Jones polynomial of a knot is a
quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`.  A residue class of `n` modulo the period is
a branch.  An essential surface realises the branch when its boundary slope is `4 a(n) = α / β`
and its Euler characteristic divided by `|∂S| β` is `2 b(n)`; for the lowest degree the ratio is
`-2 b*(n)`, as for the mirror image.  These abbreviations serve the proofs of the theorems on
iterated torus knots and on cables, whose statements write them out.

## Main definitions

* `Slope.MinBranchesRealized`: a sequence is eventually a quadratic quasi-polynomial and the pair of
  numbers of each branch, with the sign of the mirror image, is in a given relation.
* `Knot.HasMaxDegreeSurfaces`, `Knot.HasMinDegreeSurfaces`: every branch of the highest, of the
  lowest degree is realised by such a surface.
-/

open scoped Manifold

namespace Slope

/-- For large `n` the sequence `δ` is `a(n) n² + b(n) n + c(n)` for a quadratic quasi-polynomial,
and for every `n` the pair `(4 a(n), -2 b(n))` of that branch is in the relation `R`: the second
number has the sign that it has for the mirror image. -/
def MinBranchesRealized (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) : Prop :=
  BranchesRealized (fun s x => R s (-x)) δ

end Slope

namespace Knot

/-- Every branch of the highest degree of the coloured Jones polynomials of the knot `K` is realised
by an essential surface in its exterior: the strong slope conjecture on every branch. -/
abbrev HasMaxDegreeSurfaces
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  SatisfiesStrongSlopeConjectureBranchwise K

/-- For every diagram of the knot `K`, every branch of the lowest degree of the coloured Jones
polynomials is realised by an essential surface in the exterior of `K`. -/
def HasMinDegreeSurfaces
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    Slope.MinBranchesRealized (HasJonesSurface K) fun n =>
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n))

end Knot
