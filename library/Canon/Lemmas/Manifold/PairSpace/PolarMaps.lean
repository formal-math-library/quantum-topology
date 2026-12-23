/-
Polar coordinates of pairs of points of a three-manifold with a point at infinity.
-/
import Canon.Lemmas.Manifold.PairSpace.Basic

/-!
# Polar coordinates of pairs of points

A propagator is read in polar coordinates near the faces of the compactified space of pairs of
distinct finite points.  Here these coordinates get names.

## Main definitions

* `Manifold.PairPolar M P`: polar coordinates of pairs of points of `M` with parameters in `P`.
* `Manifold.PairPolar.diagonal`, `.first`, `.both`, `.faster`: those of a propagator.
* `Manifold.PairPolar.swap`: the points exchanged.
* `Manifold.PairPolar.IsStandard`: the six kinds of polar coordinates that are needed.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Polar coordinates of pairs of points of `M`, the parameters being vectors of `P`. -/
structure PairPolar (M : Type*) (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The pair of points. -/
  pair : P → M × M
  /-- The parameters allowed. -/
  domain : Set P
  /-- The number of depths. -/
  numDepths : ℕ
  /-- The depths: they are positive at the pairs of distinct finite points, and each vanishes on a
  face. -/
  depth : Fin numDepths → P →L[ℝ] ℝ
  /-- On the faces, the direction from the first point to the second. -/
  direction : P → E₃

namespace PairPolar

variable {M : Type*} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The two points exchanged. -/
def swap (p : PairPolar M P) : PairPolar M P where
  pair q := (p.pair q).swap
  domain := p.domain
  numDepths := p.numDepths
  depth := p.depth
  direction q := -p.direction q

/-- The parameters of the points on the faces. -/
def boundary (p : PairPolar M P) : Set P := {q ∈ p.domain | ∃ i, p.depth i q = 0}

variable [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] (e : E₃ → M) (r : ℝ)
  (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p)

/-- Near the diagonal, in the chart at `x₀`. -/
def diagonal (x₀ : M) : PairPolar M (E₃ × ℝ × E₃) where
  pair q := ((extChartAt (𝓡 3) x₀).symm (polarMap q).1, (extChartAt (𝓡 3) x₀).symm (polarMap q).2)
  domain := polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
    (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0}
  numDepths := 1
  depth _ := (ContinuousLinearMap.fst ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))
  direction q := framedDirection x₀ τ (q.1, q.2.2)

/-- The first point near infinity, the second in the chart at `x₀`. -/
def first (x₀ : M) : PairPolar M (ℝ × E₃ × E₃) where
  pair q := (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2)
  domain := {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
    (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
    (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
  numDepths := 1
  depth := firstDepth _
  direction q := -q.2.1

/-- Both points near infinity. -/
def both : PairPolar M (ℝ × ℝ × E₃ × E₃) where
  pair q := (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)))
  domain := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
    ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}
  numDepths := 2
  depth := twoDepths _
  direction q := infinityDirection q.2.1 q.2.2.1 q.2.2.2

/-- Both points near infinity, the first faster. -/
def faster : PairPolar M (ℝ × ℝ × E₃ × E₃) where
  pair q := (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2))
  domain := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
    ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
  numDepths := 2
  depth := twoDepths _
  direction q := fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2

/-- The polar coordinates in which a propagator is read, and those in which the exchanged points
are. -/
inductive IsStandard : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P], PairPolar M P → Prop
  /-- Near the diagonal. -/
  | diagonal (x₀ : M) : IsStandard (diagonal e τ x₀)
  /-- The first point near infinity. -/
  | first (x₀ : M) : IsStandard (first e r x₀)
  /-- The second point near infinity. -/
  | second (x₀ : M) : IsStandard (first e r x₀).swap
  /-- Both points near infinity. -/
  | both : IsStandard (both e r)
  /-- Both points near infinity, the first faster. -/
  | faster : IsStandard (faster e r)
  /-- Both points near infinity, the second faster. -/
  | slower : IsStandard (PairPolar.faster e r).swap

end PairPolar

end Manifold
