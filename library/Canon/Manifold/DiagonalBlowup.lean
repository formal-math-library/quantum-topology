/-
Two-forms on the space of pairs of points with the diagonal blown up.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Forms on the blow-up of the diagonal

Let `M` be a manifold without boundary with model vector space `E`.  The two-point configuration
space `C₂(M)` of Axelrod, Singer and Fulton, MacPherson is `M × M` with the diagonal blown up: a
manifold with boundary whose interior is the set of pairs of distinct points and whose boundary
is the space of rays in the tangent spaces of `M`.  A differential form on it is determined by
its restriction to the interior.  Near the boundary the map

`(z, r, u) ↦ (z, z + r • u)`,  `r ≥ 0`, `u ≠ 0`,

read in a chart of `M`, lifts to a surjective submersion onto `C₂(M)`, with `r = 0` over the
boundary.  So a form on pairs of distinct points is a smooth form on `C₂(M)` exactly when its
pull-back by these maps extends smoothly to `r = 0`.

## Main definitions

* `Manifold.polarMap`: the map `(z, r, u) ↦ (z, z + r • u)`.
* `Manifold.polarDomain x₀`: its domain over the chart at `x₀`, with `r = 0` allowed.
* `Manifold.polarPullback x₀ η`: the pull-back of a form on `M × M` by the polar map in the
  chart at `x₀`.
* `Manifold.IsBlowupForm η`: the form `η`, given off the diagonal, is a smooth form on `C₂(M)`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The polar map `(z, r, u) ↦ (z, z + r • u)` of the model space. -/
def polarMap (q : E × ℝ × E) : E × E := (q.1, q.1 + q.2.1 • q.2.2)

/-- The triples `(z, r, u)` with `r ≥ 0` and `u ≠ 0` whose two points `z` and `z + r • u` lie in
the image of the chart at `x₀`. -/
def polarDomain (x₀ : M) : Set (E × ℝ × E) :=
  {q | q.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).target ∧ (polarMap q).2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target ∧
    0 ≤ q.2.1 ∧ q.2.2 ≠ 0}

/-- The pull-back of a form on `M × M` by the polar map read in the chart at `x₀`. -/
def polarPullback {k : ℕ} (x₀ : M)
    (η : (p : M × M) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p [⋀^Fin k]→L[ℝ] V)
    (q : E × ℝ × E) : (E × ℝ × E) [⋀^Fin k]→L[ℝ] V :=
  (formInChartB (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (x₀, x₀) η (polarMap q)).compContinuousLinearMap
    (fderiv ℝ polarMap q)

/-- The form `η`, given at the pairs of points of `M`, is a smooth differential form on the
two-point configuration space `C₂(M)`, the blow-up of `M × M` along the diagonal: it is smooth at
the pairs of distinct points, and for every chart of `M` its pull-back by `(z, r, u) ↦ (z, z + r •
u)`, defined where `r > 0` and `u ≠ 0`, extends smoothly to `r = 0`.  The values of `η` on the
diagonal play no part.

See more: ohtsuki-problems-invariants p.60
Convention: a form on the blown-up manifold with boundary is given by its restriction to the interior; smoothness at the boundary is read through the polar maps of the charts, which are submersions onto a neighbourhood of it; smooth up to `r = 0` is `ContDiffOn` on the closed side. -/
def IsBlowupForm {k : ℕ}
    (η : (p : M × M) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p [⋀^Fin k]→L[ℝ] V) : Prop :=
  (∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀ η)
    ((extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀).target ∩
      {w | ((extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀).symm w).1 ≠
        ((extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀).symm w).2})) ∧
  ∀ x₀ : M, ∃ F : E × ℝ × E → (E × ℝ × E) [⋀^Fin k]→L[ℝ] V,
    ContDiffOn ℝ ∞ F (polarDomain x₀) ∧
      ∀ q ∈ polarDomain x₀, 0 < q.2.1 → F q = polarPullback x₀ η q

end Manifold
