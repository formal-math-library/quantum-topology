/-
The smooth topology on the differential forms of a manifold.
-/
import Canon.Manifold.DifferentialForm
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# The smooth topology on differential forms

A family of differential forms converges in the smooth topology when, in every preferred chart,
the forms and all their derivatives converge uniformly on compact subsets of the chart.  On a
closed manifold this is the Fréchet topology of the space of smooth forms.

## Main definition

* `Manifold.smoothFormTopology I M V k`: this topology on the forms of degree `k` with values
  in `V`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)

/-- The **smooth topology** (`C^∞` topology) on the differential forms of degree `k` on the
manifold `M` with values in the normed space `V`: the coarsest topology for which, for every
point `x₀` and every order `j`, the `j`-th derivative of the form read in the preferred chart
at `x₀` (`Manifold.formInChartB`) depends continuously on the form, for uniform convergence on
the compact subsets of the image of the chart.  So forms converge exactly when in every
preferred chart they converge with all their derivatives uniformly on compact sets.  Use it for
smooth forms, whose space carries the subspace topology.

See more: standard notion (smooth topology on the space of differential forms, uniform convergence of all derivatives on compact sets)
Convention: given on all families of alternating maps, smooth or not, as an explicit term rather than an instance; the derivatives are taken within the image of the chart; uniformity on compact sets only, so on a non-compact manifold it is the weak and not the Whitney topology. -/
@[instance_reducible]
def smoothFormTopology :
    TopologicalSpace ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :=
  ⨅ (x₀ : M) (j : ℕ), TopologicalSpace.induced
    (fun η => UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ (extChartAt I x₀).target}
      (iteratedFDerivWithin ℝ j (formInChartB I x₀ η) (extChartAt I x₀).target))
    inferInstance

end Manifold
