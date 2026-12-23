/-
Open levels in a compact 3-manifold have trivial tangent bundles.
-/
import Canon.Lemmas.Surface.OpenTrivialisation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Trivialisations of open levels

A Riemann surface that is a subspace of a compact manifold has a countable basis, so it is
σ-compact, and without compact components its tangent bundle is trivial.

## Main results

* `Sutured.exists_levelTrivialisation`: the trivialisation.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]

/-- **A trivialisation of an open level.**  A surface inside a compact 3-manifold, without compact
components, has a continuous, orientation preserving trivialisation of its tangent bundle. -/
theorem exists_levelTrivialisation {A : Set M} [ChartedSpace ℂ A] [RiemannSurface A]
    (hA : ∀ z : A, ¬ IsCompact (connectedComponent z)) :
    ∃ τ : ∀ z : A, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ,
      Continuous (fun w : TangentBundle 𝓘(ℝ, ℂ) A => τ w.1 w.2) ∧
      ∀ z, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ) (τ z) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace ℂ A
  exact Surface.exists_trivialisation hA

end Sutured
