/-
The changes of coordinates of the symmetric product of a Riemann surface are holomorphic.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.SymmetricProduct.RootSum
import Canon.Lemmas.SymmetricProduct.Transition
import Canon.Lemmas.SymmetricProduct.Vieta

/-!
# The atlas of the symmetric product of a Riemann surface

A chart `φ` of a Riemann surface `S` gives coordinates on the unordered `d`-tuples of points of
its domain: the coefficients of the product of the factors `X - φ x`.  This file collects what
the atlas of these coordinates needs: every unordered tuple lies in the domain of one chart of
the maximal atlas of `S`, and the change of coordinates between two charts is holomorphic.

## Main results

* `SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source`: the points of an unordered
  tuple lie in the domain of one chart.
* `SymmetricProductSpace.contDiffOn_coefficients_ofCoefficients`: the change of coordinates is
  holomorphic.
* `IsManifold.real_of_complex`: a complex manifold is a smooth real manifold.
-/

open Polynomial Topology

open scoped Manifold ContDiff

/-- A complex analytic manifold is a smooth real manifold, for the same charts. -/
theorem IsManifold.real_of_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] :
    IsManifold 𝓘(ℝ, E) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (contDiffGroupoid ω 𝓘(ℂ, E)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simp only [contDiffPregroupoid] at h1
  exact (h1.restrict_scalars ℝ).of_le le_top

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The points of an unordered tuple of points of a nonempty Riemann surface lie in the domain
of one chart of its maximal atlas. -/
theorem exists_mem_maximalAtlas_forall_mem_source [Nonempty S] (s : SymmetricProductSpace S d) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ x ∈ points s, x ∈ φ.source := by
  obtain ⟨φ, hφ, h⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) (M := S) (F := {x | x ∈ points s}) (Multiset.finite_toSet _)
  exact ⟨φ, hφ, fun x hx => h hx⟩

omit [RiemannSurface S] in
/-- The change of the coordinates of the symmetric product between two charts `φ`, `ψ` of the
maximal atlas of a Riemann surface is holomorphic, on the set of the coordinates of the unordered
tuples of points of both domains. -/
theorem contDiffOn_coefficients_ofCoefficients {φ ψ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContDiffOn ℂ ω (fun e : Fin d → ℂ => coefficients ψ (ofCoefficients φ.symm e))
      {e | ∀ z ∈ (monicPolynomial e).roots, z ∈ (φ.symm ≫ₕ ψ).source} := by
  have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas hφ hψ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have h1 : ContDiffOn ℂ ω (ψ ∘ φ.symm) (φ.symm ≫ₕ ψ).source := by
    have := hcomp.1
    simpa [contDiffPregroupoid, Function.comp_def] using this
  intro e he
  have hd : DifferentiableOn ℂ (ψ ∘ φ.symm) (φ.symm ≫ₕ ψ).source :=
    h1.differentiableOn (by simp)
  have hA : AnalyticAt ℂ
      (fun e : Fin d → ℂ => coefficients (ψ ∘ φ.symm) (ofCoefficients (fun z => z) e)) e :=
    analyticAt_coefficients_ofCoefficients_of_sum fun j =>
      analyticAt_sum_roots (φ.symm ≫ₕ ψ).open_source (hd.pow j) he
  refine (hA.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq_of_mem ?_ he
  filter_upwards with e'
  rw [ofCoefficients_eq_map, coefficients_map]

end SymmetricProductSpace
