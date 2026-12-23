/-
Manifolds of the standard examples of locally constant factorization algebras.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The manifolds of the standard examples

Locally constant factorization algebras are defined on topological manifolds: second countable
Hausdorff spaces with an atlas in `ℝⁿ`.  Coordinate space, the real line, countable discrete
spaces in dimension `0`, and lifts of manifolds to a larger universe are such spaces.

## Main results

* `QuantisationTheory.isManifold_of_homeomorph`: a space homeomorphic to a manifold is one.
-/

universe u

namespace QuantisationTheory

/-- A space homeomorphic to a manifold is a manifold of the same dimension. -/
theorem isManifold_of_homeomorph {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))
    (e : Y ≃ₜ X) :
    T2Space Y ∧ SecondCountableTopology Y ∧ Nonempty (ChartedSpace (Fin n → ℝ) Y) := by
  obtain ⟨h1, h2, ⟨c⟩⟩ := h
  let _ := c
  exact ⟨e.isEmbedding.t2Space, e.isEmbedding.secondCountableTopology, ⟨e.symm.chartedSpace⟩⟩

/-- Coordinate space is a manifold of its dimension, with one chart. -/
instance fact_isManifold_pi (n : ℕ) :
    Fact (T2Space (Fin n → ℝ) ∧ SecondCountableTopology (Fin n → ℝ) ∧
      Nonempty (ChartedSpace (Fin n → ℝ) (Fin n → ℝ))) :=
  ⟨⟨inferInstance, inferInstance, ⟨chartedSpaceSelf _⟩⟩⟩

/-- The real line is a manifold of dimension `1`. -/
instance fact_isManifold_real :
    Fact (T2Space ℝ ∧ SecondCountableTopology ℝ ∧ Nonempty (ChartedSpace (Fin 1 → ℝ) ℝ)) :=
  ⟨isManifold_of_homeomorph (fact_isManifold_pi 1).out (Homeomorph.funUnique (Fin 1) ℝ).symm⟩

/-- A countable discrete space is a manifold of dimension `0`. -/
instance fact_isManifold_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    [Countable X] :
    Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin 0 → ℝ) X)) :=
  ⟨⟨inferInstance, inferInstance, ⟨ChartedSpace.ofDiscreteTopology⟩⟩⟩

/-- A manifold lifted to a larger universe is a manifold. -/
instance fact_isManifold_ulift {n : ℕ} {X : Type*} [TopologicalSpace X]
    [h : Fact (T2Space X ∧ SecondCountableTopology X ∧
      Nonempty (ChartedSpace (Fin n → ℝ) X))] :
    Fact (T2Space (ULift.{u} X) ∧ SecondCountableTopology (ULift.{u} X) ∧
      Nonempty (ChartedSpace (Fin n → ℝ) (ULift.{u} X))) :=
  ⟨isManifold_of_homeomorph h.out Homeomorph.ulift⟩

end QuantisationTheory
