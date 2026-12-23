import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Canon.Lemmas.Brouwer.Sphere

/-!
# The Riemann sphere is not contractible

The one-point compactification `OnePoint ℂ` of the plane is homeomorphic to the unit sphere of
the three-dimensional Euclidean space, which is not contractible.
-/

/-- The Riemann sphere `OnePoint ℂ` is not contractible. -/
theorem OnePoint.not_contractibleSpace_complex : ¬ ContractibleSpace (OnePoint ℂ) := by
  intro h
  have e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact Brouwer.not_contractibleSpace_sphere (E := EuclideanSpace ℝ (Fin 3))
    e.symm.contractibleSpace
