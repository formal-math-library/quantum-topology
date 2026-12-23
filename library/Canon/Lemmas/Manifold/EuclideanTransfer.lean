/-
Euclidean charts transported along a homeomorphism.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Manifold.ModelChange
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Euclidean charts transported along a homeomorphism

A space homeomorphic to a manifold over a boundaryless model of finite dimension carries charts
in some `ℝᵏ` for which the homeomorphism is a diffeomorphism.

## Main results

* `Homeomorph.exists_euclidean_chartedSpace_of_finrank`, `Homeomorph.exists_euclidean_chartedSpace`.
-/

open scoped Manifold ContDiff
open Set

namespace Homeomorph

/-- Euclidean charts on a space homeomorphic to a manifold without boundary of dimension `k`, for
which the homeomorphism is smooth in both directions. -/
theorem exists_euclidean_chartedSpace_of_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) [J.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold J ∞ N] {P : Type*} [TopologicalSpace P] (e : P ≃ₜ N) {k : ℕ}
    (hk : Module.finrank ℝ E = k) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) P) (_ : IsManifold (𝓡 k) ∞ P),
      ContMDiff (𝓡 k) J ∞ e ∧ ContMDiff J (𝓡 k) ∞ e.symm := by
  have L : E ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hk])
  let ψ := (J.toHomeomorph.trans L.toHomeomorph).toOpenPartialHomeomorph
  have hψ : ContMDiffOn J (𝓡 k) ∞ ψ ψ.source :=
    Manifold.contMDiffOn_of_model_eq ψ.continuousOn L.contDiff.contDiffOn (subset_univ _)
      fun _ _ => rfl
  have hψ' : ContMDiffOn (𝓡 k) J ∞ ψ.symm ψ.target :=
    Manifold.contMDiffOn_of_model_eq ψ.continuousOn_symm L.symm.contDiff.contDiffOn
      (subset_univ _) fun x _ => J.right_inv (by simp [J.range_eq_univ])
  have h : ∀ x : N, chartAt H x x ∈ ψ.source := fun x => mem_univ _
  have := Manifold.ModelChange.isManifold J (𝓡 k) hψ hψ' N h
  let e' : P ≃ₜ Manifold.ModelChange ψ N h := e.trans (Manifold.ModelChange.homeomorph ψ N h)
  obtain ⟨h₁, h₂⟩ := Manifold.ModelChange.contMDiff_equiv J (𝓡 k) hψ hψ' N h
  let _ := e'.chartedSpacePullback (H := EuclideanSpace ℝ (Fin k))
  refine ⟨_, e'.isManifold_pullback (I := 𝓡 k) ∞, ?_, ?_⟩
  · exact (h₂.comp (e'.contMDiff_pullback (𝓡 k) ∞) :)
  · exact ((e'.contMDiff_pullback_symm (𝓡 k) ∞).comp h₁ :)

/-- Euclidean charts on a space homeomorphic to a manifold without boundary, for which the
homeomorphism is smooth in both directions. -/
theorem exists_euclidean_chartedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
    {P : Type*} [TopologicalSpace P] (e : P ≃ₜ N) :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) P) (_ : IsManifold (𝓡 k) ∞ P),
      ContMDiff (𝓡 k) J ∞ e ∧ ContMDiff J (𝓡 k) ∞ e.symm :=
  ⟨_, e.exists_euclidean_chartedSpace_of_finrank J rfl⟩

end Homeomorph
