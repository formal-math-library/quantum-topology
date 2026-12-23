/-
A manifold without boundary over any finite-dimensional model, charted over Euclidean space.
-/
import Canon.Manifold.ModelChange
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Euclidean charts for a manifold without boundary

A manifold over a boundaryless model with corners on a space of dimension `n` is diffeomorphic
to a manifold charted over `ℝⁿ`, with the same underlying space.

## Main results

* `Manifold.exists_diffeomorph_euclideanSpace`.
-/

open scoped Manifold ContDiff
open Module Set

namespace Manifold

/-- A manifold over a boundaryless model of dimension `n` is diffeomorphic to one over `ℝⁿ`. -/
theorem exists_diffeomorph_euclideanSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {n : ℕ} (hn : finrank ℝ E = n) (k : WithTop ℕ∞)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I k M] :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M')
      (_ : IsManifold (𝓡 n) k M'), Nonempty (M ≃ₘ^k⟮I, 𝓡 n⟯ M') := by
  have e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])
  let ψ := (I.toHomeomorph.trans e.toHomeomorph).toOpenPartialHomeomorph
  have hψ : ContMDiffOn I (𝓡 n) k ψ ψ.source :=
    contMDiffOn_of_model_eq ψ.continuousOn e.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl
  have hψ' : ContMDiffOn (𝓡 n) I k ψ.symm ψ.target :=
    contMDiffOn_of_model_eq ψ.continuousOn_symm e.symm.contDiff.contDiffOn (subset_univ _)
      fun x _ => I.right_inv (by simp [I.range_eq_univ])
  have h : ∀ x : M, chartAt H x x ∈ ψ.source := fun x => mem_univ _
  have : IsManifold (𝓡 n) k (ModelChange ψ M h) := ModelChange.isManifold I (𝓡 n) hψ hψ' M h
  exact ⟨ModelChange ψ M h, inferInstance, inferInstance, this,
    ⟨ModelChange.diffeomorph I (𝓡 n) hψ hψ' M h⟩⟩

end Manifold
