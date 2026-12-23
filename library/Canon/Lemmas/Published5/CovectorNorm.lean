/-
The norm of a covector for a Riemannian metric.
-/
import Canon.Lemmas.Riemannian.LocalModels

/-!
# Norms of covectors

* `Published5.exists_forall_abs_le`: a covector has a finite norm for every Riemannian metric.
-/

open scoped Manifold ContDiff
open Bundle Riemannian

namespace Published5

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The values of a covector are at most a multiple of the lengths. -/
theorem exists_forall_abs_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (L : TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    ∃ K, ∀ v, |L v| ≤ K * √(g.inner x v v) := by
  obtain ⟨a, ha, h⟩ := LocalModels.exists_pos_mul_sq_le (E := EuclideanSpace ℝ (Fin n))
    (g.inner x) fun v hv => g.pos x v hv
  let L' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := L
  refine ⟨‖L'‖ / √a, fun v => ?_⟩
  let v' : EuclideanSpace ℝ (Fin n) := v
  have h1 : √a * ‖v'‖ ≤ √(g.inner x v v) := by
    rw [← Real.sqrt_sq (norm_nonneg v'), ← Real.sqrt_mul ha.le]
    exact Real.sqrt_le_sqrt (h v')
  calc |L v| ≤ ‖L'‖ * ‖v'‖ := L'.le_opNorm v'
    _ = ‖L'‖ / √a * (√a * ‖v'‖) := by field_simp [(Real.sqrt_pos.2 ha).ne']
    _ ≤ _ := by gcongr

end Published5
