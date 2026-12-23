import Canon.Lemmas.Links3.Proofs.Riemannian.LaplaceBeltrami
import Canon.Lemmas.Links3.Proofs.Riemannian.ScalarCurvature
import Canon.Lemmas.Riemannian.Global.ConjugateOperator
import Canon.Published3.Riemannian.ConjugateHeat

/-!
# The conjugate heat operator in reversed time

The proofs about Ricci flow use the operators `u ↦ Δu - R u` of the metrics `G (t₀ - s)`, where `s`
is the reversed time. They are the spatial part of the official conjugate heat operator.

## Main results

* `Published3.Links.ConjugateHeat.conjugateOp_eq`: on functions that do not depend on time the
  operators are opposite.
* `Published3.Links.ConjugateHeat.conjugateHeatOperator_reversed`: the official operator in
  reversed time.
-/

open scoped Manifold ContDiff
open Bundle Riemannian

namespace Published3.Links.ConjugateHeat

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (t₀ : ℝ) {x : M}

/-- On a function of the position alone the operator of the proofs is the opposite of the official
one. -/
theorem conjugateOp_eq (s : ℝ) {u : M → ℝ} (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 u x) :
    Global.conjugateOp G t₀ s u x =
      -Published3.Riemannian.conjugateHeatOperator G (fun _ => u) (t₀ - s) x := by
  rw [Global.conjugateOp, LaplaceBeltrami.lap_eq _ hu, scal_eq_scalarCurvatureAt,
    Published3.Riemannian.conjugateHeatOperator, deriv_const]
  ring

/-- **The conjugate heat operator in reversed time.** For a function `v` of the reversed time
`s = t₀ - t` the official operator is `∂v/∂s - L v`, where `L` is the operator of the proofs. -/
theorem conjugateHeatOperator_reversed {v : ℝ → M → ℝ} {t : ℝ}
    (hv : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 (v (t₀ - t)) x) :
    Published3.Riemannian.conjugateHeatOperator G (fun r => v (t₀ - r)) t x =
      deriv (fun s => v s x) (t₀ - t) - Global.conjugateOp G t₀ (t₀ - t) (v (t₀ - t)) x := by
  rw [conjugateOp_eq G t₀ _ hv, Published3.Riemannian.conjugateHeatOperator,
    Published3.Riemannian.conjugateHeatOperator, deriv_const, sub_sub_cancel,
    deriv_comp_const_sub (f := fun s => v s x)]
  ring

end Published3.Links.ConjugateHeat
