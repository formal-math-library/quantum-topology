/-
The degree of the operator of a collapsing field.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField

/-!
# Degrees and collapsing fields

The operator of an odd collapsing field raises the degree of a functional by one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The operator of an odd collapsing field lowers degrees by one in the variables. -/
theorem hasDegree_collapseField
    {κ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)}
    {f : List (G.variables ι).Point → StateRing} (hκ : IsOddKernel κ f) {m : ℤ}
    (hf : HasDegree m f) : HasDegree (m + 1) (collapseField κ f) := fun l hl => by
  rw [collapseField, splitSum_congr (Ψ := fun _ _ => 0) fun S U hdeg => ?_]
  · simp [splitSum]
  refine List.sum_eq_zero fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
  rcases (hκ S c hc).2 with hd | hz
  · refine mul_eq_zero_of_right _ (hf _ ?_)
    rw [listDegree_append, hd]
    omega
  · exact mul_eq_zero_of_right _ (by simpa using hz [] U)

end QuantisationTheory.BVBFV
