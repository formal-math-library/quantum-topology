/-
Products of covariantly constant sections determine their tensors.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation

/-!
# The tensor of a product of sections

A section on a disjoint union is the product of at most one tensor of sections on the summands.

## Main result

* `FarTopology.ConformalBlocks.labeledProduct_injective`.
-/

open BordismB.MarkedSurface Function

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Products of sections determine their tensors.** -/
theorem labeledProduct_injective {N : ℕ} {hN : 2 ≤ N} {K : ℕ} (X Y : Labeled (LevelLabel hN K)) :
    Injective (labeledProduct X Y) := by
  obtain ⟨n, ⟨c⟩⟩ := exists_pointedCurve (X.sum Y).toMarkedSurface
  obtain ⟨m₁, m₂, v, hv⟩ := exists_isSplit c
  exact (bijective_sectionProduct _ _ hv (bijective_vacuumValue hN _ _)
    (bijective_vacuumValue hN _ _) (bijective_vacuumValue hN _ _)).1

end FarTopology.ConformalBlocks

end
