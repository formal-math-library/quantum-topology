/-
Residual fields with zero differential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualDifferential
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# Zero differential
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}

/-- With zero differential the images of the residual coordinates are zero vectors. -/
theorem apply_residualDifferential_eq_zero (hW : ∀ r r', W.differential r r' = 0)
    (x : (W.gaugeData.variables ι).Point) :
    ∀ y ∈ (residualDifferential W ι).apply x, y.2 = 0 := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  obtain ⟨⟨_ | _, j, r⟩ | c, v⟩ := x
  · obtain ⟨r', -, rfl⟩ := List.mem_map.1 he
    simp [hW]
    rfl
  · obtain ⟨r', -, rfl⟩ := List.mem_map.1 he
    simp [hW]
    rfl
  · exact absurd he List.not_mem_nil

end QuantisationTheory.BVBFV
