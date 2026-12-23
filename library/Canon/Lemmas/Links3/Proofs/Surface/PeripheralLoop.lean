import Canon.Other.Proofs.Skein.Curves
import Canon.Surface.Peripheral

/-!
# Peripheral loops: two definitions agree

`Canon.SimpleClosedCurve.IsPeripheral` is stated for a smooth simple closed curve of a surface,
`Surface.IsPeripheralLoop` for a subset of a topological space.  A smooth curve is peripheral in
the first sense exactly when its point set is a peripheral loop in the second.
-/

open Metric Topology

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A smooth simple closed curve is peripheral exactly when the set of its points is a peripheral
loop. -/
theorem isPeripheral_iff_isPeripheralLoop (γ : Canon.SimpleClosedCurve I F) :
    γ.IsPeripheral ↔ Surface.IsPeripheralLoop γ.range := by
  let e : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} ≃ₜ ↥(closedBall (0 : ℂ) 1 \ {0}) :=
    (Homeomorph.refl ℂ).subtype fun z => by simp [and_comm]
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f ∘ e.symm, hf.comp e.symm.isClosedEmbedding, ?_⟩
    rw [← h, Set.image_comp, ← e.symm.preimage_symm]
    rfl
  · rintro ⟨f, hf, h⟩
    refine ⟨f ∘ e, hf.comp e.isClosedEmbedding, ?_⟩
    rw [← h, Set.image_comp, ← e.preimage_symm]
    rfl

end Published3.Links
