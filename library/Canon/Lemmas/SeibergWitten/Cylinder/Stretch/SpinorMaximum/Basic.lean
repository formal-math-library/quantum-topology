/-
The maximum principle for the spinor of a smooth monopole.
-/
import Canon.Lemmas.SeibergWitten.Compactness.APriori

/-!
# Imaginary connections preserve the norm

* `SeibergWitten.inner_covariantJet`: an imaginary connection preserves the norm.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

/-- An imaginary connection preserves the norm. -/
theorem inner_covariantJet {S P : Fin 3 → ℍ[ℝ]} (hS : ∀ i, (S i).re = 0) (hP : ∀ i, (P i).re = 0)
    (f : ℍ[ℝ]) (df : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    ⟪f, covariantJet S P f df i⟫ = ⟪f, df i⟫ := by
  simp only [covariantJet, Quaternion.inner_def]
  simp [hS i, hP i]
  ring

end SeibergWitten
