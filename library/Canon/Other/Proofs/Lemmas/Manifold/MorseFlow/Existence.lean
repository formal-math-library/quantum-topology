import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic

/-!
# Every smooth field on a closed manifold has a flow

On a compact manifold without boundary every smooth vector field is the field of a flow in the
sense of `IsFlowOf`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A smooth vector field on a closed manifold has a flow. -/
theorem exists_isFlowOf [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ∃ φ, IsFlowOf φ X := by
  obtain ⟨Φ, hs, h0, hadd, hΦ⟩ := exists_flow hX
  exact ⟨Φ, hs, h0, hadd, hΦ⟩

end Canon
