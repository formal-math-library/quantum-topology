/-
Spectral flow and maps of eigenspaces.
-/
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Spectral flow and maps of eigenspaces
-/

open Module Set Filter
open scoped Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace SpectralFlow

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- An injective linear map that carries the eigenspaces of `T t` to those of `D t` carries a
spectral flow of `T` to one of `D`. -/
theorem IsSpectralFlow.of_eigenspace_eq_map_injective (c : W →ₗ[ℝ] V) (hc : Function.Injective c)
    {T : ℝ → (W →ₗ.[ℝ] W)} {D : ℝ → (V →ₗ.[ℝ] V)}
    (h : ∀ t μ, eigenspace (D t) μ = (eigenspace (T t) μ).map c) {α β : ℝ} {n : ℤ}
    (hn : IsSpectralFlow T α β n) : IsSpectralFlow D α β n := by
  obtain ⟨k, t, a, h0, hk, hgap, hsum⟩ := hn.isPartitionCount
  refine IsPartitionCount.isSpectralFlow ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1,
    (hgap i hi).2.of_eigenspace_eq_map c hc fun s _ μ _ => h s μ⟩, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigenCount_eq_of_forall_eigenspace c hc fun μ _ => h (t (i + 1)) μ,
    eigenCount_eq_of_forall_eigenspace c hc fun μ _ => h (t i) μ]

end SpectralFlow

end
