/-
The bulk gap is a gap in the spectrum of the bulk Hamiltonian.
-/
import Canon.FurtherNotions.BulkGap.Proofs

/-!
# The bulk gap is a gap in the spectrum

The bulk gap of a ground state is defined by an inequality on local elements.  For bounded
interactions of finite range it is the gap above `0` in the spectrum of the bulk Hamiltonian.

## Main results

* `Quantum.Lattice.HasBulkGap.iff_operatorSpectrum`: the spectrum of the bulk Hamiltonian.
-/

open Published.QuantumLattice ComparisonTheorems.BulkGap
open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace Quantum.Lattice.HasBulkGap

/-- **The gap of the bulk Hamiltonian.** A ground state of a bounded interaction of finite range has
the bulk gap `γ` exactly when its bulk Hamiltonian has no spectrum below `γ` other than `0`. -/
theorem iff_operatorSpectrum {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    (hV : ∀ r : ℝ, ∃ N : ℕ, ∀ x : V, (Metric.closedBall x r).encard ≤ N) {d : V → ℕ} {A : Type*}
    [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
    {Φ : ∀ X : Finset V, VolumeOp d X} (hΦ : IsBoundedFiniteRange Φ) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : IsDynamics ι Φ τ) {φ : A →ₗ[ℂ] ℂ} (hφ : IsGroundStateOf hτ φ) {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)}
    {Ω : 𝓗} (hπ : π.IsGNSTriple φ Ω) {H : 𝓗 →ₗ.[ℂ] 𝓗} (hH : IsBulkHamiltonian hφ hπ H) {γ : ℝ}
    (hγ : 0 < γ) :
    HasBulkGap ι Φ φ γ ↔ operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ :=
  (((((hasSpectralGap_iff_hasBulkGap_proved hV hι hΦ).2.2.2 τ hτ).2.2.2 φ hφ 𝓗 π Ω hπ).2 H hH).2.2 γ
    hγ).2.1.symm

end Quantum.Lattice.HasBulkGap
