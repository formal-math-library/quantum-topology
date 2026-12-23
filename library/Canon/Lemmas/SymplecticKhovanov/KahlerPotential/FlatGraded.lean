/-
Graded Lagrangian submanifolds for the potential of a Hermitian vector space.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.HamiltonianField
import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Flat

/-!
# Graded Lagrangian submanifolds for the flat potential

The compact graded Lagrangian submanifolds of a Kähler submanifold of a Hermitian vector space are
compact exact Lagrangian submanifolds for the potential `‖y‖² / 4`.

## Main result

* `KahlerPotential.isCompactExactLagrangian_of_isGradedLagrangian`
-/

open EmbeddedKahler Manifold Module Set
open scoped ContDiff

namespace KahlerPotential

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {L : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ : E → ℝ}

/-- **Compact graded Lagrangian submanifolds are compact exact ones** for the flat potential. -/
theorem isCompactExactLagrangian_of_isGradedLagrangian [FiniteDimensional ℂ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    (hι : IsKahlerEmbedding (d := d) ι) (h : IsGradedLagrangian (range ι) η L θ)
    (hc : IsCompact L) :
    KahlerPotential.IsCompactExactLagrangian (fun y => ‖y‖ ^ 2 / 4) (range ι) L := by
  obtain ⟨k, hk, hkL⟩ := SeidelSmith.exists_contDiff_primitive h hc.isClosed
  refine isCompactExactLagrangian_flat.2
    ⟨FurtherNotions.KahlerFloer.isSymplecticSubmanifold_range hι, h.1, hc, ⟨d, h.2.1, fun y hy => ?_⟩,
      h.2.2.1, k, hk, hkL⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨z, rfl⟩ := h.1 hy
  let f : (Fin d → ℂ) →ₗ[ℝ] E := (SeidelSmith.complexDifferential hι z).restrictScalars ℝ
  have hf : Function.Injective f := SeidelSmith.injective_mfderiv_of_isKahlerEmbedding hι z
  have h1 : tangent (range ι) (ι z) = LinearMap.range f :=
    Submodule.ext fun w => SeidelSmith.mem_tangent_range_iff hι
  rw [h1, LinearMap.finrank_range_of_inj hf, finrank_pi_fintype]
  simp [mul_comm]

end KahlerPotential
