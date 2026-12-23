import Canon.Bridge.Proofs.WRT.SO3Implementers.Unitary
import Canon.Published3.QuantumRep.InvariantForm

/-!
# Invariant Hermitian forms on the state space of a surface

The official invariant forms, `Published3.QuantumRep.IsInvariantForm`, are the non-degenerate ones
among the Hermitian forms with adjoint mirror images of the proofs,
`WRT.HeegaardSplitting.IsMirrorForm`.

## Main result

* `Published3.Links.isInvariantForm_iff`
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- **The two notions of an invariant Hermitian form agree** on non-degenerate forms, for every
surface, every Heegaard splitting and every unit `A`; the official one asks for nothing else. -/
theorem isInvariantForm_iff {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
    {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
    {oF : Manifold.Orientation J F} {g : ℕ} (s : WRT.HeegaardSplitting oF g) (A : ℂˣ)
    (B : WRT.BHMVSpace s ℂ A →ₗ[ℂ] WRT.BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) :
    QuantumRep.IsInvariantForm s A B ↔
      WRT.HeegaardSplitting.IsMirrorForm s A B ∧ B.Nondegenerate :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

end Published3.Links
