/-
Orientation-preserving maps of space are local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Orientation.Euclidean

/-!
# Orientation-preserving maps of `ℝ³`

## Main results

* `Skein.isLocalDiffeomorph_of_preserves`: a smooth orientation-preserving map of `ℝ³` into an
  oriented manifold is a local diffeomorphism.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth orientation-preserving map of `ℝ³` into an oriented manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves {o : Manifold.Orientation I M}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ := by
  obtain ⟨B, -, -⟩ := hψo 0
  have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
  have : FiniteDimensional ℝ E := B'.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  obtain ⟨A, hA, -⟩ := hψo x
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ x) := by
    have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ x) = ⇑A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hψ.contMDiffAt) hbij

end Skein
