import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Published3.SeibergWitten.ChernSimonsDirac
import Canon.Published3.SeibergWitten.ReducibleConfiguration

/-!
# Reducible configurations and the Chern-Simons-Dirac functional

The maps of Sobolev spaces, the reducible configurations and the density of the Chern-Simons-Dirac
functional in the proofs about the Seiberg-Witten equations are the official ones, except that the
density is twice the official one, with the term of the perturbation.

## Main results

* `Published3.Links.ReducibleConfiguration.frameSobolevJetsMap_eq`: the maps of Sobolev spaces.
* `Published3.Links.ReducibleConfiguration.reducibleConfiguration_eq`: the configurations.
* `Published3.Links.ReducibleConfiguration.chernSimonsDiracDensity_eq_two_mul_sub`: the density.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace Published3.Links.ReducibleConfiguration

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- The map of Sobolev spaces induced by a continuous linear map of the values. -/
theorem frameSobolevJetsMap_eq {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] W) :
    frameSobolevJetsMap he L = (frameSobolevMap he L : _ →ₗ[ℝ] _) :=
  rfl

/-- The reducible configuration of a one-form. -/
theorem reducibleConfiguration_eq {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) :
    SeibergWitten.reducibleConfiguration he = (reducibleConfiguration he : _ →ₗ[ℝ] _) :=
  rfl

end Sobolev

/-- The density of the perturbed Chern-Simons-Dirac functional is twice the official density and the
term of the perturbation. -/
theorem chernSimonsDiracDensity_eq_two_mul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    SeibergWitten.chernSimonsDiracDensity he u η x J =
      2 * (chernSimonsDiracDensity he u x J -
        ∑ k, J.1.2 k * η x ![e (k + 1) x, e (k + 2) x]) := by
  simp only [SeibergWitten.chernSimonsDiracDensity, chernSimonsDiracDensity, mul_add,
    Finset.sum_add_distrib, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  ring

end Published3.Links.ReducibleConfiguration
