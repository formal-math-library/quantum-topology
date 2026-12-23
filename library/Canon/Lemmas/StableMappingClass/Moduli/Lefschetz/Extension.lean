/-
Smooth extension of maps from closed sets to a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.Retraction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of maps to a compact Riemann surface

A map from a closed subset of a manifold to a compact Riemann surface that near every point is the
restriction of a smooth map is the restriction of one smooth map of a neighbourhood: in a
Euclidean space into which the surface embeds the local extensions are averaged, and the average
is projected back to the surface.

## Main results

* `StableMappingClass.Moduli.exists_smooth_extension`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [TopologicalSpace E] [T2Space E] [SigmaCompactSpace E] [ChartedSpace V E]
  [IsManifold 𝓘(ℝ, V) ∞ E]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [ChartedSpace ℂ X]
  [RiemannSurface X]

/-- **Smooth extension** from a closed set of a map that extends near every point. -/
theorem exists_smooth_extension {D : Set E} (hD : IsClosed D) {f : E → X}
    (h : ∀ y ∈ D, ∃ U ∈ 𝓝 y, ∃ g : E → X, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g U ∧
      ∀ z ∈ U ∩ D, g z = f z) :
    ∃ (W : Set E) (ρ : E → X), IsOpen W ∧ D ⊆ W ∧ ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ W ∧
      ∀ y ∈ D, ρ y = f y := by
  obtain ⟨N, e, U, r, he, hU, hr, heU, hre⟩ := exists_smooth_retraction_real (X := X)
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, V) (M := E)
    (F := EuclideanSpace ℝ (Fin N)) (t := fun y => {v | y ∈ D → v = e (f y)})
    (fun y => by
      by_cases hy : y ∈ D
      · simp [hy]
      · simp [hy, convex_univ])
    (fun y => by
      by_cases hy : y ∈ D
      · obtain ⟨O, hO, g, hg, hgf⟩ := h y hy
        exact ⟨O, hO, e ∘ g, he.comp_contMDiffOn hg, fun z hz hzD =>
          congrArg e (hgf z ⟨hz, hzD⟩)⟩
      · exact ⟨Dᶜ, hD.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
          fun z hz hzD => absurd hzD hz⟩)
  have hGD : ∀ y ∈ D, G y = e (f y) := fun y hy => hG y hy
  exact ⟨G ⁻¹' U, r ∘ G, hU.preimage G.contMDiff.continuous,
    fun y hy => by rw [mem_preimage, hGD y hy]; exact heU _,
    hr.comp G.contMDiff.contMDiffOn fun y hy => hy, fun y hy => by simp [hGD y hy, hre]⟩

end StableMappingClass.Moduli
