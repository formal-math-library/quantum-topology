import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SmoothDiscChart
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SphereRecognition

/-!
# Compressing along a smooth level disc makes a labelled surface smaller

A smooth disc in the interior given as a level set, with its rim on a surface in which the rim
bounds no disc, gives a compression chart along which the surface gets smaller.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A surface with a level disc whose rim bounds no disc in it has a compression chart along
which it gets smaller. -/
theorem IsSmoothTwoSidedSurface.exists_compressionChart_of_disc [T2Space M] [CompactSpace M]
    {S O : Set M} (hS : IsSmoothTwoSidedSurface S)
    {G H : M → ℝ} (hO : IsOpen O) (hOi : O ⊆ (𝓡∂ 3).interior M)
    (hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O) (hH : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H O)
    (hSO : ∀ x ∈ O, x ∈ S ↔ H x = 0)
    {φ₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hφ : Continuous φ₀)
    (hinj : Function.Injective φ₀) (hrange : range φ₀ = {x | x ∈ O ∧ G x = 0 ∧ 0 ≤ H x})
    (hrim : ∀ p, H (φ₀ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hdG : ∀ x ∈ range φ₀, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hdH : ∀ x ∈ range φ₀, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ))
    (hind : ∀ x ∈ range φ₀, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v = (0 : ℝ) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ))
    (hno : ¬ BoundsDiscIn S (φ₀ '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1})) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M, IsCompressionChart S e ∧
      IsSmoothTwoSidedSurface (compressed S e) ∧
      surfaceMeasure (compressed S e) < surfaceMeasure S := by
  obtain ⟨e, F, he, hF, he₀, -⟩ :=
    exists_compressionChart_of_levelDisc hO hOi hG hH hSO hφ hinj hrange hrim hdG hdH hind
  have hS' := he.isSmoothTwoSidedSurface hS hF
  refine ⟨e, he, hS', he.surfaceMeasure_compressed_lt hS hS' (fun h => hno ?_)
    hS'.nonempty_homeomorph_sphere⟩
  convert h using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨((p : EuclideanSpace ℝ (Fin 2)), 0), ⟨mem_sphere_zero_iff_norm.2 hp, rfl⟩, he₀ p⟩
  · rintro ⟨⟨y, t⟩, ⟨hy, rfl : t = 0⟩, rfl⟩
    exact ⟨⟨y, sphere_subset_closedBall hy⟩, mem_sphere_zero_iff_norm.1 hy, (he₀ _).symm⟩

end Canon

end
