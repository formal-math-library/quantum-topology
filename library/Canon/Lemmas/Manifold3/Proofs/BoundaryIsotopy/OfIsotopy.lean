/-
Surfaces that can be isotoped into the boundary are boundary-parallel.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Manifold3.NeatIsotopy
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.NeatFamily

/-!
# Surfaces isotopic into the boundary are boundary-parallel

A smooth isotopy of a properly embedded surface into the boundary of a 3-manifold gives an embedded
product region between the surface and the boundary.

## Main results

* `Manifold3.isBoundaryParallel_range_of_isotopy`
-/

open Function Set
open scoped Manifold ContDiff

namespace Manifold3

/-- A properly embedded surface that a smooth isotopy moves into the boundary, with its own boundary
sliding in the boundary, is boundary-parallel. -/
theorem isBoundaryParallel_range_of_isotopy {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {i : S → M}
    (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) {F : ℝ → S → M}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => F p.1 p.2)
      (Icc 0 1 ×ˢ univ)) (hFi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (F t))
    (hFd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x))
    (hF0 : F 0 = i)
    (hFb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S, F t x ∈ (𝓡∂ 3).boundary M)
    (hF1 : ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M) : IsBoundaryParallel (range i) := by
  obtain ⟨G, hG, hGi, hGd, hGb, hGt, hG0, hG1⟩ := exists_neat_isotopy hi hF hFi hFd hF0 hFb hF1
  obtain ⟨Φ, hΦ⟩ := (Manifold.IsNeatFamily.mk hG hGi hGd hGb hGt).exists_diffeomorph
  rw [← isBoundaryParallel_image_iff Φ.toHomeomorph]
  convert hG1
  rw [← hG0, ← range_comp]
  exact congrArg range (funext hΦ)

end Manifold3
