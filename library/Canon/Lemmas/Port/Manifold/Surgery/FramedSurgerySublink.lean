import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.Sphere.ChartOrientation
import Canon.Lemmas.Port.Manifold.Tube.Reparametrisation

/-!
# Surgery on a framed link in two steps

Surgery on a framed link may be done first on a sublink: the rest of the link is carried into the
first result by the gluing, and surgery on it there gives the result of surgery on the whole.
-/

noncomputable section

open Topology Module Set Filter
open scoped Manifold ContDiff

namespace Port

variable {M N N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {o : ManifoldOrientation (𝓡 3) M}
  {o₁ : ManifoldOrientation (𝓡 3) N} {o₂ : ManifoldOrientation (𝓡 3) N'}
  {ι κ μ : Type*}

/-- An oriented tube inside an open set is carried to an oriented tube by a map which is
injective on the set and an orientation-preserving local diffeomorphism there. -/
theorem IsOrientedTube.comp_of_subset {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [IsManifold J ∞ Y] {o : ManifoldOrientation I X} {o₁ : ManifoldOrientation J Y}
    {K : Set X} {τ : Circle × ℂ → X}
    (hτ : IsOrientedTube o K τ) {U : Set X} {ψ : X → Y} (hU : range τ ⊆ U) (hinj : InjOn ψ U)
    (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt I J ∞ ψ p)
    (ho : ∀ p ∈ U, PreservesOrientationAt o o₁ ψ p) :
    IsOrientedTube o₁ (coreCircle (ψ ∘ τ)) (ψ ∘ τ) := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (ψ ∘ τ) := fun p =>
    (hτ.isLocalDiffeomorph p).comp _ _ (hψ _ (hU (mem_range_self p)))
  refine ⟨.of_continuous_injective_isOpenMap hl.contMDiff.continuous (fun p q h =>
    hτ.isOpenEmbedding.injective (hinj (hU (mem_range_self p)) (hU (mem_range_self q)) h))
    hl.isOpenMap, hl, rfl, fun v => ⟨finrank_euclideanSpace_fin, ?_⟩⟩
  have hd : MDifferentiableAt (𝓡 3) I (τ ∘ solidTorusCoord) v := by
    have e : τ ∘ solidTorusCoord = (τ ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := rfl
    rw [e]
    exact (((hτ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))).comp _
      ((UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
        |>.differentiableAt.mdifferentiableAt)
  exact isPositiveFrame_differential_single (f := (ψ ∘ τ) ∘ solidTorusCoord)
    ((ho _ (hU (mem_range_self (solidTorusCoord v)))).comp (f := τ ∘ solidTorusCoord)
      (hτ.preservesOrientationAt_coord v)
      ((hψ _ (hU (mem_range_self (solidTorusCoord v)))).mdifferentiableAt (by simp)) hd)

namespace IsFramedSurgeryGluing

section

end

end IsFramedSurgeryGluing

end Port
