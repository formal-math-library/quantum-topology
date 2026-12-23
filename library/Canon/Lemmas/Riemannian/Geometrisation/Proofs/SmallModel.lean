/-
Geometrisation of atoroidal manifolds from manifolds in the lowest universe.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible
import Canon.Riemannian.Complete

/-!
# Small models for geometrisation

A compact manifold is diffeomorphic to one in the lowest universe, along which orientability,
irreducibility, the fundamental group and hyperbolic metrics are carried.

## Main results

* `Geometrisation.exists_hyperbolic_of_smallModel`: it suffices to geometrise the closed atoroidal
  manifolds in `Type`.
-/

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace Geometrisation

universe u

/-- **It suffices to geometrise the manifolds in `Type`.** -/
theorem exists_hyperbolic_of_smallModel
    (key : ∀ (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀] [SecondCountableTopology M₀]
      [CompactSpace M₀] [ConnectedSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
      [IsManifold (𝓡 3) ∞ M₀], Manifold.IsOrientableB (𝓡 3) M₀ → Manifold3.IsIrreducible M₀ →
      ∀ x : M₀, Infinite (FundamentalGroup M₀ x) →
      (¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M₀ x, Injective f) →
      ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun p : M₀ => TangentSpace (𝓡 3) p),
        Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1))
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : Manifold3.IsIrreducible M) (x : M)
    (hinf : Infinite (FundamentalGroup M x))
    (hab : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Injective f) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Shrink.{0} M) := e.chartedSpacePullback
  have : IsManifold (𝓡 3) ∞ (Shrink.{0} M) := e.isManifold_pullback (𝓡 3) ∞
  have : IsManifold (𝓡 3) 1 (Shrink.{0} M) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  let d : Shrink.{0} M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := e.diffeomorphPullback (𝓡 3) ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  have hirr₀ : Manifold3.IsIrreducible (Shrink.{0} M) := fun c hc => by
    obtain ⟨f, hf, ho, hs⟩ := hirr (e ∘ c) (e.isOpenEmbedding.comp hc)
    refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_, ?_⟩
    · rw [image_comp]
      exact e.symm.isOpenMap _ ho
    · rw [image_comp, hs, ← range_comp]
      exact congrArg range (funext fun x => e.symm_apply_apply _)
  let ψ : FundamentalGroup M x ≃* FundamentalGroup (Shrink.{0} M) (e.symm x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e.symm x)
  obtain ⟨g₀, -, hg₀⟩ := key (Shrink.{0} M) (hor.of_diffeomorph (n := ∞) (by simp) d.symm) hirr₀
    (e.symm x) (Infinite.of_injective ψ ψ.injective) fun ⟨f, hf⟩ =>
      hab ⟨ψ.symm.toMonoidHom.comp f, ψ.symm.injective.comp hf⟩
  obtain ⟨g, hg⟩ := Riemannian.exists_metric_comap g₀ d.symm.contMDiff
    fun y => (d.symm.mfderivToContinuousLinearEquiv (by simp) y).injective
  exact ⟨g, Riemannian.IsComplete.of_compactSpace g, hg₀.of_comap d.symm.contMDiff hg⟩

end Geometrisation

end
