/-
Push-forward of smooth fundamental cycles along diffeomorphisms between models.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Manifold.FundamentalCyclePushDense

/-!
# Smooth fundamental cycles under diffeomorphisms

## Main results

* `Manifold.SmoothFundamentalCycle.exists_push_models`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- An orientation-preserving diffeomorphism of manifolds without boundary carries smooth
fundamental cycles to smooth fundamental cycles, also between different models. -/
theorem SmoothFundamentalCycle.exists_push_models {E E' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N : Type} [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold J ∞ M] [BoundarylessManifold J M] [TopologicalSpace N] [T2Space N]
    [LocallyConnectedSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
    {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {o : Orientation J M} {o' : Orientation I N}
    (x : SmoothFundamentalCycle o (n + 1)) (φ : M ≃ₘ⟮J, I⟯ N) (hφ : o.Preserves o' φ) :
    ∃ x' : SmoothFundamentalCycle o' (n + 1), x'.chain = pushChain φ.contMDiff (n + 1) x.chain := by
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)
  refine ⟨⟨_, ?_⟩, rfl⟩
  rw [toSingularChain_pushChain]
  refine IsFundamentalCycle.push_of_dense hn x.isFundamentalCycle ⟨φ, φ.continuous⟩ ?_
    (S := Set.univ) (fun y _ => by simp) fun y _ _ => ⟨φ.symm y, φ.apply_symm_apply y,
      BoundarylessManifold.isInteriorPoint, φ.mdifferentiable (by simp) _, hφ _,
      fun z hz => by rw [← hz]; exact (φ.symm_apply_apply z).symm⟩
  rw [AlgebraicTopology.singularChainBoundary_singularChainPush,
    x.isFundamentalCycle.boundary_eq_zero, map_zero]
  exact Submodule.zero_mem _

end Manifold
