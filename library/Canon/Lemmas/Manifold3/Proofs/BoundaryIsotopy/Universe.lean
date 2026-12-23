/-
Isotopies of surfaces into the boundary, carried along diffeomorphisms.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.SmallCompact
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Models in the lowest universe

A compact manifold of any universe is diffeomorphic to one of the lowest universe, and an isotopy of
a surface into the boundary of a 3-manifold is carried along diffeomorphisms of both.

## Main results

* `Manifold.exists_diffeomorph_type_zero`
* `Manifold.IsProperlyEmbedded.comp_diffeomorph`
* `Manifold3.exists_isotopy_of_diffeomorph`
-/

open Function Set
open scoped Manifold ContDiff

namespace Manifold

variable {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] {G : Type*} [TopologicalSpace G]

/-- A compact manifold of any universe is diffeomorphic to one of the lowest universe. -/
theorem exists_diffeomorph_type_zero {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace H N) (_ : IsManifold I ∞ N),
      Nonempty (N ≃ₘ^∞⟮I, I⟯ M) := by
  have := small_of_compactSpace_chartedSpace H M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := H)
  exact ⟨Shrink.{0} M, _, _, e.isManifold_pullback I ∞, ⟨e.diffeomorphPullback I ∞⟩⟩

/-- A properly embedded submanifold, read through diffeomorphisms of the source and of the target,
is properly embedded. -/
theorem IsProperlyEmbedded.comp_diffeomorph {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' G} {A A' M M' : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [IsManifold I ∞ A] [TopologicalSpace A'] [ChartedSpace H A'] [IsManifold I ∞ A']
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [TopologicalSpace M']
    [ChartedSpace G M'] [IsManifold J ∞ M'] {f : A → M} (hf : IsProperlyEmbedded I J f)
    (φ : M ≃ₘ^∞⟮J, J⟯ M') (ψ : A' ≃ₘ^∞⟮I, I⟯ A) : IsProperlyEmbedded I J (φ ∘ f ∘ ψ) := by
  refine ⟨(hf.isSmoothEmbedding.comp_diffeomorph ψ).diffeomorph_comp φ, Set.ext fun x => ?_⟩
  show J.IsBoundaryPoint (φ (f (ψ x))) ↔ I.IsBoundaryPoint x
  rw [← (φ.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp),
    (ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)]
  exact Set.ext_iff.1 hf.preimage_boundary (ψ x)

end Manifold

namespace Manifold3

/-- An isotopy of a surface into the boundary of a 3-manifold is carried along diffeomorphisms of
the surface and of the 3-manifold. -/
theorem exists_isotopy_of_diffeomorph {M M' S S' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] (φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (ψ : S' ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {i : S → M}
    (h : ∃ F : ℝ → S' → M',
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S' => F p.1 p.2)
        (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Injective (F t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x)) ∧ F 0 = φ ∘ i ∘ ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S', F t x ∈ (𝓡∂ 3).boundary M') ∧
      ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M') :
    ∃ F : ℝ → S → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => F p.1 p.2)
        (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Injective (F t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x)) ∧ F 0 = i ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S, F t x ∈ (𝓡∂ 3).boundary M) ∧
      ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨F, hF, hFi, hFd, hF0, hFb, hF1⟩ := h
  have hφ : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → (𝓡∂ 3).IsBoundaryPoint (φ.symm q) := fun q =>
    ((φ.symm.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp)).1
  have hψ : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → (𝓡∂ 2).IsBoundaryPoint (ψ.symm x) := fun x =>
    ((ψ.symm.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).1
  refine ⟨fun t x => φ.symm (F t (ψ.symm x)), ?_, fun t ht => ?_, fun t ht x => ?_, ?_,
    fun t ht x hx => hφ _ (hFb t ht _ (hψ x hx)), fun x => hφ _ (hF1 _)⟩
  · exact φ.symm.contMDiff.comp_contMDiffOn (hF.comp
      (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp contMDiff_snd)).contMDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩)
  · exact φ.symm.injective.comp ((hFi t ht).comp ψ.symm.injective)
  · have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 3) (F t) (ψ.symm x) :=
      (hF.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y =>
        ⟨ht, mem_univ y⟩ : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ (F t)).mdifferentiable (by simp) _
    have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ.symm x := ψ.symm.mdifferentiable (by simp) x
    have h3 : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) φ.symm (F t (ψ.symm x)) :=
      φ.symm.mdifferentiable (by simp) _
    have h4 := h3.hasMFDerivAt.comp x (h1.hasMFDerivAt.comp x h2.hasMFDerivAt)
    show Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (φ.symm ∘ F t ∘ ψ.symm) x)
    rw [h4.mfderiv]
    exact (φ.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp ((hFd t ht _).comp
      (ψ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective)
  · funext x
    simp [hF0]

end Manifold3
