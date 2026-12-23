import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# A manifold from open pieces

A space that is covered by open manifolds, any two of which change smoothly into each other where
they overlap, is a manifold itself.

## Main results

* `Manifold.exists_isManifold_of_pieces`
-/

open Set Function Filter Topology FieldTheoryResults.RTDefect
open scoped Manifold ContDiff

namespace Manifold

/-- **A manifold from pieces.**  A space covered by open manifolds which change smoothly into each
other is a manifold in which they are open. -/
theorem exists_isManifold_of_pieces {ι P : Type*} {N : ι → Type*} {E H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I ∞ (N i)]
    [TopologicalSpace P] {Ψ : ∀ i, N i → P} (hΨ : ∀ i, IsOpenEmbedding (Ψ i))
    (hcov : ∀ p, ∃ i a, Ψ i a = p)
    (ht : ∀ i k a b, i ≠ k → Ψ i a = Ψ k b → ∃ f : N i → N k, ContMDiffAt I I ∞ f a ∧
      ∀ᶠ x in 𝓝 a, Ψ k (f x) = Ψ i x) :
    ∃ (_ : ChartedSpace H P) (_ : IsManifold I ∞ P), ∀ i, IsLocalDiffeomorph I I ∞ (Ψ i) := by
  let _ := sigmaChartedSpace (H := H) N
  have := isManifold_sigmaChartedSpace N I (n := ∞)
  have hmk := isLocalDiffeomorph_sigmaMk N I (n := ∞)
  let q : (Σ i, N i) → P := fun p => Ψ p.1 p.2
  have hql : IsLocalHomeomorph q := fun ⟨i, x⟩ =>
    (IsLocalHomeomorphOn.of_comp_right (g := q) (f := Sigma.mk i) (s := univ)
      (hΨ i).isLocalHomeomorph.isLocalHomeomorphOn
      IsOpenEmbedding.sigmaMk.isLocalHomeomorph.isLocalHomeomorphOn) _ ⟨x, trivial, rfl⟩
  have hqs : Surjective q := fun p => by
    obtain ⟨i, a, h⟩ := hcov p
    exact ⟨⟨i, a⟩, h⟩
  have htr : HasContMDiffTransitions I ∞ q := by
    rintro ⟨i, a⟩ ⟨k, b⟩ h
    obtain rfl | hik := eq_or_ne i k
    · obtain rfl : a = b := (hΨ i).injective h
      exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨f, hf, hfe⟩ := ht i k a b hik h
    let F : (Σ i, N i) → Σ i, N i := extend (Sigma.mk i) (Sigma.mk k ∘ f) id
    have hF : ∀ x, F ⟨i, x⟩ = ⟨k, f x⟩ := fun x => sigma_mk_injective.extend_apply _ _ x
    refine ⟨F, (hmk i a).contMDiffAt_comp_iff.1 (((hmk k).contMDiff.contMDiffAt.comp a hf
      ).congr_of_eventuallyEq (Eventually.of_forall hF)), ?_, ?_⟩
    · rw [hF, (hΨ k).injective (hfe.self_of_nhds.trans h)]
    · rw [Sigma.nhds_mk, eventually_map]
      filter_upwards [hfe] with x hx
      rw [hF]
      exact hx
  let cP : ChartedSpace H P := hql.chartedSpace hqs
  exact ⟨cP, isManifold_chartedSpace hql hqs htr, fun i x => IsLocalDiffeomorphAt.comp _ _ (hmk i x)
    (isLocalDiffeomorph_chartedSpace hql hqs htr _)⟩

end Manifold
