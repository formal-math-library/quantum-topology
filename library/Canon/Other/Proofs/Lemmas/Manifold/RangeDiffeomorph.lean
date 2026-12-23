import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse

/-!
# Compact manifolds embedded with the same range

A continuous map through which a smooth map with bijective differentials factors a smooth map is
smooth, also at the boundary. So two compact manifolds embedded with bijective differentials onto
one subset are diffeomorphic over the embeddings.

## Main results

* `Canon.contMDiff_of_comp_bijective_mfderiv`
* `Canon.exists_diffeomorph_of_range_eq_of_bijective_mfderiv`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

omit [FiniteDimensional ℝ E] in
/-- A continuous map is smooth if its composite with a smooth map with bijective differentials
is. -/
theorem contMDiff_of_comp_bijective_mfderiv {k : M' → X} (hk : ContMDiff I' J ∞ k)
    (hbij : ∀ x, Bijective (mfderiv I' J k x)) {g : M → M'} (hg : Continuous g)
    (h : ContMDiff I J ∞ (k ∘ g)) : ContMDiff I I' ∞ g := by
  intro x
  set e := extChartAt I x
  have hs : ContMDiffOn 𝓘(ℝ, E) I' ∞ (g ∘ e.symm) e.target :=
    contMDiffOn_of_comp_eq_on (uniqueDiffOn_extChartAt_target x) isOpen_univ hk.contMDiffOn
      (fun y _ ↦ hbij y) (h.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
      (hg.comp_continuousOn (continuousOn_extChartAt_symm x)) (mapsTo_univ _ _) fun _ _ ↦ rfl
  have hc : ContMDiffOn I I' ∞ ((g ∘ e.symm) ∘ e) e.source :=
    hs.comp (contMDiffOn_extChartAt.mono (extChartAt_source I x).subset) fun y hy ↦ e.map_source hy
  exact (hc.congr fun y hy ↦ (congrArg g (e.left_inv hy)).symm).contMDiffAt
    (extChartAt_source_mem_nhds x)

/-- Two compact manifolds embedded with bijective differentials onto one subset are diffeomorphic
over the embeddings. -/
theorem exists_diffeomorph_of_range_eq_of_bijective_mfderiv [CompactSpace M] [CompactSpace M']
    [T2Space X] {j : M → X} {k : M' → X} (hj : ContMDiff I J ∞ j) (hji : Injective j)
    (hjb : ∀ x, Bijective (mfderiv I J j x)) (hk : ContMDiff I' J ∞ k) (hki : Injective k)
    (hkb : ∀ x, Bijective (mfderiv I' J k x)) (hrange : range j = range k) :
    ∃ Φ : M ≃ₘ^∞⟮I, I'⟯ M', ∀ x, k (Φ x) = j x := by
  have hje := (hj.continuous.isClosedEmbedding hji).isEmbedding
  have hke := (hk.continuous.isClosedEmbedding hki).isEmbedding
  choose f hf using fun x ↦ hrange.subset ⟨x, rfl⟩
  choose f' hf' using fun y ↦ hrange.symm.subset ⟨y, rfl⟩
  have hfc : Continuous f := hke.continuous_iff.2 (hj.continuous.congr fun x ↦ (hf x).symm)
  have hfc' : Continuous f' := hje.continuous_iff.2 (hk.continuous.congr fun y ↦ (hf' y).symm)
  refine ⟨⟨⟨f, f', fun x ↦ hji ((hf' _).trans (hf x)), fun y ↦ hki ((hf _).trans (hf' y))⟩,
    contMDiff_of_comp_bijective_mfderiv hk hkb hfc ?_,
    contMDiff_of_comp_bijective_mfderiv hj hjb hfc' ?_⟩, hf⟩
  · show ContMDiff I J ∞ (k ∘ f)
    rwa [show k ∘ f = j from funext hf]
  · show ContMDiff I' J ∞ (j ∘ f')
    rwa [show j ∘ f' = k from funext hf']

end Canon

end
