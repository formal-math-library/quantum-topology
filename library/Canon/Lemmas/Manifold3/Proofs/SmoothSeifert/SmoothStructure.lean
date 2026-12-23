import Canon.Bridge.Proofs.Surface.SmoothWithBoundary
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold3.SeifertFibred.SmoothTotalSpace
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Seifert fibrations are smooth for some smooth structure

The space of fibres of a Seifert fibration is a surface, possibly with boundary, and so it has a
smooth structure. The total space has one for which every fibre has a neighbourhood diffeomorphic to
a fibred solid torus.

## Main results

* `Manifold3.HasSmoothTorus.comap_symm`: smooth fibred solid tori under diffeomorphisms.
* `Manifold3.SeifertFibration.isTopologicalManifold_base`
* `Manifold3.SeifertFibration.exists_isManifold`
-/

open Set Function Filter Topology Manifold TopologicalSpace Metric
open NormalSurfaces.SeifertBase (exists_discChart)
open scoped Manifold ContDiff

namespace Manifold3

/-- A diffeomorphism carries smooth fibred solid tori over. -/
theorem HasSmoothTorus.comap_symm {M M' E E' H H' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' M'] {F : Setoid M}
    (Φ : M ≃ₘ^∞⟮I, J⟯ M') {x : M'} (h : HasSmoothTorus I F (Φ.symm x)) :
    HasSmoothTorus J (F.comap Φ.symm) x := by
  obtain ⟨p, q, f, g, hpq, hq, hf, hg, hgf, hn, hr⟩ := h
  refine ⟨p, q, Φ ∘ f, g ∘ Φ.symm, hpq, hq, Φ.contMDiff.comp_contMDiffOn hf, ?_,
    fun a ha => by simpa using hgf ha, ?_, fun z hz w y => ?_⟩
  · refine hg.comp Φ.symm.contMDiff.contMDiffOn ?_
    rintro _ ⟨a, ha, rfl⟩
    simpa using mem_image_of_mem f ha
  · rw [mem_nhdsSet_iff_forall] at hn ⊢
    intro y hy
    rw [image_comp, ← Φ.apply_symm_apply y]
    exact Φ.toHomeomorph.isOpenMap.image_mem_nhds (hn _ hy)
  · rw [Setoid.comap_rel, comp_apply, Φ.symm_apply_apply, hr z hz]
    exact exists_congr fun θ => Φ.symm_apply_eq

variable {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)

/-- The space of fibres is a surface. -/
theorem SeifertFibration.isTopologicalManifold_base :
    TopManifold.IsTopologicalManifold 2 (Quotient S.fibres) := by
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun b => ?_
  obtain ⟨D, hD⟩ := exists_discChart S b
  let χ : interior (range D.disc) → closedBall (0 : ℂ) 1 :=
    D.isClosedEmbedding_disc.isEmbedding.toHomeomorph.symm ∘ inclusion interior_subset
  have hχ : IsOpenEmbedding χ :=
    D.isClosedEmbedding_disc.isEmbedding.toHomeomorph.symm.isOpenEmbedding.comp
      (.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val))
  exact TopManifold.IsTopologicalManifold.exists_halfSpace_chart_apply
    (TopManifold.isTopologicalManifold_complexClosedBall.of_isOpenEmbedding hχ)
    isOpen_interior.isOpenEmbedding_subtypeVal ⟨b, hD⟩

/-- **A Seifert fibration is smooth for some smooth structure.** -/
theorem SeifertFibration.exists_isManifold :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M),
      ∀ x, HasSmoothTorus (𝓡∂ 3) S.fibres x := by
  obtain ⟨_, _⟩ := TopManifold.exists_isManifold_of_surface S.isTopologicalManifold_base
  obtain ⟨_, _, h⟩ := S.exists_isManifold_of_base
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := (Equiv.sumComm _ _).trans finSumFinEquiv
  let Φ := EuclideanProdOverHalfSpace.diffeomorph e rfl M ∞
  exact ⟨ModelChange.instChartedSpace _ M _, EuclideanProdOverHalfSpace.instIsManifold e rfl M,
    fun x => (h x).comap_symm Φ⟩

end Manifold3
