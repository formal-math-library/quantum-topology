/-
Lemmas only: invariance of the count on a family of solid tori from its wall terms.
-/
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Invariance.Adequate
import Canon.Lemmas.SkeinCount.Invariance.EmbeddedTerm
import Canon.Lemmas.SkeinCount.Invariance.Exponent
import Canon.Lemmas.SkeinCount.Invariance.Nodal

/-!
# Invariance of the count on a family of solid tori

On branes on `Circle × ℂ` in a six-manifold, two counts at the ends of a generic path have one class
in the completed skein, given that the three kinds of crossings have local terms
(`SkeinsOnBranes.WeightedScheme.IsGenericPath.mk_eq_mk_of_walls`).
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B}

/-- **Invariance from the wall terms.**  Counts at the ends of a generic path over solid tori agree
in the completed skein when crossings have local terms. -/
theorem IsGenericPath.mk_eq_mk_of_walls (hdim : finrank ℝ E = 6) {γ : ℝ → S.Param}
    (hγ : S.IsGenericPath γ) (hγc : Continuous γ) {k : S.Param → S.Point → ℤ} (hk : S.IsExponent k)
    (hwall : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ S.moduli (γ t), S.IsCrossing γ t c →
      ∃ P, S.HasLocalTermWith k γ (Icc 0 1 \ {t}) t (insert c (S.nodalOver (γ t) c)) P)
    {f₀ f₁ : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (hf₀ : S.IsCountWith k (γ 0) f₀)
    (hf₁ : S.IsCountWith k (γ 1) f₁) :
    CompletedSkein.mk B.orientation f₀ = CompletedSkein.mk B.orientation f₁ := by
  refine hγ.mk_eq_mk_of_local (fun l c _ he ht => (S.curve c).exists_hasLink he ht)
    (fun t ht c' hc' hn => ?_) (fun l c _ he ht => S.nodalOver_eq_empty he ht)
    (fun l c₁ c₂ c' h₁ h₂ => S.eq_of_mem_nodalOver h₁ h₂)
    (fun t _ c hc he ht T w _ hw => ?_) (fun t ht c hc h => ?_) hf₀ hf₁
  · obtain ⟨c, hc, hcn, hmem, hlt⟩ :=
      S.exists_mem_nodalOver hc' hn (hγ.exists_normalisation t ht c' hc')
    exact ⟨c, hc, hcn, hmem, hlt.le⟩
  · obtain ⟨L₀, hL₀⟩ := (S.curve c).exists_hasLink he ht
    obtain ⟨P, hP⟩ := S.exists_hasLocalTerm_of_hasLocalWeight hdim hγc hc he ht
      ((S.hasCurveTopology.eventually_hasLink he.1 hL₀).mono fun _ h _ _ => h) hw
    have h := hk.near _ c hc he.1 fun p hp =>
      NodalMap.IsTransverseOff.mem_offReturn ht (notMem_empty p) hp
    rw [S.nodalOver_eq_empty he ht, insert_empty_eq] at h
    exact hP.hasLocalTermWith hγc (finite_singleton c) h
  · obtain ⟨hf, hU⟩ := S.finite_nodalOver_crossing ht h
    exact ⟨hf, hU, hwall t ht c hc h⟩

end SkeinsOnBranes.WeightedScheme

end
