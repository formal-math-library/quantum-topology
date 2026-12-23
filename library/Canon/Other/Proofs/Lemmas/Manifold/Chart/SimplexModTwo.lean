import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop

/-!
# A straight simplex in a chart is not null modulo two at its inner points

A simplex that is straight and non-degenerate in a chart generates the local homology at each of
its inner points, so it is not null there even modulo two.

## Main results

* `Canon.isCycleAway_chartSimplex`
* `Canon.not_isNullAwayMod_two_chartSimplex`
-/

noncomputable section

open Set Module

namespace Canon

variable {M : Type} [TopologicalSpace M] {m : ℕ}
  (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))))
  {v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1))} {t₀ : stdSimplex ℝ (Fin (m + 2))}
  {σ : SingularSimplex M (m + 1)} (hind : LinearIndependent ℝ (simplexEdges v))
  (ht₀ : ∀ k, 0 < t₀ k) (hv : ∀ t, straightSimplex v t ∈ φ.target)
  (hσ : ∀ t, σ t = φ.symm (straightSimplex v t))
include hind ht₀ hv hσ

/-- The boundary of a straight simplex in a chart misses its inner points. -/
theorem isCycleAway_chartSimplex : IsCycleAway {σ t₀} σ.toChain := by
  rw [isCycleAway_succ, ← ContinuousMap.comp_id σ, ← pushChain_toChain,
    ← pushChain_singularBoundary]
  refine pushChain_mem_chainsWithin σ ?_ (singularBoundary_id_mem_simplexFrontier m)
  intro t ht h'
  refine straightSimplex_ne_of_interior hind ht₀ ht ?_
  have h'' : φ.symm (straightSimplex v t) = φ.symm (straightSimplex v t₀) := by
    rw [← hσ, ← hσ]; exact h'
  rw [← φ.right_inv (hv t), ← φ.right_inv (hv t₀), h'']

/-- A straight simplex in a chart is not null modulo two away from an inner point. -/
theorem not_isNullAwayMod_two_chartSimplex [T2Space M] :
    ¬IsNullAwayMod 2 {σ t₀} σ.toChain := by
  intro hnull
  set x := σ t₀ with hx₀
  have hcyc := isCycleAway_chartSimplex φ hind ht₀ hv hσ
  obtain ⟨w, h⟩ := hnull
  obtain ⟨z, hz, h0⟩ : ∃ z, IsCycleAway {x} z ∧
      IsNullAway {x} (σ.toChain - (2 : ℤ) • z) := by
    refine ⟨-w, ?_, by rwa [zsmul_neg, sub_neg_eq_add]⟩
    obtain ⟨a, ha⟩ := h
    rw [isCycleAway_succ, map_neg, neg_mem_iff]
    refine mem_chainsOf_of_zsmul_mem (p := 2) two_ne_zero ?_
    show (2 : ℤ) • singularBoundary M m w ∈ chainsWithin {x}ᶜ m
    have h1 := singularBoundary_mem_chainsWithin ha
    rw [map_sub, map_add, map_zsmul, singularBoundary_boundary, sub_zero] at h1
    simpa using sub_mem h1 (isCycleAway_succ.1 hcyc)
  have hmem : ∀ t, σ t ∈ φ.source := fun t ↦ by rw [hσ]; exact φ.map_target (hv t)
  have hφσ : ∀ t, φ (σ t) = straightSimplex v t := fun t ↦ by rw [hσ]; exact φ.right_inv (hv t)
  have hint : ({x} : Set M) ⊆ interior φ.source :=
    singleton_subset_iff.2 (by rw [φ.open_source.interior_eq]; exact hmem t₀)
  let σ₁ : SingularSimplex φ.source (m + 1) :=
    ⟨fun t ↦ ⟨σ t, hmem t⟩, σ.continuous.subtype_mk hmem⟩
  let f : C(φ.source, EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun y ↦ φ y, φ.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2⟩
  have hf : f.comp σ₁ = straightSimplex v := ContinuousMap.ext hφσ
  have hfx : MapsTo f ((Subtype.val : φ.source → M) ⁻¹' {x})ᶜ
      ({straightSimplex v t₀}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun y hy h' ↦
    hy (φ.injOn y.2 (hmem t₀)
      ((show φ y.1 = straightSimplex v t₀ from h').trans (hφσ t₀).symm))
  have hσc : IsCycleAway ((Subtype.val : φ.source → M) ⁻¹' {x}) σ₁.toChain := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id σ₁, ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ₁ ?_ (singularBoundary_id_mem_simplexFrontier m)
    intro t ht h'
    refine straightSimplex_ne_of_interior hind ht₀ ht ?_
    rw [← hφσ, ← hφσ, show σ t = σ t₀ from h']
  obtain ⟨z', hz', hzz'⟩ := exists_pushChain_isNullAway_sub (U := φ.source) isClosed_singleton
    hint hz
  have h1 : IsNullAway {x}
      (pushChain (subtypeInclusion φ.source) _ ((1 : ℤ) • σ₁.toChain - (2 : ℤ) • z')) := by
    rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain, one_zsmul]
    have := h0.add (hzz'.zsmul 2)
    rw [zsmul_sub, sub_add_sub_cancel] at this
    exact this
  have h2 := (IsNullAway.of_pushChain isClosed_singleton hint
    ((hσc.zsmul 1).sub (hz'.zsmul 2)) h1).pushChain f hfx
  rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain, hf] at h2
  have hdvd := dvd_of_isNullAway_straightSimplex_sub finrank_euclideanSpace_fin hind ht₀
    (hz'.pushChain f hfx) h2
  omega

end Canon

end
