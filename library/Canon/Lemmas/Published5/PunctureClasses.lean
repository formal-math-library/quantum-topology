import Canon.Lemmas.Surface.PuncturedCompletion
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap
import Canon.Surface.MappingClassGroup

/-!
# Mapping classes and punctures

A homeomorphism of a punctured surface extends to the closed surface and permutes the punctures, and
the permutation depends only on the mapping class.
-/

noncomputable section

open Filter Topology Teichmuller Teichmuller.DecoratedSpace
open scoped Manifold ContDiff

namespace Published5

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}

/-- A homeomorphism of a punctured surface extends to the closed surface. -/
theorem exists_homeomorph_extends (hS : Surface.IsPuncturedSurface j g n) (φ : S ≃ₜ S) :
    ∃ φ' : Sbar ≃ₜ Sbar, ∀ x, φ' (j x) = j (φ x) := by
  have := hS.1.compactSpace
  have := hS.1.t2Space
  have hr : Set.range (j ∘ φ) = Set.range j := φ.surjective.range_comp j
  have hS' : Surface.IsPuncturedSurface (j ∘ φ) g n :=
    ⟨hS.1, hS.2.1.comp φ.isOpenEmbedding, hr ▸ hS.2.2.1, hr ▸ hS.2.2.2⟩
  obtain ⟨φ', h⟩ := hS'.exists_homeomorph_completion hS.2.1 hS.2.2.1 fun x _ => by
    obtain ⟨E, hE, hE0, -⟩ := exists_chart_of_isPuncturedSurface hS (univ_mem (f := 𝓝 x))
    exact ⟨hE.toOpenPartialHomeomorph.symm, 0, trivial, hE0⟩
  exact ⟨φ', congrFun h⟩

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- Diffeomorphisms of one mapping class permute the punctures in the same way. -/
theorem punctureMap_eq_of_mk_eq (hS : Surface.IsPuncturedSurface j g n)
    {φ ψ : Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk φ : Surface.Mod o ∅) = QuotientGroup.mk ψ) (q : Puncture j) :
    punctureMap j (φ : S ≃ₜ S) q = punctureMap j (ψ : S ≃ₜ S) q := by
  obtain ⟨F, -, hF, hF0, hF1⟩ := QuotientGroup.eq.1 h
  have key : punctureMap j (F 0) q = q := punctureMap_eq hS fun N hN => by
    obtain ⟨V, hV, hVN⟩ := exists_nhds_isotopy_mem hS (fun t : unitInterval => F t)
      (hF.continuous.comp (continuous_subtype_val.prodMap continuous_id)) (t₀ := 1)
      (fun x => DFunLike.congr_fun hF1 x) q.2 hN
    exact mem_map.2 (mem_of_superset (preimage_mem_comap hV) fun x hx => hVN 0 x hx)
  have hψ : (ψ : S ≃ₜ S) = (F 0).trans (φ : S ≃ₜ S) := by
    rw [hF0]
    exact Homeomorph.ext fun x => ((φ : S ≃ₜ S).apply_symm_apply _).symm
  rw [hψ, punctureMap_trans hS, key]

end Published5
