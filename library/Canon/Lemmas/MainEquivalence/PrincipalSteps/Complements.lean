import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finitely many complements

In a finite-dimensional vector space with a subspace `G` there are finitely many subspaces among
which each subspace `Γ` has a complement with the smallest possible image modulo `G`.

## Main results

* `MainEquivalence.exists_finite_complements`
-/

open Submodule

namespace MainEquivalence

/-- **Finitely many complements** suffice for all subspaces, with smallest images modulo `G`. -/
theorem exists_finite_complements {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (G : Submodule K E) :
    ∃ 𝓛 : Finset (Submodule K E), ∀ Γ : Submodule K E, ∃ Λ ∈ 𝓛, IsCompl Γ Λ ∧
      Module.finrank K (Λ.map G.mkQ) = Module.finrank K (E ⧸ (Γ ⊔ G)) := by
  classical
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian G
  obtain ⟨b, hb⟩ := IsNoetherian.noetherian (⊤ : Submodule K E)
  refine ⟨(s ∪ b).powerset.image fun T : Finset E => span K (T : Set E), fun Γ => ?_⟩
  obtain ⟨t, hts, -, ht, ht'⟩ := exists_linearIndepOn_extension (K := K) (v := Γ.mkQ)
    (linearIndepOn_empty K _) (Set.empty_subset s)
  obtain ⟨c, hcb, htc, hc, hc'⟩ := exists_linearIndepOn_extension ht' (t := ↑(s ∪ b))
    (hts.trans (Finset.coe_subset.2 Finset.subset_union_left))
  have hle {A B : Set E} (h : Γ.mkQ '' A ⊆ span K (Γ.mkQ '' B)) : span K A ≤ span K B ⊔ Γ := by
    rw [sup_comm, ← comap_map_mkQ, map_span]
    exact span_le.2 fun x hx => h ⟨x, hx, rfl⟩
  have hd : Disjoint Γ (span K c) := by
    have := range_ker_disjoint (f := Γ.mkQ) (v := ((↑) : c → E)) hc'
    rw [Subtype.range_coe, ker_mkQ] at this
    exact this.symm
  have hcod : Γ ⊔ span K c = ⊤ := by
    rw [eq_top_iff, ← hb, sup_comm]
    exact (span_mono (by simp)).trans (hle hc)
  have hG : span K s ⊔ Γ = (span K c ⊓ span K s) ⊔ Γ := by
    refine le_antisymm (sup_le ((hle ht).trans ?_) le_sup_right) (sup_le_sup_right inf_le_right Γ)
    exact sup_le_sup_right (le_inf (span_mono htc) (span_mono hts)) Γ
  refine ⟨span K c, Finset.mem_image.2 ⟨((s ∪ b).finite_toSet.subset hcb).toFinset,
    by simpa using hcb, by simp⟩, ⟨hd, codisjoint_iff.2 hcod⟩, ?_⟩
  have h₁ := ((span K (s : Set E)).mkQ.domRestrict (span K c)).finrank_range_add_finrank_ker
  have h₂ : Module.finrank K ((span K (s : Set E)).mkQ.domRestrict (span K c)).ker =
      Module.finrank K ↥(span K c ⊓ span K s) := by
    rw [← finrank_map_subtype_eq, ← map_comap_subtype, LinearMap.domRestrict, LinearMap.ker_comp,
      ker_mkQ]
  rw [LinearMap.range_domRestrict, h₂] at h₁
  have h₃ := finrank_quotient_add_finrank (Γ ⊔ span K (s : Set E))
  have h₄ := finrank_sup_add_finrank_inf_eq (span K c ⊓ span K (s : Set E)) Γ
  have h₅ := finrank_sup_add_finrank_inf_eq Γ (span K c)
  rw [← hG, (hd.symm.mono_left inf_le_left).eq_bot, finrank_bot] at h₄
  rw [hcod, hd.eq_bot, finrank_bot, finrank_top] at h₅
  rw [sup_comm] at h₃
  rw [sup_comm Γ]
  omega

end MainEquivalence
