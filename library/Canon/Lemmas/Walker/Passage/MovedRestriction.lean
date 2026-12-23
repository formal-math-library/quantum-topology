/-
The map of irreducible classes given by a restriction followed by a stratified isotopy.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Walker.BaseCase.Count
import Canon.Lemmas.Walker.Perturbation.SmoothFamily

/-!
# Moved restrictions

A surjective homomorphism `j : Γ → G` maps the irreducible classes of representations of `G` to
those of `Γ`.  A stratified isotopy of the representations of `Γ` moves their images.  The maps
obtained in this way are smooth, also in the time, and proper.

## Main results

* `ComparisonTheorems.Walker.IsStratifiedIsotopy.exists_isMovedRestriction`: the family of these maps.
* `ComparisonTheorems.Walker.IsMovedRestriction.contMDiff_and_isProperMap`: the map for one time.
-/

open Function Matrix Set
open SU2Rep hiding IsIrreducible
open scoped ContDiff Manifold

namespace ComparisonTheorems.Walker

variable {Γ G : Type*} [Group Γ] [Group G] {j : Γ →* G} {m n : ℕ}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A stratified isotopy maps irreducible representations to irreducible ones. -/
theorem IsStratifiedIsotopy.isIrreducible_iff (hΦ : IsStratifiedIsotopy Φ) (t : ℝ)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} :
    SU2Rep.IsIrreducible (Φ t ρ) ↔ SU2Rep.IsIrreducible ρ := by
  refine not_iff_not.1 ⟨fun h => ?_, fun h => by rwa [hΦ.map_reducible t h]⟩
  rwa [← (Φ t).injective (hΦ.map_reducible t h)]

/-- There is only one moved restriction. -/
theorem IsMovedRestriction.eq {φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) →
    Γ →* specialUnitaryGroup (Fin 2) ℂ} {r r' : irreducibleLocus G → irreducibleLocus Γ}
    (h : IsMovedRestriction j φ r) (h' : IsMovedRestriction j φ r') : r = r' := by
  funext ⟨x, hx⟩
  obtain ⟨σ, rfl, -⟩ := id hx
  exact Subtype.ext ((h σ hx).trans (h' σ hx).symm)

/-- **Moved restrictions form a smooth family of proper maps.** -/
theorem IsStratifiedIsotopy.exists_isMovedRestriction [HasTraceCharts G m] [HasTraceCharts Γ n]
    (hΦ : IsStratifiedIsotopy Φ) (hj : Surjective j) (hG : HasTangentCharts G m) :
    ∃ R : ℝ × irreducibleLocus G → irreducibleLocus Γ,
      (∀ s, IsMovedRestriction j (Φ s) fun x => R (s, x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ R ∧
      ∀ T : Set ℝ, IsCompact T → ∀ S, IsCompact S → IsCompact {z | z.1 ∈ T ∧ R z ∈ S} := by
  have hs : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
        ∀ (t : ℝ) (σ : G →* specialUnitaryGroup (Fin 2) ℂ),
          F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (Φ t (σ.comp j) γ).1 p q := fun γ => by
    obtain ⟨k, δ, F, hF, h⟩ := hΦ.smooth γ
    exact ⟨k, j ∘ δ, F, hF, fun t σ => h t (σ.comp j)⟩
  obtain ⟨R, hR⟩ := exists_classFamily (f := fun t (σ : G →* specialUnitaryGroup (Fin 2) ℂ) =>
    Φ t (σ.comp j)) (fun t k σ => hΦ.map_conj t k (σ.comp j)) fun t σ hσ =>
      (hΦ.isIrreducible_iff t).2 (isIrreducible_comp_of_surjective hσ hj)
  exact ⟨R, hR, contMDiff_classes hG hs hR, fun T hT S hS =>
    isCompact_setOf_mem_of_family (continuous_of_smoothFamily hs) (fun t σ h =>
      isIrreducible_of_comp ((hΦ.isIrreducible_iff t).1 h)) hR hT hS⟩

/-- A restriction moved by a stratified isotopy is smooth and proper. -/
theorem IsMovedRestriction.contMDiff_and_isProperMap [HasTraceCharts G m] [HasTraceCharts Γ n]
    {s : ℝ} {r : irreducibleLocus G → irreducibleLocus Γ} (hr : IsMovedRestriction j (Φ s) r)
    (hΦ : IsStratifiedIsotopy Φ) (hj : Surjective j) (hG : HasTangentCharts G m) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ r ∧ IsProperMap r := by
  have := t2Space_repSpace (Γ := Γ)
  have := Manifold.locallyCompact_of_finiteDimensional (M := irreducibleLocus Γ) (𝓡 n)
  obtain ⟨R, hR, hs, hc⟩ := hΦ.exists_isMovedRestriction (n := n) hj hG
  rw [hr.eq (hR s)]
  exact ⟨hs.comp (contMDiff_const.prodMk contMDiff_id),
    isProperMap_of_isCompact_setOf hs.continuous (hc {s} isCompact_singleton) rfl⟩

end ComparisonTheorems.Walker
