/-
For integral homology spheres the irreducible count is the same for every stratified isotopy.
-/
import Canon.Lemmas.Walker.Passage.MovedRestriction

/-!
# Stratified isotopies for integral homology spheres

In Walker's count an isotopy compatible with the stratification moves the representations of one
handlebody.  For a splitting of an integral homology sphere the intersection number of the
irreducible representations is then the same as for an isotopy with compact support in the
irreducible ones, as in Casson's count.

## Main results

* `ComparisonTheorems.Walker.IsStratifiedIsotopy.exists_intersectionNumber_eq`
-/

open Matrix SU2Rep Function
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker.IsStratifiedIsotopy

variable {Γ : Type*} [Group Γ] {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- If the moved restrictions of irreducible representations are irreducible, so are the
restrictions themselves. -/
theorem isIrreducible_comp (hΦ : IsStratifiedIsotopy Φ) {G₁ : Type*} [Group G₁] {j₁ : Γ →* G₁}
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} (hr₁ : IsMovedRestriction j₁ (Φ 1) r₁)
    (σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (hσ : SU2Rep.IsIrreducible σ) :
    SU2Rep.IsIrreducible (σ.comp j₁) :=
  (hΦ.isIrreducible_iff 1).1 (mk_mem_irreducibleLocus_iff.1
    (hr₁ σ (mk_mem_irreducibleLocus_iff.2 hσ) ▸ (r₁ _).2))

/-- **Independence of the isotopy.**  If only the trivial homomorphisms of `Γ` to abelian groups
come from both `G₁` and `G₂`, the intersection number at the end of a stratified isotopy is that at
the end of an isotopy `η` with compact support in the irreducible representations. -/
theorem exists_intersectionNumber_eq (hΦ : IsStratifiedIsotopy Φ) {g : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
    [HasTraceCharts Γ (6 * g - 6)] {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂)
    (hab : Surjective fun γ => (Abelianization.of (j₁ γ), Abelianization.of (j₂ γ)))
    (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂))
    (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ))
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hr₁ : IsMovedRestriction j₁ (Φ 1) r₁) (hr₂ : IsMovedRestriction j₂ id r₂)
    (h₁ : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    ∃ (r₀ : irreducibleLocus G₁ → irreducibleLocus Γ)
      (η : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ),
      IsMovedRestriction j₁ id r₀ ∧ Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) η ∧
      Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (η 1 ∘ r₀) r₂ ∧
      {p : irreducibleLocus G₁ × irreducibleLocus G₂ | η 1 (r₀ p.1) = r₂ p.2}.Finite ∧
      Manifold.intersectionNumber o₁ o₂ oS (η 1 ∘ r₀) r₂ =
        Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  have key := exists_isotopy_intersectionNumber_eq (f := fun t σ => Φ t (σ.comp j₁)) x₁ x₂ hab
    (fun γ => ?_) (fun t k σ => hΦ.2.2.2.1 t k (σ.comp j₁))
    (fun t σ hσ => hΦ.2.2.2.2 t _ fun h => hσ (isIrreducible_of_comp h))
    (fun t σ hσ => (hΦ.isIrreducible_iff t).2 (hΦ.isIrreducible_comp hr₁ σ hσ)) o₁ o₂ oS hr₁ hr₂ h₁
  · rw [hΦ.1] at key
    exact key
  · obtain ⟨k, δ, F, hF, h⟩ := hΦ.2.1 γ
    exact ⟨k, fun i => j₁ (δ i), F, hF, fun t σ => h t (σ.comp j₁)⟩

end ComparisonTheorems.Walker.IsStratifiedIsotopy
