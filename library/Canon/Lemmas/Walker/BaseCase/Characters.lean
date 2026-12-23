/-
For integral homology spheres only the trivial character comes from both handlebodies.
-/
import Canon.Lemmas.Walker.BaseCase.Stratified

/-!
# The common characters of an integral homology sphere

The characters that enter in Walker's count are those whose abelian representation comes from both
handlebodies of a Heegaard splitting.  For an integral homology sphere the trivial one is the only
one.  So the corrected intersection number is minus the intersection number of the irreducible
representations, up to half the correction term of the trivial character.

## Main results

* `ComparisonTheorems.Walker.IsStratifiedIsotopy.setOf_abelianRep_eq_singleton`
* `ComparisonTheorems.Walker.IsCorrectedIntersection.exists_eq_sub`
-/

open Matrix SU2Rep Function
open Casson.IsCassonOrientation (IsPresentationOrientation IsSymplecticOrientation evenTerms
  oddTerms)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂] {p : F →* Γ} {j₁ : Γ →* G₁}
  {j₂ : Γ →* G₂} {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- Only the trivial character has a trivial abelian representation. -/
theorem abelianRep_eq_one_iff {χ : F →* Circle} : abelianRep χ = 1 ↔ χ = 1 := by
  refine ⟨fun h => MonoidHom.ext fun x => Circle.ext ?_, fun h => h ▸ Gauge.torusSU2.comp_one⟩
  have h1 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) (DFunLike.congr_fun h x)
  simpa [abelianRep, Gauge.torusSU2] using h1

/-- If only the trivial homomorphisms of `Γ` to abelian groups come from both `G₁` and `G₂`, only
the trivial character comes from both at the end of a stratified isotopy. -/
theorem IsStratifiedIsotopy.setOf_abelianRep_eq_singleton (hΦ : IsStratifiedIsotopy Φ)
    (hp : Surjective p)
    (hab : Surjective fun γ => (Abelianization.of (j₁ γ), Abelianization.of (j₂ γ)))
    (h₁ : ∀ σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.IsIrreducible σ →
      SU2Rep.IsIrreducible (σ.comp j₁))
    (h₂ : ∀ τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.IsIrreducible τ →
      SU2Rep.IsIrreducible (τ.comp j₂)) :
    {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id} = {1} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨1, ?_⟩, 1, ?_⟩, ?_⟩
  · change (Φ 1 ((1 : G₁ →* specialUnitaryGroup (Fin 2) ℂ).comp j₁)).comp p = _
    rw [abelianRep_eq_one_iff.2 rfl, MonoidHom.one_comp, hΦ.2.2.2.2 1 _ not_isIrreducible_one,
      MonoidHom.one_comp]
  · rw [abelianRep_eq_one_iff.2 rfl]
    rfl
  · rintro χ ⟨⟨σ, hσ⟩, τ, hτ⟩
    have he : Φ 1 (σ.comp j₁) = τ.comp j₂ := (MonoidHom.cancel_right hp).1 (hσ.trans hτ.symm)
    have hred : ¬SU2Rep.IsIrreducible (τ.comp j₂) := fun h => by
      obtain ⟨a, b, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 h
      obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      have hx : ∀ x, (τ.comp j₂) (p x) = Gauge.torusSU2 (χ x) := DFunLike.congr_fun hτ
      rw [hx, hx] at hne
      exact hne ((Commute.all (χ x) (χ y)).map Gauge.torusSU2)
    have hτ' : ¬SU2Rep.IsIrreducible τ := fun h => hred (h₂ τ h)
    have hσ' : ¬SU2Rep.IsIrreducible σ := fun h =>
      hred (he ▸ (hΦ.isIrreducible_iff 1).2 (h₁ σ h))
    rw [hΦ.2.2.2.2 1 _ fun h => hσ' (isIrreducible_of_comp h)] at he
    obtain ⟨-, rfl⟩ := eq_one_of_surjective_abelianization hab (commute_of_not_isIrreducible hσ')
      (commute_of_not_isIrreducible hτ') he
    exact abelianRep_eq_one_iff.1 (hτ.symm.trans rfl)

/-- If only the trivial homomorphisms of `Γ` to abelian groups come from both `G₁` and `G₂`, the
corrected intersection number is half the correction term `r` of the trivial character minus the
intersection number of the irreducible representations. -/
theorem IsCorrectedIntersection.exists_eq_sub {g : ℕ} [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c : FreeGroupBasis (Fin (2 * g)) F} {x₁ : FreeGroupBasis (Fin g) G₁}
    {x₂ : FreeGroupBasis (Fin g) G₂} {w : ℝ} (h : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w)
    (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (hab : Surjective fun γ => (Abelianization.of (j₁ γ), Abelianization.of (j₂ γ))) :
    ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁))
      (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂))
      (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ))
      (r₁ : irreducibleLocus G₁ → irreducibleLocus Γ)
      (r₂ : irreducibleLocus G₂ → irreducibleLocus Γ) (r : ℝ),
      IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
      IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∧
      IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) oS ∧
      IsMovedRestriction j₁ (Φ 1) r₁ ∧ IsMovedRestriction j₂ id r₂ ∧
      Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂ ∧
      IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) 1 r ∧
      w = r / 2 - Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  obtain ⟨o₁, o₂, oS, r₁, r₂, I, h₁, h₂, hS, hr₁, hr₂, ht, hI, rfl⟩ := h
  have hA := hΦ.setOf_abelianRep_eq_singleton hp hab (hΦ.isIrreducible_comp hr₁) fun τ hτ =>
    mk_mem_irreducibleLocus_iff.1 (hr₂ τ (mk_mem_irreducibleLocus_iff.2 hτ) ▸ (r₂ _).2)
  refine ⟨o₁, o₂, oS, r₁, r₂, I 1, h₁, h₂, hS, hr₁, hr₂, ht, (hI 1 (hA.ge rfl)).2, ?_⟩
  rw [hA, finsum_mem_singleton]

end ComparisonTheorems.Walker
