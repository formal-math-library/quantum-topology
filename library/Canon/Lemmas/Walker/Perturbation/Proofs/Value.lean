/-
A clean perturbation gives a corrected intersection number for finitely many handlebodies at once.
-/
import Canon.Lemmas.Walker.Exchange.CompactNumber
import Canon.Lemmas.Walker.Passage.MovedRestriction
import Canon.Lemmas.Walker.Perturbation.Proofs.Transverse

/-!
# Values of the corrected intersection number

Let an isotopy move the representations that come from one handlebody until they meet those that
come from finitely many other handlebodies cleanly at all common abelian representations.  A further
isotopy, away from the reducible representations, makes the irreducible classes transverse to all
the others, and changes neither the correction terms nor the intersection numbers.

## Main results

* `ComparisonTheorems.Walker.exists_isCorrectedIntersection`
-/

open Function Matrix Module Set
open SU2Rep hiding IsIrreducible
open scoped ContDiff Manifold

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {ι F Γ G₁ : Type*} {G₂ : ι → Type*} [Group F] [Group Γ] [Group G₁]
  [∀ i, Group (G₂ i)]

/-- **A clean perturbation has a corrected intersection number**, with finitely many handlebodies at
once, after a further isotopy that fixes the representations near the reducible ones. -/
theorem exists_isCorrectedIntersection [Finite ι] [HasTraceCharts G₁ (3 * g - 3)]
    [∀ i, HasTraceCharts (G₂ i) (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} (hp : Surjective p)
    {j₁ : Γ →* G₁} (hj₁ : Surjective j₁) {j₂ : ∀ i, Γ →* G₂ i} (hj₂ : ∀ i, Surjective (j₂ i))
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : ∀ i, FreeGroupBasis (Fin g) (G₂ i)}
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : ∀ i, Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus (G₂ i))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : ∀ i, IsPresentationOrientation (x₂ i) (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (o₂ i))
    (hoS : IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) oS)
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} (hr₁ : IsMovedRestriction j₁ (Φ 1) r₁)
    {r₂ : ∀ i, irreducibleLocus (G₂ i) → irreducibleLocus Γ}
    (hr₂ : ∀ i, IsMovedRestriction (j₂ i) id (r₂ i))
    (hc : ∀ i, IsCompact {q : irreducibleLocus G₁ × irreducibleLocus (G₂ i) | r₁ q.1 = r₂ i q.2})
    {I : ι → (F →* Circle) → ℝ}
    (hI : ∀ i χ, abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p (j₂ i) id →
      MeetCleanly (movedRestrictions p j₁ (Φ 1)) (movedRestrictions p (j₂ i) id) χ ∧
      IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p (j₂ i) id) χ
        (I i χ)) :
    ∃ Ψ, IsStratifiedIsotopy Ψ ∧ FixesNearReducible Ψ ∧
      ∀ i, IsCorrectedIntersection c p j₁ (j₂ i) x₁ (x₂ i) (fun t => Ψ t * Φ t)
        ((∑ᶠ χ ∈ {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p (j₂ i) id},
          I i χ) / 2 - compactIntersectionNumber o₁ (o₂ i) oS r₁ (r₂ i)) := by
  have hs₁ := hr₁.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) hΦ hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  have hs₂ : ∀ i, ContMDiff (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) ∞ (r₂ i) ∧ IsProperMap (r₂ i) :=
    fun i => IsMovedRestriction.contMDiff_and_isProperMap (s := 0) (hr₂ i)
      IsStratifiedIsotopy.one (hj₂ i) (hasTangentCharts_of_freeGroupBasis (x₂ i))
  obtain ⟨Ψ, ψ, hΨ, hψ, hΨψ, hnear, ht⟩ := exists_isStratifiedIsotopy_transverse hoS.1 hs₁.1
    (fun i => (hs₂ i).1) hs₁.2 (fun i => (hs₂ i).2) hc
  have hA : ∀ χ : F →* Circle, abelianRep χ ∈ movedRestrictions p j₁ (Ψ 1 * Φ 1) ↔
      abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) :=
    abelianRep_mem_movedRestrictions_mul_iff hp fun ρ => hΨ.map_reducible 1
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  refine ⟨Ψ, hΨ, hnear, fun i => ⟨o₁, o₂ i, oS, ψ 1 ∘ r₁, r₂ i, I i, ho₁, ho₂ i, hoS,
    hr₁.mul hΨψ, hr₂ i, ht i, fun χ hχ => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hI i χ ⟨(hA χ).1 hχ.1, hχ.2⟩
    exact ⟨(hnear.meetCleanly_mul_iff hp 1).2 h1, (hnear.isCorrectionTerm_mul_iff hΨ.zero hp).2 h2⟩
  · have := t2Space_repSpace (Γ := Γ)
    have := t2Space_repSpace (Γ := G₁)
    have := t2Space_repSpace (Γ := G₂ i)
    rw [compactIntersectionNumber_eq_of_isotopy hdim hs₁.1 (hs₂ i).1 hs₁.2 (hs₂ i).2 (hc i) hψ
      (ht i)]
    simp only [mem_inter_iff, hA]

end ComparisonTheorems.Walker
