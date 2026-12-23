/-
Two handlebodies in clean and transverse position have finitely many common classes.
-/
import Canon.Lemmas.Manifold.TransverseMeetings
import Canon.Lemmas.Walker.Passage.Characters
import Canon.Lemmas.Walker.Passage.Homology

/-!
# Finitely many common classes

Let a stratified isotopy move the representations that come from the first handlebody of a Heegaard
splitting of a rational homology sphere until the irreducible ones are transverse to those from the
second handlebody and all common abelian ones are clean.  Then finitely many irreducible classes are
common.

## Main results

* `ComparisonTheorems.Walker.finite_meetings_of_meetCleanly`
-/

open Matrix SU2Rep Set Function
open Casson.IsCassonOrientation (homologyMatrix)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- **The common irreducible classes are finite in number**, if the common abelian ones are clean,
the irreducible ones transverse, and the determinant of the homology matrix is not `0`. -/
theorem finite_meetings_of_meetCleanly [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂} (hp : Surjective p)
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (h : (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det ≠ 0)
    {s : ℝ} (hA : ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} (hr₁ : IsMovedRestriction j₁ (Φ s) r₁)
    {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ} (hr₂ : IsMovedRestriction j₂ id r₂)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    {q : irreducibleLocus G₁ × irreducibleLocus G₂ | r₁ q.1 = r₂ q.2}.Finite := by
  refine ht.finite_meetings (by omega) ?_ ?_ ?_
  · exact (hr₁.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) hΦ hj₁
      (hasTangentCharts_of_freeGroupBasis x₁)).1
  · exact (IsMovedRestriction.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) (s := 0)
      hr₂ IsStratifiedIsotopy.one hj₂ (hasTangentCharts_of_freeGroupBasis x₂)).1
  · exact isCompact_meetings_of_meetCleanly hΦ c x₁ x₂ hp hj₁ hj₂
      (fun f₁ f₂ hf => eq_zero_of_det_homologyMatrix_ne_zero h fun γ => hf (p γ)) hA hr₁ hr₂

end ComparisonTheorems.Walker
