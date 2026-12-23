/-
Regular paths and families over surfaces with carried families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedData

/-!
# Regular choices for carried circles

A diffeomorphism carries the families of circles of one multi-diagram to those of another one, and
lies under a biholomorphism of marked surfaces.  Then there are data, regular paths of almost
complex structures and regular families over the triangle on the two surfaces that the
biholomorphism carries to each other.

## Main results

* `RefinedNotions.SignedNaturality.exists_carried_choices`: the data, the paths and the families.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A biholomorphism carries some path to any given one. -/
theorem exists_intertwinesPaths_left {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {κ : S ≃ₜ S'}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm) {d d' : ℕ} (e : d' = d)
    (K : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')) :
    ∃ P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d), IntertwinesPaths κ P K := by
  subst e
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries_of_mdifferentiable (n' := d') hκ.1 hκ.2 rfl
  exact ⟨pullbackPath F K, F, hF, fun s _ x v =>
    intertwines_pullbackPath F K s x v⟩

variable {N : ℕ} {M M' : MultiDiagram N}
  {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M'.Surface} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Z : MarkedSurface M.Surface} {Z' : MarkedSurface M'.Surface} {κ : Z.Carrier ≃ₜ Z'.Carrier}

/-- **Regular choices** for two multi-diagrams that a biholomorphism carries to each other. -/
theorem exists_carried_choices (h : IsCarriedMulti M M' id Φ)
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Z'.map (Φ p)) (hΦ : IsOrientationPreservingOn Φ univ) :
    ∃ (Δ : MultiAnalyticData M) (Δ' : MultiAnalyticData M') (J : Fin N → Fin N → MarkedPath Z)
      (J' : Fin N → Fin N → MarkedPath Z'),
      (∀ a b hab, (markedMultiData Z Δ).IsRegularPath 3 a b hab (J a b)) ∧
      (∀ a b hab, (markedMultiData Z' Δ').IsRegularPath 3 a b hab (J' a b)) ∧
      (∀ a b, IntertwinesPaths κ (J a b) (J' a b)) ∧ ∀ {i j l}, i ≠ j → j ≠ l → i ≠ l →
        ∃ K K', (markedMultiData Z Δ).IsRegularFamily 3 J i j l K ∧
          (markedMultiData Z' Δ').IsRegularFamily 3 J' i j l K' ∧
            ∀ z, IntertwinesPaths κ (fun _ => K z) fun _ => K' z := by
  obtain ⟨Δ'⟩ := MultiDiagram.nonempty_multiAnalyticData M'
  obtain ⟨Δ, hP, hK⟩ := exists_markedMultiData_of_carried h hκ hm hΦ Δ'
  have hJ' : ∀ a b, ∃ P, ∀ hab, (markedMultiData Z' Δ').IsRegularPath 3 a b hab P := fun a b => by
    by_cases hab : a = b
    · exact ⟨0, fun h => (h hab).elim⟩
    · exact (exists_regularPath _ hab).imp fun _ h _ => h
  choose J' hJ' using hJ'
  choose J hJ using fun a b => exists_intertwinesPaths_left hκ h.d_eq (J' a b)
  refine ⟨Δ, Δ', J, J', fun a b hab => hP (hJ a b) (hJ' a b hab), hJ', hJ,
    fun {i j l} hij hjl hil => ?_⟩
  obtain ⟨L, K', e₁, e₂, e₃, hK'⟩ := exists_isRegularFamily_of_isPath hij hjl hil (hJ' i j hij).path
    (hJ' j l hjl).path (hJ' i l hil).path
  have hK' : (markedMultiData Z' Δ').IsRegularFamily 3 J' i j l K' := ⟨hK'.1, e₁ ▸ e₂ ▸ e₃ ▸ hK'.2⟩
  obtain ⟨K, hK, hi⟩ := hK hij hjl hil (hJ i j) (hJ j l) (hJ i l) hK'
  exact ⟨K, K', hK, hK', hi⟩

end RefinedNotions.SignedNaturality
