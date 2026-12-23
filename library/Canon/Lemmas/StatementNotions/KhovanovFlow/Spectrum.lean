/-
The two models of the Khovanov spectrum.
-/
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Values
import Canon.StatementNotions.FlowSpectrum

/-!
# The two models of the Khovanov spectrum

The Khovanov spectra made from framed flow categories are stably equivalent to those made from
spatial refinements of the Khovanov functor to the Burnside category.

## Main results

* `StatementNotions.exists_isFlowSpectrum`, `StatementNotions.exists_isFlowSpectrumLeft`: every oriented
  diagram has Khovanov spectra made from framed flow categories, for both ladybug matchings.
* `StatementNotions.IsFlowSpectrum.exists_isSpectrum`,
  `StatementNotions.IsFlowSpectrumLeft.exists_isSpectrumLeft`: each of them is stably equivalent to a
  Khovanov spectrum made from a spatial refinement.
* `StatementNotions.IsFlowSpectrum.nonempty_reducedCohomology_linearEquiv`: the same for the reduced
  cohomology.
-/

open CategoryTheory KhovanovB Topology

namespace StatementNotions

variable {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ} {X X' : FormalSuspension.{0}}

/-- Every oriented diagram has Khovanov spectra made from framed flow categories. -/
theorem exists_isFlowSpectrum (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ) :
    ∃ X, IsFlowSpectrum D o J X := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctor D o J
  obtain ⟨Y, hY⟩ := KhovanovFlow.exists_isFlowRealization F
  exact ⟨_, F, Y, hF, hY, rfl⟩

/-- Every oriented diagram has Khovanov spectra made from framed flow categories with the ladybug
matching of the left pair. -/
theorem exists_isFlowSpectrumLeft (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ) :
    ∃ X, IsFlowSpectrumLeft D o J X := by
  obtain ⟨-, F, hF, -⟩ := exists_isSpectrumLeft D o J
  obtain ⟨Y, hY⟩ := KhovanovFlow.exists_isFlowRealization F
  exact ⟨_, F, Y, hF, hY, rfl⟩

/-- **Comparison of the two models.** A Khovanov spectrum made from a framed flow category is stably
equivalent to one made from a spatial refinement. -/
theorem IsFlowSpectrum.exists_isSpectrum (h : IsFlowSpectrum D o J X) :
    ∃ X', IsSpectrum D o J X' ∧ X.StablyEquivalent X' := by
  obtain ⟨F, Y, hF, hY, rfl⟩ := h
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F _ le_rfl
  exact ⟨_, ⟨F, hF, _, R, rfl⟩, (hY.stablyEquivalent_realization R).suspend _⟩

/-- The comparison for the ladybug matching of the left pair. -/
theorem IsFlowSpectrumLeft.exists_isSpectrumLeft (h : IsFlowSpectrumLeft D o J X) :
    ∃ X', IsSpectrumLeft D o J X' ∧ X.StablyEquivalent X' := by
  obtain ⟨F, Y, hF, hY, rfl⟩ := h
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F _ le_rfl
  exact ⟨_, ⟨F, hF, _, R, rfl⟩, (hY.stablyEquivalent_realization R).suspend _⟩

/-- The base point of a Khovanov spectrum made from a framed flow category is cofibred. -/
theorem IsFlowSpectrum.cofibred_pt (h : IsFlowSpectrum D o J X) :
    Cofibred ({X.space.pt} : Set X.space.right) := by
  obtain ⟨F, Y, -, hY, rfl⟩ := h
  exact hY.cofibred_pt

/-- Stably equivalent Khovanov spectra of the two models have isomorphic reduced cohomology. -/
theorem IsFlowSpectrum.nonempty_reducedCohomology_linearEquiv (h : IsFlowSpectrum D o J X)
    (h' : IsSpectrum D o J X') (hX : X.StablyEquivalent X') (R A : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] (i : ℤ) :
    Nonempty (X.reducedCohomology R A i ≃ₗ[R] X'.reducedCohomology R A i) :=
  nonempty_reducedCohomology_linearEquiv_of_cofibred R A h.cofibred_pt h'.cofibred_pt hX i

end StatementNotions
