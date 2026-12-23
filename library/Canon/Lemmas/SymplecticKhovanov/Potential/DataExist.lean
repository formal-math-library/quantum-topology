/-
Data for the symplectic Khovanov cohomology of a potential exist.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.BraidLoops
import Canon.Lemmas.SymplecticKhovanov.Potential.FloerDataExists
import Canon.Lemmas.SymplecticKhovanov.Potential.GradedTransport
import Canon.Lemmas.SymplecticKhovanov.Potential.MatchingExists
import Canon.Lemmas.SymplecticKhovanov.Potential.Nested
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Data

/-!
# Data for the symplectic Khovanov cohomology exist, for a potential

For every braid and all increasing real points with sum zero there are data that define the
symplectic Khovanov cohomology of the closure for the form of a potential.

## Main result

* `KahlerPotential.exists_invariantData`
-/

open Braid Function FurtherTheory.SymplecticKhovanov Set SeidelSmith SymplecticKhovanov

namespace KahlerPotential

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- **Data exist over all increasing real points.** -/
theorem exists_invariantData (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ) {t : Fin (2 * n) → ℝ}
    (ht : StrictMono t) (h0 : ∑ k, t k = 0) (β : BraidGroup n) :
    ∃ D : KahlerPotential.InvariantData φ n β, D.points = t := by
  have hμ : Injective fun k => (t k : ℂ) := Complex.ofReal_injective.comp ht.injective
  obtain ⟨L, hL, hLp⟩ := hφ.exists_isNestedMatchingLagrangian ht
  obtain ⟨γ, hγ⟩ := exists_isBraidLoop ht h0 (addTrivialStrands n β)
  obtain ⟨hγs, hγ0, hγ1, hγc⟩ := hγ.1
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s) := fun s hs => (hγc s hs).1
  obtain ⟨a, ha⟩ := exists_isGrading_of_isPotentialPath hφ hn hμ hLp
    (isSpherePower_of_isNested hφ hL)
  obtain ⟨c, σ, U, hU, hc⟩ := hφ.exists_isRescaledTransport_fibre hn hγs hi hLp.isCompact
  have hLγ := hLp
  rw [← hγ0] at hLγ
  obtain ⟨Θ, a', hΘ, hΘ0, hΘp, haΘ, ha', hL'⟩ :=
    exists_transportedGrading hφ hn hγs hi hU hc hLγ ha
  rw [fibre_eq_of_range_eq hμ (hi 1 (right_mem_Icc.2 zero_le_one)) hγ1] at hL'
  obtain ⟨F⟩ := nonempty_floerData hn hφ hμ
    (isCompactExactLagrangian_of_isPotentialPath hφ hn hμ hLp) ha
    (isCompactExactLagrangian_of_isPotentialPath hφ hn hμ hL') ha'
  exact ⟨{
    points := t
    strictMono := ht
    sum_eq_zero := h0
    lagrangian := L
    isNestedMatchingLagrangian := hL
    grading := a
    isGrading := ha
    loop := γ
    isBraidLoop := hγ
    level := c
    rescaling := σ
    transport := U
    isRescaledTransport := hU
    le_level := hc
    transportedGrading := Θ
    continuousOn_transportedGrading := hΘ
    transportedGrading_zero := hΘ0
    hasSquaredPhase := hΘp
    imageGrading := a'
    imageGrading_eq := haΘ
    floer := F }, rfl⟩

end KahlerPotential
