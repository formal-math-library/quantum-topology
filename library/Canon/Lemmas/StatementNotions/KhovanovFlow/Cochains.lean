/-
The reduced cohomology of the realisations of a flow category and the cochains of its diagram.
-/
import Canon.Lemmas.Burnside.RealizationCellular
import Canon.Lemmas.Burnside.RealizationEdgeConnecting
import Canon.Lemmas.Burnside.RealizationVanishing
import Canon.Lemmas.StatementNotions.KhovanovFlow.Values

/-!
# Reduced cohomology of the realisations of a flow category

## Main result

* `StatementNotions.IsFlowRealization.nonempty_linearEquiv_cochain`: the reduced cohomology of a
  realisation of the flow category of a diagram is the cohomology of the cochains of the diagram.
-/

open CategoryTheory Topology
open Burnside hiding Cube
open Burnside (Cube)

namespace StatementNotions

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}

/-- The reduced cohomology of a realisation of the flow category of a diagram is zero in negative
degrees, and in degree `m` it is the cohomology of the cochains of the diagram. -/
theorem IsFlowRealization.nonempty_linearEquiv_cochain (S : Type) [CommRing S]
    {X : FormalSuspension.{0}} (h : IsFlowRealization F X) (sg : (Fin n → Bool) → Fin n → ℤ)
    (h₁ : ∀ s c, sg s c * sg s c = 1)
    (h₂ : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (Function.update s c true) c' = -(sg s c' * sg (Function.update s c' true) c)) :
    (∀ i < 0, Subsingleton (X.reducedCohomology S S i)) ∧
      ∀ m : ℕ, Nonempty (X.reducedCohomology S S m ≃ₗ[S]
        (LinearMap.ker (CubeCochain.differential F S S sg m) ⧸
          (FilteredCohomology.coboundaries (CubeCochain.differential F S S sg) m).comap
            (LinearMap.ker (CubeCochain.differential F S S sg m)).subtype)) := by
  obtain ⟨R⟩ := nonempty_spatialRefinement (chainLengthLE_cube n) F n le_rfl
  have e := h.nonempty_reducedCohomology_linearEquiv R S S
  obtain ⟨τ, hτ⟩ := R.exists_vertexEquiv S S sg h₁ h₂
  obtain ⟨hlow, hcoh⟩ := R.cohomology_realization_of_vertexEquiv S S sg τ hτ
    (R.subsingleton_restrictCohomology_singleton S S)
  refine ⟨fun i hi => ?_, fun m => ?_⟩
  · obtain ⟨e⟩ := e i
    refine e.toEquiv.subsingleton_congr.2 ?_
    rcases lt_or_ge i (-n : ℤ) with h3 | h3
    · exact FormalSuspension.subsingleton_reducedCohomology S S R.realization h3
    · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (neg_le_iff_add_nonneg.1 h3)
      have := hlow q (by omega)
      exact (FormalSuspension.reducedCohomologyEquiv S S R.realization
        (k := q) (i := i) (by change (q : ℤ) + -(n : ℤ) = i; omega)).toEquiv.subsingleton
  · obtain ⟨e⟩ := e m
    obtain ⟨e'⟩ := hcoh m
    exact ⟨(e.trans (FormalSuspension.reducedCohomologyEquiv S S R.realization
      (k := n + m) (by change ((n + m : ℕ) : ℤ) + -(n : ℤ) = m; push_cast; ring))).trans e'⟩

end StatementNotions
