import Canon.Other.Proofs.Lemmas.Manifold.Casson.FirstCoefficient
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedSmallOrders

/-!
# The Casson invariant reduces to the Rokhlin invariant

The coefficients `c₁`, `c₂` of the unified invariant have `c₁ = 6 lam`, `c₁ ≡ 2 c₂` modulo four
and `c₂ ≡ μ` modulo two, so `lam ≡ μ` modulo two.

## Main results

* `Canon.IsCassonInvariant.intCast_eq_rokhlin`
-/

noncomputable section

open scoped Manifold

namespace Canon

/-- The Casson invariant modulo two is the Rokhlin invariant.

Route: the values `1` at `-1` and `(-1) ^ μ` at `√-1` of the unified invariant, whose coefficient
of `q - 1` is six times the Casson invariant. Departure from Casson's proof: no representation
spaces and no count of surgeries on links in them are used. -/
theorem IsCassonInvariant.intCast_eq_rokhlin {lam : OrientedHomologySphere → ℤ}
    (hlam : IsCassonInvariant lam) {M : OrientedHomologySphere} {μ : ZMod 2}
    (hμ : IsRokhlinInvariant M.orientation μ) : (lam M : ZMod 2) = μ := by
  have := M.isIntegralHomologySphere.connectedSpace
  obtain ⟨J, hJ⟩ := ClosedOrientedManifold.exists_isUnifiedWRTInvariant_of_singleValued
    M.toClosedOrientedManifold M.isIntegralHomologySphere
    M.toClosedOrientedManifold.exists_isPresentedBy fun _ _ _ _ hx hy => hx.unique hy
  have h1 := hlam.coeff_one_taylorOne hJ
  obtain ⟨d, hd⟩ := hJ.four_dvd_coeff_sub
  rw [← hJ.coeff_two_eq_rokhlin hμ, ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  omega

end Canon

end
