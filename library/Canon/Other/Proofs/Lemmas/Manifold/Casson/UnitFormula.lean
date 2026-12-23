import Canon.Other.Proofs.Lemmas.Manifold.Casson.CoreSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# Casson's axioms from surgeries with coefficient `1`

The surgery with coefficient `1 / (k + 1)` is the surgery with coefficient `1` on the core of the
one with coefficient `1 / k`, and that core has the Alexander polynomial of the knot. So the
formula for coefficient `1` gives it for every coefficient `1 / n`.

## Main results

* `Canon.isCassonInvariant_of_surgery_one`
-/

noncomputable section

open Topology
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- A function which is `0` on the sphere, is invariant, and changes under surgery with
coefficient `1` by half the second derivative of the Alexander polynomial has Casson's axioms. -/
theorem isCassonInvariant_of_surgery_one {lam : OrientedHomologySphere → ℤ}
    (hs : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (Δ : ℤ[T;T⁻¹]),
      IsReciprocalSurgery M.orientation N.orientation K 1 →
      IsNormalizedAlexanderPolynomialIn M.carrier K Δ →
        2 * (lam N - lam M) = secondDerivAtOne Δ)
    (h0 : ∀ M : OrientedHomologySphere,
      Nonempty (M.carrier ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ SphereThree) → lam M = 0)
    (hi : ∀ (M N : OrientedHomologySphere) (f : M.carrier ≃ₜ N.carrier),
      IsTopologicallyOrientationPreserving M.orientation N.orientation f → lam M = lam N) :
    IsCassonInvariant lam := by
  refine ⟨fun M N K n Δ hN hΔ => ?_, h0, hi⟩
  obtain ⟨τ, σ, ψ, hg⟩ := hN
  have step : ∀ {k l : ℤ} {P Q : OrientedHomologySphere} {σ σ'} {ψ ψ'}, l = k + 1 →
      IsReciprocalGluing M.orientation P.orientation K k τ σ ψ →
      IsReciprocalGluing M.orientation Q.orientation K l τ σ' ψ' →
        2 * (lam Q - lam P) = secondDerivAtOne Δ := fun {k l P Q σ σ' ψ ψ'} hl hP hQ =>
    hs P Q _ Δ (by simpa [hl] using hP.isReciprocalSurgery_core hQ)
      (hP.isNormalizedAlexanderPolynomialIn_core hΔ)
  unfold IsSurgeryChange
  suffices ∀ (k : ℤ) (P : OrientedHomologySphere) σ ψ,
      IsReciprocalGluing M.orientation P.orientation K k τ σ ψ →
        2 * (lam P - lam M) = k * secondDerivAtOne Δ from this n N σ ψ hg
  intro k
  induction k using Int.induction_on with
  | zero =>
    intro P σ ψ hP
    obtain ⟨Q, σ', ψ', hQ⟩ := M.exists_isReciprocalGluing hg.tube 1
    have e₁ := step (by norm_num) hP hQ
    have e₂ := hs M Q K Δ ⟨τ, σ', ψ', hQ⟩ hΔ
    linarith
  | succ i ih =>
    intro P σ ψ hP
    obtain ⟨Q, σ', ψ', hQ⟩ := M.exists_isReciprocalGluing hg.tube i
    have e := step rfl hQ hP
    have := ih Q σ' ψ' hQ
    linarith
  | pred i ih =>
    intro P σ ψ hP
    obtain ⟨Q, σ', ψ', hQ⟩ := M.exists_isReciprocalGluing hg.tube (-(i : ℤ))
    have e := step (by ring) hP hQ
    have := ih Q σ' ψ' hQ
    linarith

end Canon

end
