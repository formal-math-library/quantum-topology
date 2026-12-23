import Canon.Other.Proofs.Lemmas.Manifold.Casson.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Casson.GenericPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.KnotSwitch
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairExists
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairUnknot
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SphereUnified
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SwitchStep
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued

/-!
# The Casson invariant from the first Ohtsuki coefficient

By Kirby's theorem every homology sphere has a unified invariant. Its coefficient of `q - 1`
is `0` on the sphere and changes by three times the second derivative at one of the normalised
Alexander polynomial under surgery with coefficient `1` on a knot, so a sixth of it is the Casson
invariant.

## Main results

* `Canon.exists_unifiedSurgeryFormula`
* `Canon.existsUnique_isCassonInvariant`
* `Canon.IsCassonInvariant.coeff_one_taylorOne`
-/

noncomputable section

open scoped Manifold LaurentPolynomial

namespace Canon

open OrientedHomologySphere (sphere)

/-- The coefficient of `q - 1` of the unified invariant is unchanged by oriented homeomorphisms,
`0` on the sphere, and has the surgery formula with the factor three. -/
theorem exists_unifiedSurgeryFormula :
    ∃ c : OrientedHomologySphere → ℤ,
      (∀ M N : OrientedHomologySphere,
        AreOrientedHomeomorphic M.orientation N.orientation → c M = c N) ∧ c sphere = 0 ∧
      (∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (Δ : ℤ[T;T⁻¹]),
        IsReciprocalSurgery M.orientation N.orientation K 1 →
          IsNormalizedAlexanderPolynomialIn M.carrier K Δ → c N - c M = 3 * secondDerivAtOne Δ) ∧
      ∀ (M : OrientedHomologySphere) (J : HabiroRing ℤ),
        M.toClosedOrientedManifold.IsUnifiedWRTInvariant M.isIntegralHomologySphere J →
          c M = PowerSeries.coeff 1 (HabiroRing.taylorOne J) := by
  obtain ⟨J, hJi, hJ⟩ := ClosedOrientedManifold.exists_unifiedWRTInvariant_of_singleValued
    (fun M hM => have := hM.connectedSpace; M.exists_isPresentedBy)
    fun _ _ _ _ _ _ hx hy => hx.unique hy
  let c : OrientedHomologySphere → ℤ := fun M =>
    PowerSeries.coeff 1 (HabiroRing.taylorOne (J M.toClosedOrientedManifold))
  have hi : ∀ M N : OrientedHomologySphere,
      AreOrientedHomeomorphic M.orientation N.orientation → c M = c N := fun M N h => by
    simp only [c, hJi M.toClosedOrientedManifold N.toClosedOrientedManifold
      M.isIntegralHomologySphere h]
  have hint : ∀ M : OrientedHomologySphere, ClosedOrientedManifold.InterpolatesAtRootsOfUnity
      (J M.toClosedOrientedManifold) M.toClosedOrientedManifold.IsWRTInvariant :=
    fun M => hJ M.toClosedOrientedManifold M.isIntegralHomologySphere
  refine ⟨c, hi, by simp [c, OrientedHomologySphere.eq_one_of_interpolates_sphere (hint sphere)],
    fun M N K Δ hR hΔ => surgeryFormula_of_pairs hi
      (fun M K τ hτ => hτ.1.exists_isPairPresentation) (fun M N K L k₀ f Δ h hN hΔ => ?_) hR hΔ,
    fun M J' hJ' => by
      simp only [c, (show M.toClosedOrientedManifold.IsUnifiedWRTInvariant
        M.isIntegralHomologySphere (J M.toClosedOrientedManifold) from hint M).eq hJ']⟩
  have key : SatisfiesSurgeryFormula c 6 M K L k₀ f := by
    refine IsPairPresentation.satisfiesSurgeryFormula (fun _ _ _ _ _ h => h.exists_generic)
      (fun _ _ _ _ _ _ h => h.exists_blowDown_presentsUnitSurgeries)
      (fun _ _ _ _ _ h => h.satisfiesSurgeryFormula_of_isUnknot hi 6)
      (fun M₁ M₂ K₁ K₂ L₁ L₂ he D x V₁ V₂ k f hx hone hfree hstr h₁ h₂ hS => ?_) h
    refine h₁.satisfiesSurgeryFormula_of_switch he V₁ V₂ h₂ hfree hx hone hstr
      (fun N₁ N₂ κ κ₂ v₀ n hκ hκ₂ hv₀ hxk hloop hnN hN₁ hN₂ => ?_)
      (fun N₁ N₂ Δ₁ Δ₂ hnum hN₁ hN₂ hΔ₁ hΔ₂ => ?_) hS
    · have e : κ.symm k = D.componentAt v₀ := by
        rw [Equiv.symm_apply_eq, hκ]; exact hv₀.symm
      rw [← e, ← h₁.coeff_one_sub_switch hN₁ (hint M₁) (hint N₁) he h₂ hN₂ (hint M₂) (hint N₂)
        V₁ V₂ hκ hκ₂ hstr hx hxk hloop hnN]
    · obtain ⟨κ, hκ⟩ := V₁.exists_componentEquiv
      obtain ⟨κ₂, hκ₂⟩ := V₂.exists_componentEquiv
      have hc := h₁.coeff_one_sub_switch_self hN₁ (hint M₁) (hint N₁) he h₂ hN₂ (hint M₂)
        (hint N₂) V₁ V₂ hκ hκ₂ hstr hnum
      have : Subsingleton (Fin L₁.numComponents) := by rw [hnum]; infer_instance
      have : Subsingleton D.Component := κ.subsingleton
      rw [h₁.secondDerivAtOne_sub_switchCrossing_of_knot h₂ hnum (he.trans hnum) V₁ V₂
          (cl := D.stateComponent) (fun _ _ => Subsingleton.elim _ _) hΔ₁ hΔ₂,
        Subsingleton.elim (D.stateComponent (x, false)) (D.componentAt (x, true)), ← mul_assoc,
        ← hc]
  linarith [key N Δ hN hΔ]

/-- Exactly one function has Casson's axioms. -/
theorem existsUnique_isCassonInvariant :
    ∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam :=
  have ⟨_, hi, h0, hs, _⟩ := exists_unifiedSurgeryFormula
  existsUnique_isCassonInvariant_of_surgeryFormula hi h0 hs

/-- The coefficient of `q - 1` of the unified invariant is six times the Casson invariant. -/
theorem IsCassonInvariant.coeff_one_taylorOne {lam : OrientedHomologySphere → ℤ}
    (hlam : IsCassonInvariant lam) {M : OrientedHomologySphere} {J : HabiroRing ℤ}
    (hJ : M.toClosedOrientedManifold.IsUnifiedWRTInvariant M.isIntegralHomologySphere J) :
    PowerSeries.coeff 1 (HabiroRing.taylorOne J) = 6 * lam M := by
  obtain ⟨c, hi, h0, hs, hc⟩ := exists_unifiedSurgeryFormula
  rw [six_mul_eq_of_surgeryFormula hi h0 hs hlam, hc M J hJ]

end Canon

end
