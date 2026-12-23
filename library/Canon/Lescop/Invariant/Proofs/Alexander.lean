/-
Lescop's invariant with positive first Betti number: proof.
-/
import Canon.Bridge.Proofs.Lescop.PositiveBetti
import Canon.Bridge.Proofs.Lescop.WellDefined
import Canon.Lemmas.Alexander.McMullen.UniversalCrossed
import Canon.Lemmas.Casson.GammaUnits
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Canon.Lescop.Invariant.Statements

/-!
# Lescop's invariant and the Alexander polynomial: proof

With positive first Betti number Lescop's invariant is read from the Alexander polynomial, up to
sign when that number is two.
-/

open AlgebraicTopology
open scoped Manifold

namespace Lescop

/-- **With positive first Betti number Lescop's invariant depends only on the Alexander
polynomial**, up to sign when that number is two.

Route: on a presentation whose linking matrix kills a primitive vector the surgery sum is read on
a line from the Alexander polynomial, so the invariant is `|Δ(1)| (Γ(Δ) / 2 - 1 / 12)` at first
Betti number one (`Lescop.eq_gamma_of_finrank_eq_one`), has absolute value `|Δ(1)|` from two on
(`Lescop.abs_eq_abs_augmentation`) and is not negative from three on
(`Lescop.nonneg_of_three_le_finrank`); these numbers are kept by units and by isomorphisms of
first homology modulo torsion.
Departures: the source computes the invariant from Turaev's torsion, by his surgery formula for the
torsion, and Lescop reads it from triple products in the cohomology ring at first Betti number
three; neither the torsion nor the ring is used here.  In their place the value of the Alexander
polynomial at one gives the invariant, up to a sign that is fixed from three on. -/
theorem lescopInvariant_eq_of_cohomologyRing_alexander_proved
    (M N : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (x₀ : M.carrier) (y₀ : N.carrier)
    (hb : 1 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀))
    (g : GradedRingHom (singularCohomologyRing.grading ℤ N.carrier)
      (singularCohomologyRing.grading ℤ M.carrier)) (_hg : g.IsIsomorphism)
    (_hclass : ∀ a, N.IsCohomologyFundamentalClass a →
      ∃ b, M.IsCohomologyFundamentalClass b ∧ g (DirectSum.of _ 3 a) = DirectSum.of _ 3 b)
    (g₁ : singularCohomologyB ℤ N.carrier ℤ 1 →ₗ[ℤ] singularCohomologyB ℤ M.carrier ℤ 1)
    (_hg₁ : ∀ a, g (DirectSum.of _ 1 a) = DirectSum.of _ 1 (g₁ a))
    (h : Manifold3.FreeFirstHomology M.carrier x₀ ≃+ Manifold3.FreeFirstHomology N.carrier y₀)
    (_hdual : Manifold3.IsDualHom g₁ h.toAddMonoidHom)
    (halex : ∃ ΔM ΔN k, Manifold3.IsAlexanderPolynomial x₀ ΔM ∧
      Manifold3.IsAlexanderPolynomial y₀ ΔN ∧
      (AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k (1 : ℤ) * ΔN ∨
        AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k (-1 : ℤ) * ΔN)) :
    ∃ zM zN : ℚ, (∀ w : ℚ, IsLescopInvariant M w ↔ w = zM) ∧
      (∀ w : ℚ, IsLescopInvariant N w ↔ w = zN) ∧
      (Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) ≠ 2 → zM = zN) ∧
      (Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) = 2 → zM = zN ∨ zM = -zN) := by
  obtain ⟨⟨zM, hzM, hM⟩, -⟩ := wellDefined.2.2 M inferInstance
  obtain ⟨⟨zN, hzN, hN⟩, -⟩ := wellDefined.2.2 N inferInstance
  refine ⟨zM, zN, fun w => ⟨hM w, fun e => e ▸ hzM⟩, fun w => ⟨hN w, fun e => e ▸ hzN⟩, ?_⟩
  suffices H : zM = zN ∨
      Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) = 2 ∧ zM = -zN from
    ⟨fun h2 => H.resolve_right fun e => h2 e.1, fun _ => H.imp_right And.right⟩
  have hrank : Module.finrank ℤ (Manifold3.FreeFirstHomology N.carrier y₀) =
      Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀) :=
    h.toIntLinearEquiv.finrank_eq.symm
  obtain ⟨ΔM, ΔN, k, hΔM, hΔN, hunit⟩ := halex
  obtain ⟨c, hc, hΔ⟩ : ∃ c : ℤ, IsUnit c ∧
      AddMonoidAlgebra.mapDomain h ΔM = AddMonoidAlgebra.single k c * ΔN := by
    rcases hunit with e | e
    exacts [⟨1, isUnit_one, e⟩, ⟨-1, isUnit_one.neg, e⟩]
  have haug : |ΔM.coeff.sum fun _ x => (x : ℚ)| = |ΔN.coeff.sum fun _ x => (x : ℚ)| := by
    rw [← AddMonoidAlgebra.coeff_sum_cast_mapDomain h ΔM, hΔ,
      AddMonoidAlgebra.abs_coeff_sum_single_mul k hc]
  rcases Nat.lt_or_ge (Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) 2
    with h1 | h2
  · have hN1 : Module.finrank ℤ (Manifold3.FreeFirstHomology N.carrier y₀) = 1 := by omega
    have : Group.FG (FundamentalGroup N.carrier y₀) :=
      ChartedSpace.fundamentalGroup_fg_of_modelWithCorners (𝓡 3) N.carrier y₀
    obtain ⟨_, _⟩ := Manifold3.free_finite_freeFirstHomology (X := N.carrier) (x₀ := y₀)
    let ψ : Manifold3.FreeFirstHomology N.carrier y₀ ≃+ ℤ :=
      ((Module.finBasisOfFinrankEq ℤ _ hN1).equivFun.trans
        (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toAddEquiv
    left
    rw [eq_gamma_of_finrank_eq_one x₀ hΔM hzM (by omega) (h.trans ψ),
      eq_gamma_of_finrank_eq_one y₀ hΔN hzN hN1 ψ, haug]
    congr 2
    have e : AddMonoidAlgebra.mapDomain (h.trans ψ) ΔM =
        AddMonoidAlgebra.single (ψ k) c * AddMonoidAlgebra.mapDomain ψ ΔN := by
      rw [← AddMonoidAlgebra.mapDomain_single, ← AddMonoidAlgebra.mapDomain_mul, ← hΔ]
      ext
      simp [AddMonoidAlgebra.mapDomain, AddEquiv.coe_trans, Finsupp.mapDomain_comp]
    rw [e, Casson.IsWalkerInvariant.gamma_single_mul _ hc.ne_zero]
  · have hM2 := abs_eq_abs_augmentation x₀ hΔM hzM h2
    have hN2 := abs_eq_abs_augmentation y₀ hΔN hzN (by omega)
    rw [haug, ← hN2] at hM2
    rcases Nat.lt_or_ge (Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) 3 with h3 | h3
    · rcases abs_eq_abs.1 hM2 with e | e
      exacts [Or.inl e, Or.inr ⟨by omega, e⟩]
    · left
      rwa [abs_of_nonneg (nonneg_of_three_le_finrank x₀ hzM h3),
        abs_of_nonneg (nonneg_of_three_le_finrank y₀ hzN (by omega))] at hM2

end Lescop
