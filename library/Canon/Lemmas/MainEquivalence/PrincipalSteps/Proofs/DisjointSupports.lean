import Canon.Lemmas.MainEquivalence.Contraction.Proofs.TorsionCrystals
import Canon.Lemmas.MainEquivalence.Punctured.ExactUnits
import Canon.Lemmas.MainEquivalence.Punctured.OpenRestriction
import Canon.Lemmas.MainEquivalence.Reducible.EtaleAdjunction

/-!
# Complexes with disjoint supports

Two functions on a smooth affine scheme without common zero act locally nilpotently on two complexes
of modules over the differential operators.  Then there are no maps from one complex to the other.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_powerTorsion`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedCategory DerivedGeometry
open DerivedGeometry.SmoothCrystals (functionsModule)
open SatakeTheory.CoarseFunctor.Joint (isZero_inverseImage)

/-- A function is invertible on modules on which a coprime one is locally nilpotent. -/
theorem IsCoprime.bijective_pow_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {g r : R} (h : IsCoprime g r) (hM : ∀ x : M, ∃ c : ℕ, g ^ c • x = 0) (m : ℕ) :
    Function.Bijective fun x : M => r ^ m • x := by
  have key (x : M) : ∃ b : R, b • r ^ m • x = x := by
    obtain ⟨c, hc⟩ := hM x
    obtain ⟨a, b, hab⟩ := h.pow (m := c) (n := m)
    refine ⟨b, ?_⟩
    rw [smul_smul, eq_sub_of_add_eq' hab, sub_smul, mul_smul, hc, smul_zero, sub_zero, one_smul]
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨b, hb⟩ := key (x - y)
    rw [smul_sub, sub_eq_zero.2 hxy, smul_zero] at hb
    exact sub_eq_zero.1 hb.symm
  · obtain ⟨b, hb⟩ := key x
    exact ⟨b • x, (smul_comm _ _ x).trans hb⟩

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule preservesFiniteLimits_inverseImage
  preservesFiniteColimits_inverseImage preservesFiniteLimits_etaleImage formallyEtale_away

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Complexes with disjoint supports** have no maps. -/
theorem eq_zero_of_powerTorsion {g r : R} (h : IsCoprime g r)
    {P Q : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hP : powerTorsion (mulOperator r : differentialOperators k R) P)
    (hQ : powerTorsion (mulOperator g : differentialOperators k R) Q) (φ : P ⟶ Q) : φ = 0 := by
  have : IsIso ((awayAdjunction r).unit.app Q) := by
    refine Adjunction.isIso_unit_mapDerived_app _ fun n =>
      isIso_inverseImageAdjunction_unit_app (Submonoid.powers r) ?_
    rintro _ ⟨m, rfl⟩
    refine h.bijective_pow_smul (fun x => ?_) m
    obtain ⟨c, hc⟩ := powerTorsion_iff.1 hQ n x
    exact ⟨c, Eq.trans (by rw [← map_pow]; rfl) hc⟩
  have hP' : IsZero ((restrictAway r).obj P) :=
    (isZero_restrictAway_iff r P).2 fun n => isZero_inverseImage r (powerTorsion_iff.1 hP n)
  exact (cancel_mono ((awayAdjunction r).unit.app Q)).1
    (((awayAdjunction r).unit.naturality φ).trans ((congrArg (· ≫ _)
      (((extendAway r).map_isZero hP').eq_zero_of_tgt _)).trans (zero_comp.trans zero_comp.symm)))

end SatakeTheory.MainEquivalence

end
