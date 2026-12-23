/-
The homomorphism from the fundamental group of real projective three-space to the group of signs.
-/
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# The sign of a loop in real projective three-space

The unit quaternions cover real projective three-space `S³ / {1, -1}` twice.  A loop of
projective space lifts to a path of unit quaternions, which is closed or ends at the point
opposite to its starting point.  This gives a homomorphism from the fundamental group to
`{1, -1}`, with value `-1` on the loops whose lifts are not closed.

## Main result

* `Manifold3.SphereQuotient.exists_monoidHom_signSubgroup`: there is a homomorphism from the
  fundamental group of `SphereQuotient Quaternion.signSubgroup` to `ℤˣ` with value `-1` on every
  element representing a free loop that is covered by a path from a point to its opposite.
-/

open Metric
open scoped Quaternion

namespace Manifold3

namespace SphereQuotient

/-- A path of unit quaternions that covers the loop around a circle map of real projective
three-space which is homotopic to a constant map is closed: homotopic paths have lifts with the
same end point, and the lift of a constant path is constant. -/
theorem apply_one_eq_apply_zero_of_nullhomotopic
    {γ : C(Circle, SphereQuotient Quaternion.signSubgroup)} (hγ : γ.Nullhomotopic)
    (c : C(unitInterval, sphere (0 : ℍ[ℝ]) 1))
    (hc : ∀ t : unitInterval,
      mk Quaternion.signSubgroup (c t) = γ (Circle.exp (2 * Real.pi * t))) :
    c 1 = c 0 := by
  have cov := isCoveringMap_mk Quaternion.signSubgroup
  have hhom : (FundamentalGroup.circleLoop γ).Homotopic (Path.refl (γ 1)) :=
    (FundamentalGroup.circleLoop_homotopic_refl_iff γ).2 hγ
  have h₀ : (FundamentalGroup.circleLoop γ).toContinuousMap 0 =
      mk Quaternion.signSubgroup (c 0) := by
    rw [hc 0]
    rfl
  have h₁ : (Path.refl (γ 1)).toContinuousMap 0 = mk Quaternion.signSubgroup (c 0) := by
    rw [hc 0]
    show γ 1 = γ (Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ)))
    rw [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  have e₀ : c = cov.liftPath (FundamentalGroup.circleLoop γ).toContinuousMap (c 0) h₀ :=
    (cov.eq_liftPath_iff' h₀).2 ⟨funext hc, rfl⟩
  have e₁ : ContinuousMap.const unitInterval (c 0) =
      cov.liftPath (Path.refl (γ 1)).toContinuousMap (c 0) h₁ :=
    (cov.eq_liftPath_iff' h₁).2 ⟨funext fun t => h₁.symm, rfl⟩
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hhom (c 0) h₀ h₁
  rw [← e₀, ← e₁] at key
  exact key

/-- There is a homomorphism from the fundamental group of real projective three-space to
`{1, -1}` that takes the value `-1` on every element representing a free loop `γ` covered by
a path `c` of unit quaternions that ends at the point opposite to its starting point. -/
theorem exists_monoidHom_signSubgroup (P : SphereQuotient Quaternion.signSubgroup) :
    ∃ ξ : FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P →* ℤˣ,
      ∀ (g : FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)
        (γ : C(Circle, SphereQuotient Quaternion.signSubgroup))
        (c : C(unitInterval, sphere (0 : ℍ[ℝ]) 1)),
        FundamentalGroup.RepresentsLoop g γ →
        (∀ t : unitInterval,
          mk Quaternion.signSubgroup (c t) = γ (Circle.exp (2 * Real.pi * t))) →
        c 1 = -c 0 → ξ g = -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  let ψ : FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P ≃* ℤˣ :=
    mulEquivOfPrimeCardEq (card_fundamentalGroup_signSubgroup P) hcard
  refine ⟨ψ.toMonoidHom, fun g γ c hg hc h1 => ?_⟩
  have hne : g ≠ 1 := by
    intro hg1
    have h0 := apply_one_eq_apply_zero_of_nullhomotopic (hg.eq_one_iff_nullhomotopic.1 hg1) c hc
    rw [h1] at h0
    exact ne_neg_of_mem_unit_sphere ℝ (c 0) h0.symm
  have hψ : ψ g ≠ 1 := fun h => hne ((MulEquiv.map_eq_one_iff ψ).1 h)
  exact (Int.units_eq_one_or (ψ g)).resolve_left hψ

end SphereQuotient

end Manifold3
