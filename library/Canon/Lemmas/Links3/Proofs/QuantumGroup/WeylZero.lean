import Canon.Lemmas.Links3.Proofs.QuantumGroup.RankOneWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.ClebschGordan
import Canon.Published3.QuantumGroup.WeylZero

/-!
# The Weyl module of highest weight zero of quantum `sl₂`

`Canon.LusztigSpecialisation.rankOneWeylZeroIso` is the isomorphism from the Weyl module of quantum
`sl₂` of highest weight `0` to the trivial module.  The isomorphism of Weyl modules carries the
official one, `Published3.weylZeroEquiv`, to it.

## Main result

* `Published3.Links.WeylZero.existsUnique_weylZeroEquiv_eq`
-/

noncomputable section

open Canon.LusztigSpecialisation QuantumGroup

namespace Published3.Links.WeylZero

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ)

/-- **The isomorphisms with the trivial module agree.**  There is exactly one linear bijection from
the official Weyl module of highest weight `0` onto that of the proofs after which the isomorphism
of the proofs is the official one, and it respects the action of the quantum group. -/
theorem existsUnique_weylZeroEquiv_eq :
    ∃! e : Tilting.WeylModule (CartanDatum.typeA 1) k ζ 0 ≃ₗ[k] rankOneWeyl ζ 0,
      (∀ w, moduleMap (rankOneWeylZeroIso ζ).hom (e w) =
        weylZeroEquiv (CartanDatum.typeA 1) k ζ w) ∧
      ∀ u w, e (u • w) =
        (rankOneWeyl ζ 0).action (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) (e w) := by
  obtain ⟨e, ⟨he, hu⟩, -⟩ := existsUnique_weylModule_equiv_rankOneWeyl ζ 0
  have h1 : moduleMap (rankOneWeylZeroIso ζ).hom (rankOneTop ζ 0) = (1 : k) :=
    (LinearEquiv.symm_apply_eq _).2 (one_smul k (rankOneTop ζ 0)).symm
  have h2 : ∀ w, moduleMap (rankOneWeylZeroIso ζ).hom (e w) =
      weylZeroEquiv (CartanDatum.typeA 1) k ζ w := fun w => by
    have h3 : e w = Tilting.weylZeroEquiv (CartanDatum.typeA 1) k ζ w • rankOneTop ζ 0 := by
      rw [← he, ← map_smul]
      exact congrArg e (Tilting.eq_smul_highestWeightVector (CartanDatum.typeA 1) k ζ w)
    rw [h3]
    refine ((moduleMap (rankOneWeylZeroIso ζ).hom).map_smul_of_tower
      (Tilting.weylZeroEquiv (CartanDatum.typeA 1) k ζ w) (rankOneTop ζ 0)).trans ?_
    rw [h1]
    exact mul_one _
  exact ⟨e, ⟨h2, hu⟩, fun e' he' => LinearEquiv.ext fun w =>
    (weylModuleZeroEquiv (D := Canon.CartanDatum.typeA 1) (ζ := ζ)).injective
      ((he'.1 w).trans (h2 w).symm)⟩

end Published3.Links.WeylZero
