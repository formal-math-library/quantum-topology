/-
The map from the quantum group at a transcendental parameter to its form with divided powers.
-/
import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.ToGeneric
import Canon.Published3.QuantumGroup.ToRestricted

/-!
# From generators and relations to divided powers

At a transcendental parameter `ζ` the proofs map the quantum group of the root lattice, given by
generators and relations over a field of characteristic zero, to the specialisation of Lusztig's
form at `ζ`.  Both algebras are isomorphic to the official versions, and under these isomorphisms
the map is the official one.

## Main results

* `Published3.Links.ToRestricted.pow_ne_inv`: the official map is defined at a transcendental
  parameter.
* `Published3.Links.ToRestricted.otherEquiv_toRestrictedUq`: the two maps correspond.
-/

open QuantumGroup

namespace Published3.Links.ToRestricted

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

/-- A power `ζ ^ d` of a transcendental parameter with `d > 0` is not its own inverse. -/
theorem pow_ne_inv (hζ : Function.Injective (Canon.evalLaurent ζ)) {d : ℕ} (hd : 0 < d) :
    ζ ^ d ≠ (ζ ^ d)⁻¹ := by
  intro h
  have h1 : Canon.evalLaurent ζ (LaurentPolynomial.T d) =
      Canon.evalLaurent ζ (LaurentPolynomial.T (-d)) := by
    rw [Canon.evalLaurent_T, Canon.evalLaurent_T, zpow_neg, zpow_natCast, ← h]
  have h2 : (d : ℤ) = -d := AddMonoidAlgebra.single_left_injective one_ne_zero (hζ h1)
  omega

variable {I : Type} (C : CartanDatum I)

/-- **From generators and relations to divided powers.** At a transcendental parameter the map of
the proofs from the quantum group of the root lattice to the form with divided powers is the
official one. -/
theorem otherEquiv_toRestrictedUq (hζ : Function.Injective (Canon.evalLaurent ζ))
    (x : Uq k ζ (RootDatum.rootLattice C)) :
    RestrictedUq.otherEquiv C k ζ (toRestrictedUq (RootDatum.rootLattice C) k ζ
        (fun i => pow_ne_inv hζ (C.d_pos i)) x) =
      Canon.LusztigSpecialisation.fieldHom C.toOther hζ (Uq.otherEquiv C ζ x) := by
  refine AlgHom.congr_fun (φ₁ := (RestrictedUq.otherEquiv C k ζ).toAlgHom.comp
    (toRestrictedUq (RootDatum.rootLattice C) k ζ fun i => pow_ne_inv hζ (C.d_pos i)))
    (φ₂ := (Canon.LusztigSpecialisation.fieldHom C.toOther hζ).comp
      (Uq.otherEquiv C ζ).toAlgHom) (Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_) x
  · change RestrictedUq.otherEquiv C k ζ (RestrictedUq.ofUq _ k ζ _ (Uq.E k ζ _ i)) =
      Canon.LusztigSpecialisation.fieldHom C.toOther hζ (Uq.otherEquiv C ζ (Uq.E k ζ _ i))
    rw [RestrictedUq.ofUq_E, RestrictedUq.otherEquiv_E, Uq.otherEquiv_E,
      Canon.LusztigSpecialisation.fieldHom_E, ← Canon.LusztigSpecialisation.genericHom_coe hζ]
    congr 1
    simp [Canon.lusztigForm.dividedE, Canon.QuantumGroup.dividedE, Canon.qFactorial, Canon.qInt,
      Canon.qNat]
  · change RestrictedUq.otherEquiv C k ζ (RestrictedUq.ofUq _ k ζ _ (Uq.F k ζ _ i)) =
      Canon.LusztigSpecialisation.fieldHom C.toOther hζ (Uq.otherEquiv C ζ (Uq.F k ζ _ i))
    rw [RestrictedUq.ofUq_F, RestrictedUq.otherEquiv_F, Uq.otherEquiv_F,
      Canon.LusztigSpecialisation.fieldHom_F, ← Canon.LusztigSpecialisation.genericHom_coe hζ]
    congr 1
    simp [Canon.lusztigForm.dividedF, Canon.QuantumGroup.dividedF, Canon.qFactorial, Canon.qInt,
      Canon.qNat]
  · change RestrictedUq.otherEquiv C k ζ (RestrictedUq.ofUq _ k ζ _ (Uq.K k ζ _ μ)) =
      Canon.LusztigSpecialisation.fieldHom C.toOther hζ (Uq.otherEquiv C ζ (Uq.K k ζ _ μ))
    rw [RestrictedUq.ofUq_K, RestrictedUq.otherEquiv_K, Uq.otherEquiv_K,
      Canon.LusztigSpecialisation.fieldHom_K, ← Canon.LusztigSpecialisation.genericHom_coe hζ]
    rfl

end Published3.Links.ToRestricted
