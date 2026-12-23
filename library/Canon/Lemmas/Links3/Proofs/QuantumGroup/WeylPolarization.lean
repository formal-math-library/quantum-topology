import Canon.Lemmas.Links3.Proofs.QuantumGroup.PolarAdjoint
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeylVector
import Canon.Published3.QuantumGroup.WeylForm

/-!
# The polarization of a Weyl module

The proofs have a bilinear form on every Weyl module at a complex value of the parameter, which on
integral vectors is the value of the polarization of the simple module over `ℚ(q)`.  It is the
official polarization.  Every Cartan datum of these proofs is `QuantumGroup.CartanDatum.toOther C`
for exactly one official Cartan datum `C` (`Published3.Links.RootDatum.cartanDatumEquiv`).

## Main results

* `Published3.Links.WeylPolarization.exists_equiv`: the isomorphism of the Weyl modules carries the
  official polarization to the one of the proofs.
-/

namespace Published3.Links.WeylPolarization

open _root_.QuantumGroup
open Canon (LusztigSpecialisation lusztigForm)
open Canon.LusztigSpecialisation (WeylModule weylPolarisation)

variable {I : Type} (D : Canon.CartanDatum I) (ζ : ℂˣ) (n : I → ℕ)

/-- The polarization of the proofs takes the value one at the highest weight vector. -/
theorem weylPolarisation_weylVector :
    weylPolarisation D ζ n (LusztigSpecialisation.weylVector D ζ n)
      (LusztigSpecialisation.weylVector D ζ n) = 1 := by
  have h := LusztigSpecialisation.weylPolarisation_ofForm_smul (D := D) (ζ := ζ) n 1 1
  have h1 : LusztigSpecialisation.vacuumLaurent (D := D) n 1 = 1 :=
    Canon.rationalLaurentHom_injective <| by
      rw [LusztigSpecialisation.rationalLaurentHom_vacuumLaurent]
      simp [lusztigForm.vacuum_apply]
  rwa [map_one, one_smul, lusztigForm.contra_one, one_mul, h1, map_one] at h

/-- The antiautomorphism of the proofs is adjoint for their polarization. -/
theorem weylPolarisation_smul (u : LusztigSpecialisation D ζ) (a b : WeylModule D ζ n) :
    weylPolarisation D ζ n (u • a) b =
      weylPolarisation D ζ n a (LusztigSpecialisation.contra D ζ u • b) := by
  obtain ⟨a, rfl⟩ := WeylModule.mk_surjective a
  obtain ⟨b, rfl⟩ := WeylModule.mk_surjective b
  rw [← map_smul, ← map_smul, LusztigSpecialisation.weylPolarisation_mk,
    LusztigSpecialisation.weylPolarisation_mk, smul_eq_mul, smul_eq_mul,
    LusztigSpecialisation.contra_mul, mul_assoc]

/-- **The polarizations agree.** A linear bijection of the official Weyl module of highest weight
`n` with the one of the proofs, which carries the highest weight vector to the highest weight vector
and the action to the action, carries the official polarization to the one of the proofs. -/
theorem exists_equiv (C : CartanDatum I) :
    ∃ e : Tilting.WeylModule C ℂ ζ (fun i => (n i : ℤ)) ≃ₗ[ℂ] WeylModule C.toOther ζ n,
      e (weylVector C ℂ ζ fun i => (n i : ℤ)) = LusztigSpecialisation.weylVector C.toOther ζ n ∧
      (∀ u w, e (u • w) = RestrictedUq.otherEquiv C ℂ ζ u • e w) ∧
      ∀ a b, weylPolarisation C.toOther ζ n (e a) (e b) =
        QuantumGroup.weylPolarization C ℂ ζ (fun i => (n i : ℤ)) a b := by
  obtain ⟨e, ⟨he, hu⟩, -⟩ := existsUnique_weylModule_equiv C ζ n
  have h := (ContravariantForm.existsUnique_weylPolarization C (fun i => (n i : ℤ)) ℂ
    ζ).choose_spec.2 ((weylPolarisation C.toOther ζ n).compl₁₂ e.toLinearMap e.toLinearMap)
      ⟨?_, fun u a b => ?_⟩
  · exact ⟨e, he, hu, LinearMap.congr_fun₂ h⟩
  · exact (congrArg₂ (fun x y => weylPolarisation C.toOther ζ n x y) he he).trans
      (weylPolarisation_weylVector C.toOther ζ n)
  · change weylPolarisation C.toOther ζ n (e (u • a)) (e b) = weylPolarisation C.toOther ζ n (e a)
      (e (QuantumGroup.specialisedPolarAdjoint _ ℂ ζ u • b))
    rw [hu, hu, weylPolarisation_smul, PolarAdjoint.otherEquiv_specialisedPolarAdjoint]

end Published3.Links.WeylPolarization
