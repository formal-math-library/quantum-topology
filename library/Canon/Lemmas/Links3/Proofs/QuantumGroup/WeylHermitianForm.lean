import Canon.Lemmas.Links3.Proofs.QuantumGroup.StarStructure
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeylVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.ContravariantForm
import Canon.Published3.QuantumGroup.WeylForm

/-!
# The hermitian form of a Weyl module

The isomorphism of the Weyl module of the proofs with the official one carries the contravariant
form at a parameter of absolute value one to the official hermitian form.

## Main results

* `Published3.Links.WeylHermitianForm.exists_equiv_weylForm`
-/

open QuantumGroup Published3.QuantumGroup
open scoped ComplexConjugate

namespace Published3.Links.WeylHermitianForm

variable {I : Type} (C : CartanDatum I) {ζ : ℂˣ} (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) (n : I → ℕ)

/-- **The hermitian form of a Weyl module.** The isomorphism with the official Weyl module that
carries the highest weight vector to the highest weight vector and the action to the action carries
the official form to the form of the proofs. -/
theorem exists_equiv_weylForm :
    ∃ e : Tilting.WeylModule C ℂ ζ (fun i => (n i : ℤ)) ≃ₗ[ℂ]
        Canon.LusztigSpecialisation.WeylModule C.toOther ζ n,
      e (weylVector C ℂ ζ fun i => (n i : ℤ)) =
          Canon.LusztigSpecialisation.weylVector C.toOther ζ n ∧
        (∀ u w, e (u • w) = RestrictedUq.otherEquiv C ℂ ζ u • e w) ∧
        ∀ a b, Canon.LusztigSpecialisation.weylForm hζ n (e a) (e b) =
          weylHermitianForm C (fun i => (n i : ℤ)) (starRingEnd ℂ) Complex.conj_conj
            (Units.ext hζ) a b := by
  obtain ⟨e, ⟨he, hu⟩, -⟩ := existsUnique_weylModule_equiv C ζ n
  refine ⟨e, he, hu, fun a b => ?_⟩
  let G := Canon.LusztigSpecialisation.weylForm (D := C.toOther) hζ n
  let β := (G.comp e.toLinearMap).compl₂ e.toLinearMap
  have h := ContravariantForm.existsUnique_weylHermitianForm C (fun i => (n i : ℤ)) (starRingEnd ℂ)
    Complex.conj_conj (Units.ext hζ)
  refine DFunLike.congr_fun (DFunLike.congr_fun (h.unique (y₁ := β) ⟨?_, fun u a b => ?_⟩
    h.choose_spec.1) a) b
  · exact (congrArg₂ (fun a b => G a b) he he).trans
      (Canon.LusztigSpecialisation.weylForm_weylVector hζ n)
  · change G (e (u • a)) (e b) = G (e a) (e (_ • b))
    rw [hu, hu, QuantumGroupStar.otherEquiv_star]
    exact (Canon.LusztigSpecialisation.isContravariantForm_weylForm hζ n).apply_smul hζ _ _ _

end Published3.Links.WeylHermitianForm
