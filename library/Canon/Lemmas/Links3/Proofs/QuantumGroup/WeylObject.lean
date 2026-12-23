import Canon.Bridge.Proofs.QuantumGroup.WeylModules
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Tensor

/-!
# Weyl modules of rank one

Some proofs use the Weyl modules of a quantum group of rank one as objects
`Canon.LusztigSpecialisation.weylObject` of a category of finite-dimensional modules. They are the
official Weyl modules `Tilting.WeylModule`.
-/

noncomputable section

namespace Published3.Links

open QuantumGroup Canon.LusztigSpecialisation

universe u

variable {I : Type} [Subsingleton I] (C : CartanDatum I) {k : Type u} [Field k] [CharZero k]
  (ζ : kˣ)

/-- **Weyl modules of rank one.** The object `weylObject` of highest weight `n` is the official
Weyl module of highest weight `n`: a linear bijection carries the highest weight vector to the
highest weight vector and the action of the restricted quantum group to the action. -/
theorem weylObject_agreement (i : I) (n : I → ℕ) :
    ∃ e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k] weylObject C.toOther ζ i n,
      e (Tilting.WeylModule.highestWeightVector C k ζ fun i => (n i : ℤ)) =
        weylBasisVector C.toOther ζ i n 0 ∧
      ∀ u w, e (u • w) =
        (weylObject C.toOther ζ i n).action (RestrictedUq.otherEquiv C k ζ u) (e w) := by
  obtain ⟨e, he, hu⟩ := Tilting.exists_weylModuleOtherEquiv C k ζ n
  refine ⟨e, he.trans ?_, hu⟩
  change weylVector C.toOther ζ n = (ofForm C.toOther ζ (Canon.lusztigForm.dividedF C.toOther i 0) •
    weylVector C.toOther ζ n : WeylModule C.toOther ζ n)
  rw [Canon.lusztigForm.dividedF_zero, map_one, one_smul]

end Published3.Links
