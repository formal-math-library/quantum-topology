import Canon.Bridge.Proofs.QuantumGroup.WeylModules
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Tensor
import Canon.Published3.QuantumGroup.WeylDividedVector

/-!
# The standard basis of a Weyl module of rank one

The vectors `F^(j) v` of a Weyl module of rank one, with the highest weight vector `v`, are the
official ones.

## Main results

* `Published3.Links.WeylDividedVector.exists_equiv`: the isomorphism of the Weyl modules carries the
  official vectors to those of the proofs.
-/

universe u

open QuantumGroup Canon.LusztigSpecialisation

namespace Published3.Links.WeylDividedVector

/-- **The vectors `F^(j) v`.** A linear bijection of the official Weyl module of highest weight `n`
with the object of the proofs, which carries the action of the restricted quantum group to the
action, carries the official vectors `F^(j) v` to the vectors `weylBasisVector`. -/
theorem exists_equiv {I : Type} [Subsingleton I] (C : CartanDatum I) {k : Type u} [Field k]
    [CharZero k] (ζ : kˣ) (i : I) (n : I → ℕ) :
    ∃ e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k] weylObject C.toOther ζ i n,
      (∀ j, e (QuantumGroup.weylDividedVector C k ζ (fun i => (n i : ℤ)) i j) =
        weylBasisVector C.toOther ζ i n j) ∧
      ∀ u w, e (u • w) =
        (weylObject C.toOther ζ i n).action (RestrictedUq.otherEquiv C k ζ u) (e w) := by
  obtain ⟨e, he, hu⟩ := Tilting.exists_weylModuleOtherEquiv C k ζ n
  refine ⟨e, fun j => (hu _ _).trans ?_, hu⟩
  rw [RestrictedUq.otherEquiv_F, he]
  rfl

end Published3.Links.WeylDividedVector
