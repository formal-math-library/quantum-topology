import Canon.Bridge.Proofs.QuantumGroup.WeylModules
import Canon.Published3.QuantumGroup.WeylVector

/-!
# The highest weight vector of a Weyl module

`Canon.LusztigSpecialisation.weylVector` is the class of one in the Weyl module, built as a quotient
of the quantum group at a value of the parameter.  The isomorphism with the official Weyl module
carries the official highest weight vector to it.  Every Cartan datum of these proofs is
`QuantumGroup.CartanDatum.toOther C` for exactly one official Cartan datum `C`
(`Published3.Links.RootDatum.cartanDatumEquiv`).

## Main results

* `Published3.Links.existsUnique_weylModule_equiv`.
-/

namespace Published3.Links

open QuantumGroup

variable {I : Type} (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ) (n : I → ℕ)

/-- **The highest weight vectors agree.**  There is exactly one linear bijection of the official
Weyl module of highest weight `n` with the quotient of the quantum group that carries the official
highest weight vector to the class of one and the action to the action. -/
theorem existsUnique_weylModule_equiv :
    ∃! e : Tilting.WeylModule C k ζ (fun i => (n i : ℤ)) ≃ₗ[k]
        Canon.LusztigSpecialisation.WeylModule C.toOther ζ n,
      e (weylVector C k ζ fun i => (n i : ℤ)) =
        Canon.LusztigSpecialisation.weylVector C.toOther ζ n ∧
      ∀ u w, e (u • w) = RestrictedUq.otherEquiv C k ζ u • e w := by
  obtain ⟨e, he, hu⟩ := Tilting.exists_weylModuleOtherEquiv C k ζ n
  refine ⟨e, ⟨he, hu⟩, fun e' ⟨he', hu'⟩ => LinearEquiv.ext fun w => ?_⟩
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1
    ((Tilting.WeylModule.span_highestWeightVector C k ζ fun i => (n i : ℤ)).ge
      (Submodule.mem_top (x := w)))
  exact (hu' _ _).trans ((congrArg _ (he'.trans he.symm)).trans (hu _ _).symm)

end Published3.Links
