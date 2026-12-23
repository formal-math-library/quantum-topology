import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Published.QuantumGroup.WeylProduct

/-!
# Weyl's product over the positive roots

The product of the numbers `ζ ^ (β, y) - ζ ^ (-(β, y))` over the positive roots `β`, with which some
proofs compute quantum dimensions, is the official one.

## Main results

* `Published3.Links.WeylProduct.weylProduct_eq`: the two products are equal.
-/

open QuantumGroup

namespace Published3.Links.WeylProduct

/-- **Weyl's product** is the official one, for every Cartan datum, parameter and weight. -/
theorem weylProduct_eq {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)
    (y : I → ℤ) : C.toOther.weylProduct ζ y = Published.QuantumGroup.weylProduct C ζ y := by
  refine finprod_mem_eq_of_bijOn (fun β : I →₀ ℤ => ⇑β) ⟨fun β hβ => ?_,
    DFunLike.coe_injective.injOn, fun β hβ => ?_⟩ fun β _ => ?_
  · exact C.mem_positiveRoots_toOther.1 hβ
  · exact ⟨Finsupp.equivFunOnFinite.symm β, C.mem_positiveRoots_toOther.2 hβ, rfl⟩
  · rw [C.weightPairing_toOther]

end Published3.Links.WeylProduct
