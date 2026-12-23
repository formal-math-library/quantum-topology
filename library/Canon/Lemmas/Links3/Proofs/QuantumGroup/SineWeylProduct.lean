import Canon.Lemmas.RootSystem.SinWeylProduct
import Canon.Published3.QuantumGroup.SineWeylProduct

/-!
# The product of sines over the positive roots

`QuantumGroup.CartanDatum.sinWeylProduct` is the official product of sines
`Published3.QuantumGroup.sineWeylProduct` at a natural number `ℓ`.
-/

namespace Published3.Links.SineWeylProduct

/-- The product of the sines `sin (π (β, y) / ℓ)` over the positive roots `β`, for a natural
number `ℓ`, is the official one. -/
theorem sinWeylProduct_eq {I : Type*} [Fintype I] (C : _root_.QuantumGroup.CartanDatum I) (ℓ : ℕ)
    (y : I → ℤ) : C.sinWeylProduct ℓ y = Published3.QuantumGroup.sineWeylProduct C ℓ y :=
  rfl

end Published3.Links.SineWeylProduct
