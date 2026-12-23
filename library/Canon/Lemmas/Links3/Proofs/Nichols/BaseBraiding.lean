import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Form
import Canon.Published3.Nichols.CartanBraiding

/-!
# The braiding matrix of the positive part of a quantum group

The entries of the braiding matrix of a Cartan datum, taken as elements of the field, are the
braiding in which the proofs write the relations of the positive part of a quantum group.
-/

namespace Published3.Links

/-- The braiding of the generators of the positive part is the **braiding matrix of the Cartan
datum**, with its entries in the field. -/
theorem baseBraiding_eq_cartanBraiding {ι k : Type*} [Field k] (C : QuantumGroup.CartanDatum ι)
    (ζ : kˣ) (i j : ι) :
    GarsideBaxter.FiniteGeneration.Pointed.baseBraiding C ζ i j = Nichols.cartanBraiding C ζ i j :=
  rfl

end Published3.Links
