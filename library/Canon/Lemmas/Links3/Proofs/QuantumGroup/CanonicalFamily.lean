import Canon.Lemmas.QuantumGroup.Sl2Dot.Span

/-!
# The canonical basis of `U̇(sl₂)` as a family

The official canonical basis `QuantumGroup.Sl2Dot.canonicalBasis` is a subset of the integral form.
The proofs use the family `QuantumGroup.Sl2Dot.canonicalFamily` of its elements in the algebra with
idempotents adjoined, indexed by the exponents of the divided powers and the weight.
-/

namespace Published3.Links.CanonicalFamily

open QuantumGroup.Sl2Dot

/-- The family `canonicalFamily` lists every element of **Lusztig's canonical basis** exactly
once. -/
theorem bijOn_canonicalFamily : Set.BijOn canonicalFamily Set.univ
    ((fun x : integralForm => Udot.incl (x : Udot)) '' canonicalBasis) := by
  have h := linearIndependent_canonicalFamily.injective.injOn.bijOn_image (s := Set.univ)
  rwa [Set.image_univ, ← image_incl_canonicalBasis, ← Set.image_comp] at h

end Published3.Links.CanonicalFamily
