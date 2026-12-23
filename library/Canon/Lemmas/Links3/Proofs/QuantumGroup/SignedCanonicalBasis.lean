/-
The signed bases of the two versions of Lusztig's algebra.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Published3.QuantumGroup.SignedCanonicalBasis

/-!
# The signed bases of the two versions of Lusztig's algebra `f`

The signed basis of the proofs is cut out of the integral form by the bar involution and the form
alone; the official one asks besides that its members lie in weight spaces. By Lusztig's theorem
that is automatic, and the isomorphism `QuantumGroup.LusztigAlgebraB.ofOther` carries one onto the
other.

## Main results

* `Published3.Links.SignedCanonicalBasis.image_signedBasis`
-/

open QuantumGroup QuantumGroup.LusztigAlgebraB

namespace Published3.Links.SignedCanonicalBasis

variable {I : Type*} (C : CartanDatum I)

/-- The members of the signed basis of the proofs are homogeneous. -/
theorem exists_mem_weightSpace {x : Canon.NegativeHalf C.toOther}
    (hx : x ∈ Canon.NegativeHalf.signedBasis C.toOther) :
    ∃ ν, x ∈ Canon.NegativeHalf.weightSpace ν := by
  obtain ⟨hint, hbar, hform⟩ := hx
  have hort : IsAlmostOrthonormal C {ofOther C x} := by
    rw [← Set.image_singleton, CanonicalBasis.isAlmostOrthonormal_image_iff]
    rintro _ rfl
    exact ⟨hform, fun _ hb hne => absurd hb hne⟩
  obtain ⟨b, hb, h⟩ := (isCanonicalBasisUpToSign_canonicalBasis C).exists_eq_or_eq_neg
    ((ofOther_mem_integralForm_iff C x).2 hint) (by rw [← CanonicalBasis.ofOther_bar, hbar]) hort
  rw [← CanonicalBasis.image_canonicalBasis] at hb
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨ν, hν⟩ := CanonicalBasis.exists_mem_weightSpace hy
  refine ⟨ν, ?_⟩
  rcases h with h | h
  · rwa [(ofOther C).injective h]
  · rw [← map_neg] at h
    rw [(ofOther C).injective h]
    exact neg_mem hν

/-- **The signed bases agree**: the isomorphism of the two versions of `f` carries the signed basis
of the proofs onto the official one. -/
theorem image_signedBasis : ofOther C '' Canon.NegativeHalf.signedBasis C.toOther =
    QuantumGroup.signedCanonicalBasis C := by
  ext z
  obtain ⟨x, rfl⟩ := (ofOther C).surjective z
  rw [(ofOther C).injective.mem_set_image, QuantumGroup.signedCanonicalBasis,
    CanonicalBasis.ofOther_mem_signedBasis_iff]
  exact ⟨fun h => ⟨exists_mem_weightSpace C h, h⟩, And.right⟩

end Published3.Links.SignedCanonicalBasis
