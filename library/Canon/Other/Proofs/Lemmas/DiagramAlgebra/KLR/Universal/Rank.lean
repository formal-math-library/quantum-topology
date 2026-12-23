import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.FormOnWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormWeights
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleRestriction

/-!
# The rank of `K₀(R(ν))` over a field

Over any field and for any parameters, `K₀(R(ν))` has the rank of the component of weight `ν` of
`_A f`, as `γ` is an isomorphism: this rank does not see the field.

## Main statements

* `Canon.KLR.finrank_K0_eq`
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

open scoped Classical in
/-- The rank of `K₀(R(ν))` over a field is that of the component of weight `ν` of `_A f`. -/
theorem finrank_K0_eq (ν : I →₀ ℕ) :
    Module.finrank (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P ν)) =
      Module.finrank (LaurentPolynomial ℤ) (NegativeHalf.integralWeightSpace D ν) := by
  have hS := strandsSatisfySerre (P := P)
  have hB := formAgreesOnWords (P := P) fun _ _ s => isRestriction_shuffleModule _ 0 s
  rw [← LinearEquiv.finrank_map_eq (integralFormEquiv hS hB)
      (NegativeHalf.integralWeightSpace D ν), map_integralWeightSpace hS hB ν,
    LinearMap.finrank_range_of_inj]
  exact fun a b h => by
    simpa [DirectSum.component.lof_self] using
      congrArg (DirectSum.component (LaurentPolynomial ℤ) (I →₀ ℕ) _ ν) h

end Canon.KLR

end
