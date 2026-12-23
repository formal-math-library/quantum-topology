import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Published3.QuantumGroup.IntegralWeightSpace

/-!
# The weight spaces of the integral form of Lusztig's algebra

The part of weight `ν` of the integral form of the algebra presented by the quantum Serre relations,
as a set of elements of that algebra, is the official weight space of the integral form of
Lusztig's algebra `f`.
-/

namespace Published3.Links.IntegralPart

open QuantumGroup

/-- **The weight spaces of the integral form.**  The isomorphism of the two versions of `f` takes
the part of weight `ν` of the one integral form onto that of the other. -/
theorem ofOther_mem_integralWeightSpace_iff {I : Type*} (C : CartanDatum I) (ν : I →₀ ℕ)
    (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C x ∈ LusztigAlgebra.integralWeightSpace C ν ↔
      x ∈ Canon.NegativeHalf.integralPart C.toOther ν := by
  rw [Canon.NegativeHalf.mem_integralPart, ← LusztigAlgebraB.ofOther_mem_integralForm_iff,
    ← CanonicalBasis.ofOther_mem_weightSpace_iff]
  rfl

end Published3.Links.IntegralPart
