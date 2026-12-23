import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Integral
import Canon.Published3.QuantumGroup.IntegralWeightSpace

/-!
# The weight spaces of the integral form, as submodules of the integral form

Some proofs take the part of weight `ν` of the integral form of Lusztig's algebra `f` as a submodule
of the integral form. Its elements are those of the official weight space.
-/

namespace Published3.Links

open QuantumGroup

/-- **The weight spaces of the integral form.** The isomorphism of the two versions of `f` takes the
elements of weight `ν` of the integral form to those of the official integral form. -/
theorem ofOther_mem_integralWeightSpace_iff {I : Type*} (C : CartanDatum I) (ν : I →₀ ℕ)
    (x : Canon.NegativeHalf.integralForm C.toOther) :
    LusztigAlgebraB.ofOther C x ∈ LusztigAlgebra.integralWeightSpace C ν ↔
      x ∈ Canon.NegativeHalf.integralWeightSpace C.toOther ν := by
  have hx := (LusztigAlgebraB.ofOther_mem_integralForm_iff C x).2 x.2
  exact ⟨fun h => (CanonicalBasis.ofOther_mem_weightSpace_iff C ν _).1 h.2,
    fun h => ⟨hx, (CanonicalBasis.ofOther_mem_weightSpace_iff C ν _).2 h⟩⟩

end Published3.Links
