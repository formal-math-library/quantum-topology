import Canon.Lemmas.Links3.Proofs.QuantumGroup.LusztigBialgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralDual.DualForm
import Canon.Published3.QuantumGroup.DualIntegralForm

/-!
# The dual lattice of the integral form of Lusztig's algebra

The elements of Lusztig's algebra `f` whose values of the bilinear form against the integral form
are Laurent polynomials over `ℤ` form a lattice.  The isomorphism of the algebra presented by the
quantum Serre relations with the official algebra `f` carries the one lattice to the other.

## Main result

* `ofOther_mem_dualIntegralForm_iff`: the two lattices agree.
-/

namespace Published3.Links.DualIntegralForm

open QuantumGroup QuantumGroup.LusztigAlgebraB

/-- The subrings `ℤ[q, q⁻¹]` of `ℚ(q)` are the same. -/
theorem mem_laurentSubalgebra_iff (r : RatFunc ℚ) :
    r ∈ laurentSubalgebra ℤ ℚ ↔ r ∈ Canon.integralLaurent := by
  refine ⟨fun hr => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := KLRAlgebra.laurentEquiv.surjective ⟨r, hr⟩
    exact ⟨p, by rw [← coe_laurentEquiv_eq, hp]⟩
  · rintro ⟨p, rfl⟩
    rw [← coe_laurentEquiv_eq]
    exact (KLRAlgebra.laurentEquiv p).2

/-- **The dual lattices agree**: the isomorphism of the two versions of `f` takes the lattice dual
to the integral form of one onto that of the other. -/
theorem ofOther_mem_dualIntegralForm_iff {I : Type*} (C : CartanDatum I)
    (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ LusztigAlgebra.dualIntegralForm C ↔
      x ∈ Canon.NegativeHalf.dualForm C.toOther := by
  change (∀ y ∈ integralForm C, form C (ofOther C x) y ∈ laurentSubalgebra ℤ ℚ) ↔
    ∀ y ∈ Canon.NegativeHalf.integralForm C.toOther,
      Canon.NegativeHalf.form C.toOther x y ∈ Canon.integralLaurent
  rw [(ofOther C).surjective.forall]
  simp only [ofOther_mem_integralForm_iff, LusztigBialgebra.form_eq, mem_laurentSubalgebra_iff]

end Published3.Links.DualIntegralForm
