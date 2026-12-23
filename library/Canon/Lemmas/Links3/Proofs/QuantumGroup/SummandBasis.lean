import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Canonical
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Positive

/-!
# The basis of the indecomposable summands is the canonical basis

The proof of positivity for Lusztig's algebra `f` has a basis indexed by the indecomposable summands
of the objects of the words.  This basis is Lusztig's canonical basis, with the same signs.

## Main results

* `Published3.Links.SummandBasis.range_basis`: the two bases are the same set.
-/

namespace Published3.Links.SummandBasis

open QuantumGroup QuantumGroup.PositivityRoute

universe v u

variable {I : Type u} {C : CartanDatum I} {P : Type v} (D : SummandData C P)

/-- **The basis of the summands is the canonical basis.** -/
theorem range_basis : Set.range D.basis = LusztigAlgebraB.canonicalBasis C := by
  classical
  refine LusztigAlgebraB.eq_canonicalBasis_of_positive D.isCanonicalBasisUpToSign_range_basis
    (D.mem_range_basis (one_mem _) (map_one _) (by
      rw [LusztigAlgebraB.form_one_one]
      exact isOnePlusExpansion_one) D.toVector_one_apply_mem)
    (fun i n => D.mem_range_basis (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i n)
      (LusztigAlgebraB.bar_dividedPower_theta C i n)
      (LusztigAlgebraB.isOnePlusExpansion_form_dividedPower_theta C i n)
      (D.toVector_dividedPower_apply_mem i n)) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  obtain ⟨c, ⟨h, -⟩, hc⟩ := exists_unique_combination D.basis
    (Equiv.ofInjective D.basis D.basis.injective) (fun x => (x : LusztigAlgebraB C)) (fun _ => rfl)
    natLaurent (D.basis a * D.basis b) fun c => by
      rw [SummandData.basis_repr_apply, SummandData.toVector_mul, SummandData.toVector_basis,
        SummandData.toVector_basis, bilinExtend_single, one_mul, one_smul]
      exact D.product_mem a b c
  exact ⟨c, h, hc⟩

end Published3.Links.SummandBasis
