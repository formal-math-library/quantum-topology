/-
The tensor product of representations of the restricted quantum group is the tensor product of
representations of a Hopf algebra.
-/
import Canon.Lemmas.QuantumGroup.IntegralHopf
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep

/-!
# The tensor product of representations and the Hopf algebra structure

For a Cartan datum of finite type the restricted quantum group `RestrictedUq R k q` over any
commutative ring `k` is a Hopf algebra (`RestrictedUq.hopfAlgebraOfIsFiniteType`), the base
change of Lusztig's integral form.  The tensor product `RestrictedUq.tensorRep hC ρ σ` of two
of its representations is their tensor product as representations of this bialgebra,
`a ↦ (ρ ⊗ σ) (Δ a)` (`RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType`).
-/

open TensorProduct Hopf

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {k : Type*} [CommRing k] {q : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The tensor product of two representations of the restricted quantum group of a Cartan datum
of finite type is their tensor product as representations of a bialgebra: an element `a` acts
as `(ρ ⊗ σ) (Δ a)`, for the coproduct of the Hopf algebra structure of the restricted quantum
group over `k`. -/
theorem tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType (hC : C.IsFiniteType)
    (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (σ : RestrictedUq R k q →ₐ[k] Module.End k W) :
    letI := hopfAlgebraOfIsFiniteType R k q hC
    tensorRep hC ρ σ = Hopf.tensorRep ρ σ := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have := Uq.free_lusztigForm hC R
  exact (Uq.lusztigForm ℤ ℚ R).tensorRep_eq_tensorRep_hopfAlgebraOfFractionRing
    (K := RatFunc ℚ)
    (Uq.comul_mem_range_tensorVal_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ))
    Uq.counit_mem_range_lusztigForm
    (Uq.antipode_mem_lusztigForm (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
      (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)) ρ σ

end RestrictedUq

end QuantumGroup
