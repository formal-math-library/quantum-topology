/-
The specialisation of the De Concini–Kac form as a tensor product.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeTensor
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# The specialisation is the tensor product over the Laurent polynomials

`QuantumGroup.Uq.deConciniKacSpecialization` divides the De Concini–Kac form `U_v^DK` by `v - ζ`.
This is `U_v^DK ⊗_{k[v, v⁻¹]} k`, for the one action of the Laurent polynomials on `k` in which `v`
is `ζ`.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup.Uq.deConciniKacSpecialization

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The specialisation at `ζ` is the tensor product of the De Concini–Kac form with `k` over the
Laurent polynomials, which act on `k` by a map of algebras with value `ζ` at `v`. -/
theorem exists_algEquiv_laurent_tensorProduct [Algebra (laurentSubalgebra k k) k]
    [IsScalarTower k (laurentSubalgebra k k) k] (hev : ∀ v : laurentSubalgebra k k,
      (v : RatFunc k) = RatFunc.X → algebraMap (laurentSubalgebra k k) k v = ζ) :
    ∃ e : deConciniKacSpecialization k C ζ ≃ₐ[k] k ⊗[laurentSubalgebra k k]
      deConciniKacForm k k (RootDatum.rootLattice C), ∀ x, e (mk k C ζ x) = 1 ⊗ₜ ⟨x, x.2⟩ :=
  latticeSpecialization.exists_algEquiv_tensorProduct k (RootDatum.rootLattice C) ζ hev

end QuantumGroup.Uq.deConciniKacSpecialization

end
