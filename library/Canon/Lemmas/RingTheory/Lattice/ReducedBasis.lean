/-
A basis of a module modulo an ideal.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Reduction of a basis modulo an ideal

* `Submodule.exists_basis_quotient_smul_top`: the images of a basis of a module `M` over `R` are a
  basis of `M / I M` over `R / I`.
-/

open Module

/-- The images of a basis of a module are a basis of its quotient by an ideal. -/
theorem Submodule.exists_basis_quotient_smul_top {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (b : Basis ι R M) (I : Ideal R) :
    ∃ b' : Basis ι (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)),
      ∀ i, b' i = Submodule.Quotient.mk (b i) := by
  refine ⟨(b.baseChange (R ⧸ I)).map
    ((TensorProduct.quotTensorEquivQuotSMul M I).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective), fun i => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply]
  show TensorProduct.quotTensorEquivQuotSMul M I (Ideal.Quotient.mk I 1 ⊗ₜ b i) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
