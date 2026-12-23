/-
The dual of a base change of a module of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedAntipodeHom
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The dual of a base change of a module of the restricted quantum group

The antipode of the restricted quantum group `B ⊗ U_A` is the base change of the antipode of
Lusztig's integral form `U_A`: it sends `1 ⊗ u` to `1 ⊗ S u`, with the same `S u` over every
commutative `ℚ`-algebra `B`.  Hence, in the dual of a module with a finite basis, `1 ⊗ u` acts,
in the dual basis, by the transpose of the matrix of `1 ⊗ S u`, and the dual of a base change of
a module is a base change of its dual.

* `QuantumGroup.RestrictedUq.antipode_ofLusztigForm`: the antipode of `1 ⊗ u`.
* `QuantumGroup.RestrictedUq.toMatrixAlgEquiv_dualRep`: the matrix of an element on the dual
  module, in the dual basis.
* `QuantumGroup.RestrictedUq.toMatrixAlgEquiv_dualRep_of_baseChange`: the dual of a base change,
  with the dual bases, is a base change of the dual.
-/

namespace QuantumGroup

namespace RestrictedUq

open Module

open scoped Matrix

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

section Antipode

variable (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The antipode of the restricted quantum group sends `1 ⊗ u`, for `u` in Lusztig's integral
form, to `1 ⊗ S u`, where `S` is the antipode of the integral form. -/
theorem antipode_ofLusztigForm (u : Uq.lusztigForm ℤ ℚ R) :
    HopfAlgebra.antipode B (ofLusztigForm R B ζ u) =
      ofLusztigForm R B ζ (Uq.antipodeLusztigForm (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
        (val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ)
        (val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ) u).unop :=
  antipode_tmul R B ζ 1 u _ rfl

end Antipode

variable {B₀ B : Type*} [CommRing B₀] [Algebra ℚ B₀] [CommRing B] [Algebra ℚ B] {ζ₀ : B₀ˣ}
  {ζ : Bˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V₀ V : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]

/-- In the dual basis, an element of the restricted quantum group acts on the dual of a module
by the transpose of the matrix of its antipode. -/
theorem toMatrixAlgEquiv_dualRep (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) (b : Basis ι B V)
    (a : RestrictedUq R B ζ) :
    LinearMap.toMatrixAlgEquiv b.dualBasis (Hopf.dualRep ρ a) =
      (LinearMap.toMatrixAlgEquiv b (ρ (HopfAlgebra.antipode B a)))ᵀ :=
  LinearMap.toMatrix_transpose (B₁ := b) (B₂ := b) (ρ (HopfAlgebra.antipode B a))

/-- **The dual of a base change is a base change of the dual.**  Let `φ : B₀ →+* B` be a
homomorphism of commutative `ℚ`-algebras, and let the module `ρ` over `B` with the basis `b` be
a base change of the module `ρ₀` over `B₀` with the basis `b₀`: the matrix of `1 ⊗ u` on `ρ` is
the image under `φ` of its matrix on `ρ₀`, for all `u` in the integral form.  Then the dual of
`ρ`, with the dual basis of `b`, is a base change of the dual of `ρ₀`, with the dual basis of
`b₀`. -/
theorem toMatrixAlgEquiv_dualRep_of_baseChange (φ : B₀ →+* B)
    {ρ₀ : RestrictedUq R B₀ ζ₀ →ₐ[B₀] Module.End B₀ V₀}
    {ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V} {b₀ : Basis ι B₀ V₀} {b : Basis ι B V}
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ R,
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm R B ζ u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ)
    (u : Uq.lusztigForm ℤ ℚ R) :
    LinearMap.toMatrixAlgEquiv b.dualBasis (Hopf.dualRep ρ (ofLusztigForm R B ζ u)) =
      (LinearMap.toMatrixAlgEquiv b₀.dualBasis
        (Hopf.dualRep ρ₀ (ofLusztigForm R B₀ ζ₀ u))).map φ := by
  rw [toMatrixAlgEquiv_dualRep, toMatrixAlgEquiv_dualRep, antipode_ofLusztigForm,
    antipode_ofLusztigForm, hρ, Matrix.transpose_map]

end RestrictedUq

end QuantumGroup
