import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

open Polynomial TensorProduct

noncomputable section

namespace AdditiveGroupHopf

section Hopf

variable (k : Type) [CommRing k]

/-- The comultiplication `X ↦ X ⊗ 1 + 1 ⊗ X` of `k[X]`. -/
def gaComul : k[X] →ₐ[k] k[X] ⊗[k] k[X] := aeval (X ⊗ₜ 1 + 1 ⊗ₜ X)

/-- The counit `X ↦ 0` of `k[X]`. -/
def gaCounit : k[X] →ₐ[k] k := aeval 0

/-- The antipode `X ↦ -X` of `k[X]`. -/
def gaAntipode : k[X] →ₐ[k] k[X] := aeval (-X)

/-- The bialgebra `k[X]` of `𝔾_a`, `X` primitive. -/
scoped instance gaBialgebra : Bialgebra k k[X] :=
  Bialgebra.ofAlgHom (gaComul k) (gaCounit k)
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
      abel)
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, gaCounit])
    (by
      apply Polynomial.algHom_ext
      simp [gaComul, gaCounit])

/-- `Δ X = X ⊗ 1 + 1 ⊗ X`. -/
theorem ga_comul_X : Coalgebra.comul (R := k) (X : k[X]) = X ⊗ₜ[k] 1 + 1 ⊗ₜ X := by
  change gaComul k X = _
  simp [gaComul]

/-- `ε X = 0`. -/
theorem ga_counit_X : Coalgebra.counit (R := k) (X : k[X]) = 0 := by
  change gaCounit k X = _
  simp [gaCounit]

/-- The Hopf algebra `k[X]` of `𝔾_a`. -/
scoped instance gaHopf : HopfAlgebra k k[X] :=
  HopfAlgebra.ofAlgHom (gaAntipode k)
    (by
      apply Polynomial.algHom_ext
      simp [gaAntipode, Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, ga_comul_X, ga_counit_X])
    (by
      apply Polynomial.algHom_ext
      simp [gaAntipode, Bialgebra.comulAlgHom, Bialgebra.counitAlgHom, ga_comul_X, ga_counit_X])

end Hopf

/-- `WithConv (ℚ[X] →ₐ R) ≃ R`, `f ↦ f(X)`: convolution is addition, `X` being primitive. -/
def convEquiv (R : Type) [CommRing R] [Algebra ℚ R] :
    Multiplicative R ≃* WithConv (ℚ[X] →ₐ[ℚ] R) where
  toFun r := WithConv.toConv (aeval (Multiplicative.toAdd r))
  invFun f := Multiplicative.ofAdd (f.ofConv X)
  left_inv r := by simp only [aeval_X, ofAdd_toAdd]
  right_inv f := by
    apply WithConv.ofConv_injective
    apply Polynomial.algHom_ext
    simp only [toAdd_ofAdd, aeval_X]
  map_mul' r s := by
    apply WithConv.ofConv_injective
    apply Polynomial.algHom_ext
    rw [show ∀ f g : WithConv (ℚ[X] →ₐ[ℚ] R), (f * g).ofConv X = (f * g) X from fun _ _ => rfl,
      AlgHom.convMul_apply, ga_comul_X]
    simp only [toAdd_mul, aeval_X, map_add, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      one_mul]

/-- The unipotent matrix `[[1, r], [0, 1]]`, a homomorphism from the additive group of `R`. -/
def unipMat (R : Type) [CommRing R] : Multiplicative R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun r := ⟨!![1, Multiplicative.toAdd r; 0, 1], !![1, -Multiplicative.toAdd r; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  map_one' := Units.ext (by simp [Matrix.one_fin_two])
  map_mul' r s := Units.ext (by simp [add_comm])

/-- `([[1, r], [0, 1]] - 1)² = 0`. -/
theorem unipMat_sub_one_sq (R : Type) [CommRing R] (r : Multiplicative R) :
    ((unipMat R r : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipMat, sq, Matrix.one_fin_two]

end AdditiveGroupHopf
