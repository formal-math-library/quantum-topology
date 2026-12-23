/-
Extension of scalars for elements of a Lie algebra over a ring of functions.
-/
import Canon.Lemmas.StatementNotions.Transporter.Value
import Mathlib.Algebra.Lie.Killing

/-!
# Extension of scalars

A homomorphism `φ` from an algebra `R` to an algebra `K` sends the elements of `R ⊗ L`, for a Lie
algebra `L`, to those of `K ⊗ L`.  It is compatible with brackets, Killing forms and derivations.

## Main results

* `StatementNotions.rTensor_lie`: the brackets.
* `StatementNotions.repr_rTensor`: the coordinates.
* `StatementNotions.killingForm_rTensor`: the Killing forms.
* `StatementNotions.derive_rTensor`: the derivations.
* `StatementNotions.evalAt_killingForm`: the Killing form of polynomial maps and their values.
-/

open LieAlgebra Module TensorProduct

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan

variable {k K R L : Type*} [CommRing k] [CommRing K] [Algebra k K] [CommRing R] [Algebra k R]
  [LieRing L] [LieAlgebra k L] (φ : R →ₐ[k] K)

/-- Extension of scalars is semilinear. -/
theorem rTensor_smul (p : R) (m : R ⊗[k] L) :
    φ.toLinearMap.rTensor L (p • m) = φ p • φ.toLinearMap.rTensor L m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
  | tmul q x => simp [TensorProduct.smul_tmul']

/-- Extension of scalars keeps brackets. -/
theorem rTensor_lie (m m' : R ⊗[k] L) : φ.toLinearMap.rTensor L ⁅m, m'⁆ =
    ⁅φ.toLinearMap.rTensor L m, φ.toLinearMap.rTensor L m'⁆ := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n h h' => rw [add_lie, map_add, map_add, h, h', add_lie]
  | tmul p x =>
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | add m n h h' => rw [lie_add, map_add, map_add, h, h', lie_add]
    | tmul q y => simp

/-- Extension of scalars keeps coordinates. -/
theorem repr_rTensor {ι : Type*} (b : Basis ι k L) (m : R ⊗[k] L) (i : ι) :
    (b.baseChange K).repr (φ.toLinearMap.rTensor L m) i = φ ((b.baseChange R).repr m i) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => simp only [map_add, Finsupp.add_apply, h, h']
  | tmul p x => simp

/-- Extension of scalars keeps the Killing form. -/
theorem killingForm_rTensor [Module.Free k L] [Module.Finite k L] (m m' : R ⊗[k] L) :
    killingForm K (K ⊗[k] L) (φ.toLinearMap.rTensor L m) (φ.toLinearMap.rTensor L m') =
      φ (killingForm R (R ⊗[k] L) m m') := by
  rw [show killingForm K (K ⊗[k] L) = (killingForm k L).baseChange K from
    LieModule.traceForm_baseChange k L L K, show killingForm R (R ⊗[k] L) =
      (killingForm k L).baseChange R from LieModule.traceForm_baseChange k L L R]
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul p x =>
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | add m n h h' => simp only [map_add, h, h']
    | tmul q y => simp

section Field

variable {k K R L V : Type*} [Field k] [CommRing K] [Algebra k K] [CommRing R] [Algebra k R]

/-- A derivation of `K` that extends a multiple of one of `R`. -/
theorem derive_rTensor [AddCommGroup L] [Module k L] {φ : R →ₐ[k] K} {D : Derivation k K K}
    {D₀ : Derivation k R R} {p : R} (h : ∀ q, D (φ q) = φ (p * D₀ q)) (m : R ⊗[k] L) :
    derive L D (φ.toLinearMap.rTensor L m) = φ.toLinearMap.rTensor L (p • derive L D₀ m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' hm hm' => simp only [map_add, smul_add, hm, hm']
  | tmul q x => simp [TensorProduct.smul_tmul', h]

/-- The Killing form of polynomial maps is that of the values. -/
theorem evalAt_killingForm [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [AddCommGroup V]
    [Module k V] (v : V) (m m' : FunctionRing k V ⊗[k] L) :
    evalAt v (killingForm (FunctionRing k V) _ m m') =
      killingForm k L (valueAt v m) (valueAt v m') := by
  rw [show killingForm (FunctionRing k V) (FunctionRing k V ⊗[k] L) =
    (killingForm k L).baseChange _ from LieModule.traceForm_baseChange k L L _]
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul p x =>
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | add m n h h' => simp only [map_add, h, h']
    | tmul q y => simp [mul_comm, mul_left_comm]

end Field

end StatementNotions
