import Canon.Algebra.Lie.Bialgebra.Quantization
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The reduction and the semiclassical limit of a QUE algebra

Modulo `h` a QUE algebra is the Hopf algebra `U(g)`, also for the antipode, and as `U(g)` is
cocommutative the first order term of `Δ(X) - Δᵒᵖ(X)` depends on `X` only modulo `h`.

## Main results

* `StandardForms.LieQuantization.antipode_zero`: the antipode reduces to that of `U(g)`.
* `StandardForms.LieQuantization.comm_comul_zero`: `Δ` is cocommutative modulo `h`.
* `StandardForms.LieQuantization.coeff_one_comul_sub_comm`: the semiclassical limit at any lift.
-/

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace StandardForms.LieQuantization

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The antipode of a QUE algebra reduces modulo `h` to the antipode of `U(g)`, which is the
convolution inverse of the identity. -/
theorem antipode_zero (A : QUEAlgebra k g) :
    A.antipode 0 = (HopfAlgebra.antipode k :
      UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g) := by
  have h := congrFun A.antipode_left 0
  simp only [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Pi.single_eq_same, A.mul_zero, A.unit_zero,
    (show A.comul 0 = Coalgebra.comul from A.comul_zero),
    (show A.counit 0 = Coalgebra.counit from A.counit_zero)] at h
  have h' : WithConv.toConv (A.antipode 0) *
      WithConv.toConv (LinearMap.id :
        UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g) = 1 :=
    congrArg WithConv.toConv h
  exact WithConv.toConv_injective (left_inv_eq_right_inv h' LinearMap.id_mul_antipode)

/-- The comultiplication of a QUE algebra is cocommutative modulo `h`. -/
theorem comm_comul_zero (A : QUEAlgebra k g) (a : UniversalEnvelopingAlgebra k g) :
    TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
      (A.comul 0 a) = A.comul 0 a := by
  rw [show A.comul 0 = Coalgebra.comul from A.comul_zero]
  exact Coalgebra.comm_comul k a

/-- For a series `X` with constant term `x`, the term of index `1` of `Δ(X) - Δᵒᵖ(X)` is the
cobracket of the QUE algebra at `x`, so it is the same for every lift of `x`. -/
theorem coeff_one_comul_sub_comm (A : QUEAlgebra k g) (X : ℕ → UniversalEnvelopingAlgebra k g)
    (x : g)
    (hX : X 0 = UniversalEnvelopingAlgebra.ι k x) :
    (∑ p ∈ Finset.antidiagonal 1, A.comul p.1 (X p.2)) -
        TensorProduct.comm k _ _ (∑ p ∈ Finset.antidiagonal 1, A.comul p.1 (X p.2)) =
      A.cobracket x := by
  simp [Finset.Nat.antidiagonal_succ, comm_comul_zero, QUEAlgebra.cobracket, hX]

end StandardForms.LieQuantization

end
