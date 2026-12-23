/-
The generic fibre of the adjoint bundle as a Lie algebra with lattices.
-/
import Canon.Lemmas.MainEquivalence.Connected.Vertical
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TransferInstance

/-!
# The generic fibre of the adjoint bundle

The adjoint bundle of a torsor on a two-chart curve over `K` is at the generic point a Lie algebra
over the field of functions: that of the vertical derivations of the generic torsor.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.fibreEquivVertical`: the vectors as derivations.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)}
  {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F}

/-- A vector of the generic fibre of the adjoint bundle as a vertical derivation. -/
def fibreEquivVertical : T.Fibre ψ (adjointCoeff e) ≃ₗ[F] (T.generic ψ).vertical :=
  AffineTorsor.rowsEquivVertical e (T.generic ψ)

instance : LieRing (T.Fibre ψ (adjointCoeff e)) :=
  fibreEquivVertical.toAddEquiv.lieRing

instance : LieAlgebra F (T.Fibre ψ (adjointCoeff e)) :=
  (fibreEquivVertical (T := T) (ψ := ψ) (e := e)).lieAlgebra

/-- The bracket of vertical derivations. -/
theorem fibreEquivVertical_lie (v w : T.Fibre ψ (adjointCoeff e)) :
    fibreEquivVertical ⁅v, w⁆ = ⁅fibreEquivVertical v, fibreEquivVertical w⁆ :=
  fibreEquivVertical.apply_symm_apply _

end ClassicalLanglands.BunG.TwoChartTorsor
