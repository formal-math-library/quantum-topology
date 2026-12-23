import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.TorsorTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Mathlib.Algebra.DualNumber

/-!
# Families of torsors and torsors with connection

For an algebra `R` and a class of points of the de Rham prestack of the line, a family gives a
locally trivial torsor over `R ⊗ z.alg` for each point `z`, functorially: the sections of the
classifying stack over the points, valued in `R`-algebras. For a chart point `τ`, a torsor with
connection on the chart is one over `R ⊗ τ.alg` with an equivariant derivation that kills `R` and
takes the coordinate to one.
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open scoped TensorProduct

universe u

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

open _root_.HopfAlgebra

/-- A derivation of `A` as a derivation of `R ⊗ A` killing `R`. -/
def baseDerivation {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R] {A : Type u}
    [CommRing A] [Algebra k A] (D : Derivation k A A) : Derivation k (R ⊗[k] A) (R ⊗[k] A) :=
  Derivation.mk' ((D : A →ₗ[k] A).lTensor R) fun x y ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      simp only [add_mul, map_add, smul_eq_mul, mul_add] at hx hx' ⊢; rw [hx, hx']; ring
    | tmul r a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        simp only [mul_add, map_add, smul_eq_mul, add_mul] at hy hy' ⊢; rw [hy, hy']; ring
      | tmul r' a' =>
        simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add]
        rw [mul_comm r' r]

/-- The value on a pure tensor. -/
@[simp]
theorem baseDerivation_tmul {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    {A : Type u} [CommRing A] [Algebra k A] (D : Derivation k A A) (r : R) (a : A) :
    baseDerivation R D (r ⊗ₜ a) = r ⊗ₜ D a :=
  rfl

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

end
