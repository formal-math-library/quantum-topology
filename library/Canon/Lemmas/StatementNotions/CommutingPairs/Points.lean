/-
Matrices of points and of tangent vectors of an affine group.
-/
import Canon.CharacterStack.Points
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.StatementNotions.CommutingPairs.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Matrices of points

A matrix of functions on an affine group gives a matrix for every point and for every tangent vector
at the unit.  Over an algebra of finite dimension a matrix is a linear map over `ℂ`, and it is
semisimple when this map is.  Two points fix a subalgebra of the Lie algebra.

## Main definitions

* `StatementNotions.CommutingPairs.pointMatrix`, `tangentMatrix`: the matrices.
* `StatementNotions.CommutingPairs.IsSemisimpleMatrix`: semisimple matrices over an algebra.
* `StatementNotions.CommutingPairs.fixedLie`: the tangent vectors that two points fix.
* `StatementNotions.CommutingPairs.torusPoints`: the points of a torus.
* `StatementNotions.CommutingPairs.IsFixedTorus`: the maximal tori that two points fix.
-/

noncomputable section

open AffineGroup HopfAlgebra TensorProduct

namespace StatementNotions.CommutingPairs

variable {N : ℕ} {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]

/-- The matrix of a point. -/
def pointMatrix (c : Fin N → Fin N → H) (x : Points ℂ H R) : Matrix (Fin N) (Fin N) R :=
  (Matrix.of c).map x.hom

/-- The matrix of a tangent vector with coefficients in an algebra. -/
def tangentMatrix (c : Fin N → Fin N → H) (a : R ⊗[ℂ] PointDerivation ℂ H) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ value ((PointDerivation.toForm ℂ H).flip (c i j)) a

/-- A matrix over an algebra is *semisimple* when it is so as a linear map over `ℂ`. -/
def IsSemisimpleMatrix (M : Matrix (Fin N) (Fin N) R) : Prop :=
  Module.End.IsSemisimple (M.mulVecLin.restrictScalars ℂ)

/-- The tangent vectors that two points fix. -/
def fixedLie (s t : Points ℂ H ℂ) : LieSubalgebra ℂ (PointDerivation ℂ H) where
  carrier := {ξ | PointDerivation.adjoint s.hom ξ = ξ ∧ PointDerivation.adjoint t.hom ξ = ξ}
  add_mem' {ξ η} hξ hη := ⟨by rw [map_add, hξ.1, hη.1], by rw [map_add, hξ.2, hη.2]⟩
  zero_mem' := ⟨map_zero _, map_zero _⟩
  smul_mem' z ξ hξ := ⟨by rw [map_smul, hξ.1], by rw [map_smul, hξ.2]⟩
  lie_mem' hξ hη := ⟨by rw [PointDerivation.adjoint_bracket, hξ.1, hη.1],
    by rw [PointDerivation.adjoint_bracket, hξ.2, hη.2]⟩

variable {X : Type*} [AddCommGroup X]

/-- The points of a torus as points of the group. -/
def torusPoints (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X) :
    Points ℂ (AddMonoidAlgebra ℂ X) R →* Points ℂ H R where
  toFun τ := .of (τ.hom.comp (φ : H →ₐ[ℂ] AddMonoidAlgebra ℂ X))
  map_one' := Points.ext fun f ↦ by simp
  map_mul' τ τ' := WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib τ τ' φ)

/-- A *maximal torus that two points fix*: its Lie algebra is its own centraliser in the Lie algebra
of the tangent vectors that the points fix. -/
structure IsFixedTorus (s t : Points ℂ H ℂ) (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X) : Prop where
  surjective : Function.Surjective φ
  map_mem : ∀ x, PointDerivation.map φ x ∈ fixedLie s t
  mem_range : ∀ ξ ∈ fixedLie s t, (∀ x, ⁅PointDerivation.map φ x, ξ⁆ = 0) →
    ξ ∈ (PointDerivation.map φ).range

end StatementNotions.CommutingPairs

end
