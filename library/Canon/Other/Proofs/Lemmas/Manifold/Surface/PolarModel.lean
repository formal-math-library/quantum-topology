import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Turns and a reflection of the plane in polar coordinates

A turn of the plane adds to the angle and the reflection in the first axis changes its sign.
-/

noncomputable section

namespace Canon

/-- The turn of the plane by `θ` full turns. -/
def polarRotation (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    ((rotation (Circle.exp (2 * Real.pi * θ))).trans Complex.orthonormalBasisOneI.repr)

/-- The reflection of the plane in the first axis. -/
def polarReflection : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    (Complex.conjLIE.trans Complex.orthonormalBasisOneI.repr)

/-- A turn adds to the angle. -/
lemma polarRotation_turnPolar (θ t r : ℝ) :
    polarRotation θ (turnPolar (t, r)) = turnPolar (t + θ, r) := by
  simp only [polarRotation, turnPolar, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, rotation_apply, Circle.coe_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The reflection changes the sign of the angle. -/
lemma polarReflection_turnPolar (t r : ℝ) :
    polarReflection (turnPolar (t, r)) = turnPolar (-t, r) := by
  simp [polarReflection, turnPolar, ← Complex.exp_conj, map_ofNat]

/-- The reflection reverses the sense of rotation. -/
lemma det_polarReflection : LinearMap.det polarReflection.toLinearEquiv.toLinearMap = -1 := by
  rw [← Complex.det_conjLIE, ← LinearMap.det_conj
    (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) Complex.orthonormalBasisOneI.repr.toLinearEquiv]
  rfl

end Canon
