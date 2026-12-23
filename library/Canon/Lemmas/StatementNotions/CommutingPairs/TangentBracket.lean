/-
Matrices of tangent vectors with coefficients in an algebra.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.TangentMatrix
import Mathlib.Algebra.Lie.BaseChange

/-!
# Tangent vectors with coefficients

The matrix of a tangent vector with coefficients in an algebra determines the tangent vector. It
turns brackets into commutators and the adjoint action of a complex point into the conjugation by
its matrix.

## Main results

* `StatementNotions.CommutingPairs.tangentMatrix_injective`
* `StatementNotions.CommutingPairs.tangentMatrix_lie`
* `StatementNotions.CommutingPairs.tangentMatrix_adjoint`
-/

noncomputable section

open AffineGroup HopfAlgebra TensorProduct

namespace StatementNotions.CommutingPairs

variable {N : ℕ} {H R : Type*} [CommRing H] [HopfAlgebra ℂ H] [CommRing R] [Algebra ℂ R]
  {c : Fin N → Fin N → H}

/-- Matrices of tangent vectors arise from those with complex coefficients. -/
theorem tangentMatrix_eq (a : R ⊗[ℂ] PointDerivation ℂ H) : tangentMatrix c a =
    (matrixEquivTensor (Fin N) ℂ R).symm ((derivationMatrix c).lTensor R a) := by
  induction a with
  | zero => ext; simp [tangentMatrix, value]
  | tmul r ξ => rw [tangentMatrix_tmul]; rfl
  | add a b ha hb =>
    rw [map_add, map_add, ← ha, ← hb]
    ext
    simp [tangentMatrix, value]

/-- A tangent vector with coefficients is known from its matrix. -/
theorem tangentMatrix_injective
    (hgen : Algebra.adjoin ℂ (Set.range fun p : Fin N × Fin N ↦ c p.1 p.2) = ⊤) :
    Function.Injective (tangentMatrix c : R ⊗[ℂ] PointDerivation ℂ H → _) := fun a b h ↦ by
  rw [tangentMatrix_eq, tangentMatrix_eq] at h
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (derivationMatrix_injective hgen)
    ((matrixEquivTensor (Fin N) ℂ R).symm.injective h)

/-- The bracket of complex tangent vectors is the commutator of their matrices. -/
theorem derivationMatrix_lie (hc : FDComod.IsComatrix (k := ℂ) c) (ξ η : PointDerivation ℂ H) :
    derivationMatrix c ⁅ξ, η⁆ = derivationMatrix c ξ * derivationMatrix c η -
      derivationMatrix c η * derivationMatrix c ξ := by
  ext i j
  simp [derivationMatrix, PointDerivation.toForm_lie, LinearMap.convMul_apply, hc.1,
    Matrix.mul_apply]

/-- **The bracket is the commutator of matrices.** -/
theorem tangentMatrix_lie (hc : FDComod.IsComatrix (k := ℂ) c)
    (a b : R ⊗[ℂ] PointDerivation ℂ H) : tangentMatrix c ⁅a, b⁆ =
      tangentMatrix c a * tangentMatrix c b - tangentMatrix c b * tangentMatrix c a := by
  simp only [tangentMatrix_eq, ← map_mul, ← map_sub]
  congr 1
  induction a with
  | zero => rw [show ⁅(0 : R ⊗[ℂ] PointDerivation ℂ H), b⁆ = 0 from zero_lie b]; simp
  | add x y hx hy =>
    rw [show ⁅x + y, b⁆ = ⁅x, b⁆ + ⁅y, b⁆ from add_lie x y b, map_add, hx, hy, map_add]
    noncomm_ring
  | tmul r ξ =>
    induction b with
    | zero =>
      rw [show ⁅r ⊗ₜ[ℂ] ξ, (0 : R ⊗[ℂ] PointDerivation ℂ H)⁆ = 0 from lie_zero (r ⊗ₜ[ℂ] ξ)]
      simp
    | add x y hx hy =>
      rw [show ⁅r ⊗ₜ[ℂ] ξ, x + y⁆ = ⁅r ⊗ₜ[ℂ] ξ, x⁆ + ⁅r ⊗ₜ[ℂ] ξ, y⁆ from lie_add (r ⊗ₜ[ℂ] ξ) x y,
        map_add, hx, hy, map_add]
      noncomm_ring
    | tmul s η =>
      simp [LieAlgebra.ExtendScalars.bracket_tmul, derivationMatrix_lie hc, tmul_sub, mul_comm s r]

/-- **The adjoint action of a complex point is the conjugation by its matrix.** -/
theorem tangentMatrix_adjoint (hc : FDComod.IsComatrix (k := ℂ) c) (s : Points ℂ H ℂ)
    (a : R ⊗[ℂ] PointDerivation ℂ H) :
    tangentMatrix c ((PointDerivation.adjoint s.hom).lTensor R a) =
      (pointMatrix c s).map (algebraMap ℂ R) * tangentMatrix c a *
        (pointMatrix c s⁻¹).map (algebraMap ℂ R) := by
  have h (M : Matrix (Fin N) (Fin N) ℂ) : M.map (algebraMap ℂ R) =
      (matrixEquivTensor (Fin N) ℂ R).symm (1 ⊗ₜ M) := by simp
  simp only [h, tangentMatrix_eq, ← map_mul]
  congr 1
  induction a with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
  | tmul r ξ => simp [derivationMatrix_adjoint hc]

end StatementNotions.CommutingPairs

end
