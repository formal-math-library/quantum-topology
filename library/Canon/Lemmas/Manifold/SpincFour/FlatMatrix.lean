/-
The quaternion matrices of four-space.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Clifford matrices of four-space

Four-space acts from `ℂ²` to `ℂ²` by the quaternions `v₀ + v₁ I + v₂ J - v₃ K`, where
`I = diag(i, -i)`, `J` is a rotation by a right angle and `K = I J`.  These are the matrices of
the product spin-c structure of the flat four-torus; this file does not use that notion.

## Main results

* `Manifold.SpincStructureFour.flatMatrix`: the matrices.
* `Manifold.SpincStructureFour.conjTranspose_flatMatrix_mul`, `flatMatrix_orientation`,
  `contMDiff_flatMatrix`: the norm, the volume element and smoothness.
-/

open Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

/-- The Clifford matrix of a vector of four-space. -/
def flatMatrix : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![(v 0 : ℂ) + v 1 * I, (v 2 : ℂ) - v 3 * I; -(v 2 : ℂ) - v 3 * I, v 0 - v 1 * I]
  map_add' v w := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' r v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The value of the Clifford matrix. -/
theorem flatMatrix_apply (v : EuclideanSpace ℝ (Fin 4)) :
    flatMatrix v =
      !![(v 0 : ℂ) + v 1 * I, (v 2 : ℂ) - v 3 * I; -(v 2 : ℂ) - v 3 * I, v 0 - v 1 * I] :=
  rfl

/-- The matrix of a vector is unitary up to the factor `|v|²`. -/
theorem conjTranspose_flatMatrix_mul (v : EuclideanSpace ℝ (Fin 4)) :
    (flatMatrix v)ᴴ * flatMatrix v = ((inner ℝ v v : ℝ) : ℂ) • 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [flatMatrix_apply, Matrix.mul_apply, Complex.ext_iff, pow_two] <;>
    constructor <;> ring

/-- The part of `γ(u)ᴴ γ(v)` that is alternating in the two vectors. -/
def flatBivector (u v : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (flatMatrix u)ᴴ * flatMatrix v - ((inner ℝ u v : ℝ) : ℂ) • 1

set_option maxHeartbeats 2000000 in
/-- The product of four Clifford matrices: minus the determinant, plus terms that vanish when
the vectors are orthogonal. -/
theorem flatMatrix_prod (b : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    (flatMatrix (b 0))ᴴ * flatMatrix (b 1) * (flatMatrix (b 2))ᴴ * flatMatrix (b 3) =
      ((-(Matrix.of fun i k => b k i).det : ℝ) : ℂ) • 1 +
        ((inner ℝ (b 0) (b 1) : ℝ) : ℂ) • flatBivector (b 2) (b 3) +
        ((inner ℝ (b 2) (b 3) : ℝ) : ℂ) • flatBivector (b 0) (b 1) -
        ((inner ℝ (b 0) (b 2) : ℝ) : ℂ) • flatBivector (b 1) (b 3) -
        ((inner ℝ (b 1) (b 3) : ℝ) : ℂ) • flatBivector (b 0) (b 2) +
        ((inner ℝ (b 0) (b 3) : ℝ) : ℂ) • flatBivector (b 1) (b 2) +
        ((inner ℝ (b 1) (b 2) : ℝ) : ℂ) • flatBivector (b 0) (b 3) +
        ((inner ℝ (b 0) (b 1) * inner ℝ (b 2) (b 3) - inner ℝ (b 0) (b 2) * inner ℝ (b 1) (b 3) +
          inner ℝ (b 0) (b 3) * inner ℝ (b 1) (b 2) : ℝ) : ℂ) • 1 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [flatBivector, flatMatrix_apply, Matrix.mul_apply, Complex.ext_iff, PiLp.inner_apply,
      Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, pow_succ] <;>
    constructor <;> ring

/-- The coordinate matrix of a positively oriented orthonormal basis has determinant one. -/
theorem det_of_orthonormal (b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : ∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0)
    (ho : b.orientation = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) :
    (Matrix.of fun i k => b k i).det = 1 := by
  have heq : (Matrix.of fun i k => b k i) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix b := by
    ext i k
    simp [Basis.toMatrix_apply]
  rw [heq, ← Basis.det_apply]
  exact OrthonormalBasis.det_to_matrix_orthonormalBasis_of_same_orientation
    (EuclideanSpace.basisFun (Fin 4) ℝ) (b.toOrthonormalBasis (orthonormal_iff_ite.2 hb))
    (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho.symm) |> fun h => by
      simpa using h

/-- A positive orthonormal basis has Clifford product `-1`. -/
theorem flatMatrix_orientation (b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : ∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0)
    (ho : b.orientation = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) :
    (flatMatrix (b 0))ᴴ * flatMatrix (b 1) * (flatMatrix (b 2))ᴴ * flatMatrix (b 3) = -1 := by
  rw [flatMatrix_prod b, det_of_orthonormal b hb ho]
  simp [hb]

/-- Clifford multiplication is smooth on the tangent bundle of the torus. -/
theorem contMDiff_flatMatrix (a c : Fin 2) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      fun p : TangentBundle (𝓡 4) (FlatTorus 4) => flatMatrix p.2 a c := by
  have hl : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℂ) ∞ fun v => flatMatrix v a c :=
    (LinearMap.toContinuousLinearMap
      ((Matrix.entryLinearMap ℝ ℂ a c).comp flatMatrix)).contMDiff
  refine hl.comp ?_
  intro p₀
  have h := (Bundle.contMDiffAt_totalSpace
    (f := (id : TangentBundle (𝓡 4) (FlatTorus 4) → _)) (n := ∞) (IB := 𝓡 4)
    (IM := (𝓡 4).tangent) (x₀ := p₀)).1 contMDiffAt_id
  refine h.2.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_pi_iff.1 (continuous_pi fun _ : Fin 1 =>
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : FlatTorus 4 → Type))) 0).continuousAt
    (extChartAt_source_mem_nhds (I := 𝓡 4) p₀.1)] with p hp
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L p.2)
    (FlatTorus.tangentCoordChange_eq_id (x := p.1) (y := p₀.1) (mem_extChartAt_source p.1) hp)).symm

end Manifold.SpincStructureFour
