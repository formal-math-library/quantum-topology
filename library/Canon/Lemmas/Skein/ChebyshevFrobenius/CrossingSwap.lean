/-
The half turn of the standard crossing.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# The half turn of the standard crossing

The half turn `Skein.KCF.crossingSwap` of `ℝ³` about the diagonal of the plane `z = 0` sends
`(x, y, z)` to `(y, x, -z)`.  It is an oriented coordinate ball of `ℝ³` which maps the standard
cube onto itself; it is the symmetry which exchanges the two bands of a standard crossing.

## Main definitions and statements

* `Skein.KCF.crossingSwap`: the half turn `(x, y, z) ↦ (y, x, -z)`.
* `Skein.KCF.isOrientedBall_crossingSwap`: it is an oriented coordinate ball of `ℝ³`.
* `Skein.KCF.image_crossingSwap_standardBall`: it maps the standard cube onto itself.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

/-- The half turn of `ℝ³` about the diagonal of the plane `z = 0`: it sends `(x, y, z)` to
`(y, x, -z)`. -/
def crossingSwap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 1, p 0, -p 2]

/-- The first coordinate of `crossingSwap p` is the second coordinate of `p`. -/
@[simp]
theorem crossingSwap_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : crossingSwap p 0 = p 1 := rfl

/-- The second coordinate of `crossingSwap p` is the first coordinate of `p`. -/
@[simp]
theorem crossingSwap_apply_one (p : EuclideanSpace ℝ (Fin 3)) : crossingSwap p 1 = p 0 := rfl

/-- The third coordinate of `crossingSwap p` is the opposite of the third coordinate of `p`. -/
@[simp]
theorem crossingSwap_apply_two (p : EuclideanSpace ℝ (Fin 3)) : crossingSwap p 2 = -p 2 := rfl

/-- The half turn is an involution. -/
@[simp]
theorem crossingSwap_crossingSwap (p : EuclideanSpace ℝ (Fin 3)) :
    crossingSwap (crossingSwap p) = p := by
  ext i
  fin_cases i <;> simp [crossingSwap]

/-- The half turn is smooth. -/
theorem contDiff_crossingSwap : ContDiff ℝ ∞ crossingSwap := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hp 1
  · exact hp 0
  · exact (hp 2).neg

/-- The derivative of the half turn, in coordinates. -/
theorem fderiv_crossingSwap_apply (x v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ crossingSwap x v i = ![v 1, v 0, -v 2] i := by
  have hd : DifferentiableAt ℝ crossingSwap x := contDiff_crossingSwap.differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique (hp 1))
    simpa using h3
  · have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique (hp 0))
    simpa using h3
  · have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (h1.unique (hp 2).neg)
    simpa using h3

/-- The half turn maps the standard ball into itself. -/
theorem crossingSwap_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    crossingSwap p ∈ standardBall := by
  intro i
  fin_cases i
  · exact hp 1
  · exact hp 0
  · simpa using hp 2

/-- The half turn maps the standard ball onto itself. -/
theorem image_crossingSwap_standardBall : crossingSwap '' standardBall = standardBall := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact crossingSwap_mem_standardBall hq
  · intro hp
    exact ⟨crossingSwap p, crossingSwap_mem_standardBall hp, crossingSwap_crossingSwap p⟩

/-- The half turn is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_crossingSwap :
    IsOrientedBall (Manifold.Orientation.euclidean 3) crossingSwap := by
  refine ⟨contDiff_crossingSwap.contMDiff, fun x => ?_,
    (Function.LeftInverse.injective crossingSwap_crossingSwap).injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ crossingSwap x (EuclideanSpace.single j (1 : ℝ))) =
      !![0, 1, 0; 1, 0, 0; 0, 0, -1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_crossingSwap_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
  simp

end Skein.KCF
