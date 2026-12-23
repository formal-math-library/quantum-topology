/-
Charts of the product of a line and a framed three-manifold.
-/
import Canon.Lemmas.Manifold.SignedZeros.Homotopy
import Canon.Lemmas.SeibergWitten.SpinorFlow.Basic

/-!
# Zeros of paths of spinors

A path of spinors on a framed three-manifold is a function on the product with a line, with values
in the quaternions. Its zeros are counted with signs, in charts that keep the orientation of the
product.

## Main definitions

* `SeibergWitten.SpinorFlow.frameChart`: charts of the three-manifold in which the frame is
  positive.
* `SeibergWitten.SpinorFlow.cylinderChart`: charts of the product.
* `SeibergWitten.SpinorFlow.HasPathZeros`: the number of zeros of a path of spinors.
-/

open InstantonFloer.Closed (OrientedFrame)
open Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The linear map which carries the frame at `y` to the standard basis. -/
def frameEquiv (y : M) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((show Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) from
    e.isFrame.toBasisAt (mem_univ y)).equiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (Equiv.refl (Fin 3))).toContinuousLinearEquiv

/-- The chart at `y` in which the frame is the standard basis at `y`, on the part where the frame is
positive. -/
def frameChart (y : M) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
  ((chartAt (EuclideanSpace ℝ (Fin 3)) y).transHomeomorph (frameEquiv e y).toHomeomorph).restr
    {z | 0 < (Matrix.of fun i j => frameEquiv e y
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (chartAt (EuclideanSpace ℝ (Fin 3)) y) z
        (e.toFun j z)) i).det}

/-- The charts of the product of a line and the three-manifold. -/
def cylinderChart (p : ℝ × M) : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (OpenPartialHomeomorph.refl ℝ).prod (frameChart e p.2)

/-- The number of zeros of the path of spinors `φ s`, for `0 < s < 1`, is `n`: the directions of the
line and of the frame are compared with `1, i, j, k`. -/
def HasPathZeros (φ : ℝ → M → ℍ[ℝ]) (n : ℤ) : Prop :=
  SignedZeros.HasZeroNumber (cylinderChart e) (Ioo 0 1 ×ˢ univ)
    (fun p => ((φ p.1 p.2).re, !₂[(φ p.1 p.2).imI, (φ p.1 p.2).imJ, (φ p.1 p.2).imK])) n

end SeibergWitten.SpinorFlow
