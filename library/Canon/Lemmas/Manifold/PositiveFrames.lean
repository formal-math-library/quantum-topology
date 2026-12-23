/-
Tuples of vectors of Euclidean space with positive determinant, and their rotation loops.
-/
import Canon.Lemmas.LinearAlgebra.PlaneRotation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Positive frames of Euclidean space

The tuples `(w_0, …, w_{n-1})` of vectors of `ℝⁿ` whose determinant in the standard basis is
positive form a subspace of `(ℝⁿ)ⁿ`, a copy of the group of matrices of positive determinant.
Turning the plane of two vectors of such a tuple by the points of the unit circle gives a loop
of positive frames, the model of the rotation loops of the oriented frame bundle of a manifold.

## Main definitions

* `Manifold.ClosedBall.PositiveFrames n`: the tuples of `n` vectors of `ℝⁿ` with positive
  determinant.
* `Manifold.ClosedBall.PositiveFrames.rotate w i j z`: the tuple `w` with its `i`-th and `j`-th
  vectors turned by the point `z` of the circle.
* `Manifold.ClosedBall.PositiveFrames.rotationLoop w i j h`: the loop `z ↦ rotate w i j z` of
  positive frames.
-/

open Module

noncomputable section

namespace Manifold

namespace ClosedBall

/-- The tuples of `n` vectors of `ℝⁿ` with positive determinant in the standard basis. -/
def PositiveFrames (n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin n)) :=
  {w | 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w}

namespace PositiveFrames

variable {n : ℕ}

/-- The tuple obtained from `w` by turning the plane of its `i`-th and `j`-th vectors by the
point `z` of the unit circle, from the `i`-th towards the `j`-th vector: the `i`-th vector
becomes `(Re z) w_i + (Im z) w_j`, the `j`-th becomes `-(Im z) w_i + (Re z) w_j`, and the
others stay. -/
def rotate (w : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) (z : Circle) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  fun k => if k = i then (z : ℂ).re • w i + (z : ℂ).im • w j
    else if k = j then -(z : ℂ).im • w i + (z : ℂ).re • w j
    else w k

theorem rotate_one (w : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    rotate w i j 1 = w := by
  funext k
  unfold rotate
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · rfl

/-- Turning a plane of a tuple of positive determinant gives a tuple of positive
determinant. -/
theorem rotate_mem {w : Fin n → EuclideanSpace ℝ (Fin n)} (hw : w ∈ PositiveFrames n)
    (i j : Fin n) (h : i ≠ j) (z : Circle) : rotate w i j z ∈ PositiveFrames n := by
  have hb : IsUnit ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w) :=
    isUnit_iff_ne_zero.2 (ne_of_gt hw)
  have hli := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det (v := w)).2 hb
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := Module.Basis.mk hli.1 hli.2.ge
  have hbw : ∀ k, b k = w k := fun k => by simp [b]
  have hrot : rotate w i j z = fun k => PlaneRotation.toLinearEquiv b i j h z (w k) := by
    funext k
    unfold rotate
    split_ifs with h1 h2
    · subst h1
      rw [← hbw k, ← hbw j, PlaneRotation.toLinearEquiv_apply_left]
    · subst h2
      rw [← hbw k, ← hbw i, PlaneRotation.toLinearEquiv_apply_right]
    · rw [← hbw k, PlaneRotation.toLinearEquiv_apply_of_ne b i j h z h1 h2]
  change 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (rotate w i j z)
  rw [hrot]
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    PlaneRotation.toLinearEquiv b i j h z
  change 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (⇑L ∘ w)
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_comp L w]
  exact mul_pos (PlaneRotation.det_toLinearEquiv_pos b i j h z) hw

theorem continuous_rotate (w : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Continuous (rotate w i j) := by
  refine continuous_pi fun k => ?_
  have h1 : Continuous fun z : Circle => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have h2 : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  unfold rotate
  split_ifs
  · exact (h1.smul continuous_const).add (h2.smul continuous_const)
  · exact (h2.neg.smul continuous_const).add (h1.smul continuous_const)
  · exact continuous_const

/-- The **rotation loop** of the positive frame `w` in the plane of its `i`-th and `j`-th
vectors (`i ≠ j`): the closed curve `z ↦ rotate w i j z` of positive frames, which starts at
`w` for `z = 1` and turns the plane once around. -/
def rotationLoop (w : PositiveFrames n) (i j : Fin n) (h : i ≠ j) :
    C(Circle, PositiveFrames n) where
  toFun z := ⟨rotate w.1 i j z, rotate_mem w.2 i j h z⟩
  continuous_toFun := (continuous_rotate w.1 i j).subtype_mk _

@[simp]
theorem coe_rotationLoop (w : PositiveFrames n) (i j : Fin n) (h : i ≠ j) (z : Circle) :
    (rotationLoop w i j h z : Fin n → EuclideanSpace ℝ (Fin n)) = rotate w.1 i j z := rfl

theorem rotationLoop_one (w : PositiveFrames n) (i j : Fin n) (h : i ≠ j) :
    rotationLoop w i j h 1 = w :=
  Subtype.ext (rotate_one w.1 i j)

end PositiveFrames

end ClosedBall

end Manifold
