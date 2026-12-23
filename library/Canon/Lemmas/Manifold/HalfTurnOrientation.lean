/-
The twisted frame of the half-turn manifold is positively oriented; the Hodge star in this frame.
-/
import Canon.Lemmas.Manifold.HalfTurnFrame
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Manifold.Orientation.Euclidean

/-!
# The orientation of the twisted frame of the half-turn manifold

The twisted frame `e 0, e 1, e 2` of the half-turn manifold is positive for the standard
orientation, so for the flat metric the Hodge star of a one-form `a` is the two-form with
`(⋆a) (e (i + 1), e (i + 2)) = a (e i)`.  The one-form `dx₀`, the first coordinate on every
tangent space, is dual to the field `e 0`, the direction of the screw motion.

## Main definitions

* `Manifold.HalfTurn.axisForm`: the one-form `dx₀` of the half-turn manifold.

## Main results

* `Manifold.HalfTurn.orientation_frame`: the twisted frame is positively oriented.
* `Manifold.HalfTurn.hodgeStar_one_form_apply_frame`: the Hodge star of a one-form in the
  twisted frame.
* `Manifold.HalfTurn.axisForm_apply_frame`: the form `dx₀` is dual to the field `e 0`.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace HalfTurn

/-- At every point the twisted frame of the half-turn manifold is the twisted frame of `ℝ³` at
the chosen lift of the point, or its image under the half turn. -/
theorem frame_eq_twist_or_rot (Q : HalfTurn) :
    (∀ i, frame i Q = twist i (lift Q)) ∨ ∀ i, frame i Q = rot (twist i (lift Q)) := by
  rcases isDeckLinear_mfderiv_proj (lift Q) with h | h
  · exact Or.inl fun i => by rw [frame, h]; rfl
  · exact Or.inr fun i => by rw [frame, h]; rfl

/-- The determinant of the twisted frame of the half-turn manifold in the standard basis is
one. -/
theorem det_frame (Q : HalfTurn) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (show Fin 3 → EuclideanSpace ℝ (Fin 3) from fun j => frame j Q) = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * (lift Q) 0)
  change (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    (fun j => (show EuclideanSpace ℝ (Fin 3) from frame j Q)) = 1
  rw [Basis.det_apply, Matrix.det_fin_three]
  rcases frame_eq_twist_or_rot Q with h | h
  · simp only [Basis.toMatrix_apply, h, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, twist_apply, twistMatrix]
    simp
    nlinarith
  · simp only [Basis.toMatrix_apply, h, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, rot_apply, twist_apply, twistMatrix]
    simp
    nlinarith

/-- The twisted frame of the half-turn manifold is positive for the standard orientation: at
every point its basis, in the order of the fields, has the orientation of the manifold. -/
theorem orientation_frame (Q : HalfTurn) :
    ((isLocalFrameOn_frame.toBasisAt (mem_univ Q)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      orientation.toFun Q := by
  have hB : (show Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) from
      isLocalFrameOn_frame.toBasisAt (mem_univ Q)).orientation =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos]
    have h1 : ⇑(show Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) from
        isLocalFrameOn_frame.toBasisAt (mem_univ Q)) = fun j => frame j Q :=
      funext fun j => IsLocalFrameOn.toBasisAt_coe isLocalFrameOn_frame (mem_univ Q) j
    rw [h1]
    exact (det_frame Q).symm ▸ one_pos
  rw [Basis.orientation_reindex]
  exact congrArg _ hB

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On the half-turn manifold with its flat metric and its standard orientation, the Hodge star
of a one-form `a` takes the value `a (e i)` on the pair `(e (i + 1), e (i + 2))` of fields of
the twisted frame, indices modulo three: `⋆θ⁰ = θ¹ ∧ θ²` for the dual coframe. -/
theorem hodgeStar_one_form_apply_frame
    (a : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] V) (Q : HalfTurn) (i : Fin 3) :
    hodgeStar metric orientation 2 a Q ![frame (i + 1) Q, frame (i + 2) Q] =
      a Q ![frame i Q] :=
  Manifold.hodgeStar_one_form_apply_frame metric orientation finrank_euclideanSpace_fin
    isLocalFrameOn_frame (fun Q i j => inner_frame i j Q) orientation_frame a Q i

/-- The one-form `dx₀` of the half-turn manifold: on every tangent space, which is `ℝ³`, the
first coordinate.  The half turn about the first axis fixes the first coordinate, so this is
the form whose pull-back to `ℝ³` is the differential of the first coordinate; it is closed, and
its integral along the loop of the screw motion is `1 / 2`. -/
def axisForm : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj (0 : Fin 3))

/-- The form `dx₀` is dual to the first field of the twisted frame: it takes the value one on
the field `e 0`, the direction of the screw motion, and zero on the two others. -/
theorem axisForm_apply_frame (Q : HalfTurn) (i : Fin 3) :
    axisForm Q ![frame i Q] = if i = 0 then 1 else 0 := by
  change (show EuclideanSpace ℝ (Fin 3) from frame i Q) 0 = _
  rcases frame_eq_twist_or_rot Q with h | h
  · rw [h, twist_apply, twistMatrix]
    fin_cases i <;> simp
  · rw [h, rot_apply, if_pos rfl, twist_apply, twistMatrix]
    fin_cases i <;> simp

end HalfTurn

end Manifold
