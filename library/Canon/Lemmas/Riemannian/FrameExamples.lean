/-
Vector fields on `ℝ³` for the tests of the frame formulas: the radial field and a rotation field,
with their covariant derivatives for the flat connection in the standard frame.
-/
import Canon.Lemmas.Riemannian.HorosphericalFrame
import Canon.Lemmas.Riemannian.TwistConnection

/-!
# Fields on `ℝ³` in the standard frame

* `Riemannian.radialField`, `Riemannian.rotationField`: the fields `y ↦ y` and
  `y ↦ (-y₁, y₀, 0)`, with the components of their covariant derivatives for the flat
  connection in the standard frame.
* `Riemannian.sum_smul_scaledFrame_one_apply`: the coordinates of a combination of the standard
  frame fields.
* `Riemannian.flatMetric_inner_christoffelConn`: the same components for a connection with
  Christoffel symbols; `Riemannian.flatMetric_inner_conn_radialField_smul`: the ones of the radial
  field in the frame `c ∂₀, c ∂₁, c ∂₂`; `Riemannian.swapFrame_eq_scaledFrame`: the frame
  `∂₀, ∂₂, ∂₁` in terms of the standard one.
* `Riemannian.not_mdifferentiableAt_add_absField`: a field that is not differentiable at the
  origin and does not vanish there.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

/-- A combination `∑ i, a i • ∂_{i+2}` of the coordinate vectors of `ℝ³` has coordinates
`(a 1, a 2, a 0)`. -/
theorem sum_smul_single_add_two (a : Fin 3 → ℝ) :
    ∑ i : Fin 3, a i • (EuclideanSpace.single (i + 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[a 1, a 2, a 0] := by
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- The `k`-th coordinate of a combination `∑ i, a i • ∂_{σ i}` of the standard frame fields. -/
theorem sum_smul_scaledFrame_one_apply (a : Fin 3 → ℝ) (σ : Fin 3 → Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    EuclideanSpace.proj k (∑ i : Fin 3, a i • scaledFrame (fun _ _ ↦ 1) (σ i) x) =
      ∑ i : Fin 3, if σ i = k then a i else 0 := by
  have key : EuclideanSpace.proj k (∑ i : Fin 3, a i • ((1 : ℝ) •
      (EuclideanSpace.single (σ i) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))) =
      ∑ i : Fin 3, if σ i = k then a i else 0 := by
    simp [eq_comm]
  exact key

/-- The flat connection `∇_v X = dX(v)`: the connection with vanishing Christoffel symbols. -/
theorem christoffelConn_zero_apply (X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace (𝓡 3) x) :
    christoffelConn 0 X x v = fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x v :=
  (christoffelConn_apply 0 X x v).trans
    (add_zero (fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x v))

/-- The flat inner product of a tangent vector of `ℝ³` with a field of the standard frame is a
coordinate of the vector. -/
theorem flatMetric_inner_scaledFrame_one (x w : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x w (scaledFrame (fun _ _ ↦ 1) k x) = w k := by
  have key : inner ℝ w ((1 : ℝ) • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      w k := by
    rw [one_smul, EuclideanSpace.inner_single_right]
    simp
  exact key

/-- The radial vector field `X(y) = y` of `ℝ³`. -/
def radialField : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y := fun y ↦ y

/-- The radial field is differentiable. -/
theorem mdifferentiableAt_radialField (x : EuclideanSpace ℝ (Fin 3)) :
    MDiffAt (T% radialField) x :=
  mdifferentiableAt_section_iff.mpr differentiableAt_id

/-- For the flat connection, `∇_{∂_i} X · ∂_k` is `1` for `i = k` and `0` otherwise when `X` is
the radial field: `∇X` is the identity. -/
theorem flatMetric_inner_conn_radialField (x : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
        (christoffelConn 0 radialField x (scaledFrame (fun _ _ ↦ 1) i x))
        (scaledFrame (fun _ _ ↦ 1) k x) = if i = k then 1 else 0 := by
  have key : (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x
      ((1 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))) k =
      if i = k then 1 else 0 := by
    rw [fderiv_fun_id]
    simp [eq_comm]
  exact (flatMetric_inner_scaledFrame_one x _ k).trans
    ((congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k)
      (christoffelConn_zero_apply radialField x _)).trans key)

/-- The linear map `y ↦ (-y₁, y₀, 0)` of `ℝ³`: the velocity of the rotation about the third
axis. -/
def rotationMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single 1 (1 : ℝ))
    - (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

/-- The rotation field `X(y) = (-y₁, y₀, 0)` about the third axis. -/
def rotationField : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y :=
  fun y ↦ rotationMap y

/-- The rotation field is differentiable. -/
theorem mdifferentiableAt_rotationField (x : EuclideanSpace ℝ (Fin 3)) :
    MDiffAt (T% rotationField) x :=
  mdifferentiableAt_section_iff.mpr rotationMap.differentiableAt

/-- For the flat connection, the numbers `∇_{∂_i} X · ∂_k` of the rotation field: `1` for
`(i, k) = (0, 1)`, `-1` for `(1, 0)` and `0` otherwise. -/
theorem flatMetric_inner_conn_rotationField (x : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
        (christoffelConn 0 rotationField x (scaledFrame (fun _ _ ↦ 1) i x))
        (scaledFrame (fun _ _ ↦ 1) k x) =
      (![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) i k := by
  have key : (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ rotationMap y) x
      ((1 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))) k =
      (![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) i k := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ rotationMap y) = ⇑rotationMap from rfl,
      ContinuousLinearMap.fderiv]
    fin_cases i <;> fin_cases k <;> simp [rotationMap]
  exact (flatMetric_inner_scaledFrame_one x _ k).trans
    ((congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k)
      (christoffelConn_zero_apply rotationField x _)).trans key)

/-! ### Other connections and other frames -/

/-- For the connection of flat `ℝ³` with Christoffel symbols `Γ`, the number `∇_{∂_i} X · ∂_k` is
the one of the flat connection plus the `k`-th coordinate of `Γ(∂_i, X)`. -/
theorem flatMetric_inner_christoffelConn
    (Γ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (X : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x) (x : EuclideanSpace ℝ (Fin 3))
    (i k : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
        (christoffelConn Γ X x (scaledFrame (fun _ _ ↦ 1) i x))
        (scaledFrame (fun _ _ ↦ 1) k x) =
      (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
          (christoffelConn 0 X x (scaledFrame (fun _ _ ↦ 1) i x))
          (scaledFrame (fun _ _ ↦ 1) k x)
        + Γ x (EuclideanSpace.single i (1 : ℝ)) (X x) k := by
  have hL : (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
      (christoffelConn Γ X x (scaledFrame (fun _ _ ↦ 1) i x)) (scaledFrame (fun _ _ ↦ 1) k x) =
      (fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x
          ((1 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
        + Γ x ((1 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) (X x)) k :=
    (flatMetric_inner_scaledFrame_one x _ k).trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k) (christoffelConn_apply Γ X x _))
  have hR : (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
      (christoffelConn 0 X x (scaledFrame (fun _ _ ↦ 1) i x)) (scaledFrame (fun _ _ ↦ 1) k x) =
      (fderiv ℝ (fun y ↦ (X y : EuclideanSpace ℝ (Fin 3))) x
          ((1 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))) k :=
    (flatMetric_inner_scaledFrame_one x _ k).trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k) (christoffelConn_zero_apply X x _))
  rw [hL, hR, one_smul]
  rfl

/-- For the flat connection and the fields `c ∂₀, c ∂₁, c ∂₂`, the number `∇_{c ∂_i} X · c ∂_k`
of the radial field `X` is `c²` for `i = k` and `0` otherwise. -/
theorem flatMetric_inner_conn_radialField_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i k : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x
        (christoffelConn 0 radialField x (scaledFrame (fun _ _ ↦ c) i x))
        (scaledFrame (fun _ _ ↦ c) k x) = if i = k then c ^ 2 else 0 := by
  have key : inner ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x
      (c • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))))
      (c • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      if i = k then c ^ 2 else 0 := by
    rw [fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
    by_cases hik : i = k
    · subst hik
      simp [sq]
    · simp [hik]
  exact (congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦
      inner ℝ w (c • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))))
    (christoffelConn_zero_apply radialField x _)).trans key

/-- The fields `∂₀, ∂₂, ∂₁` are fields of the standard frame, in another order. -/
theorem swapFrame_eq_scaledFrame (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    swapFrame i x = scaledFrame (fun _ _ ↦ 1) (Equiv.swap (1 : Fin 3) 2 i) x :=
  (one_smul ℝ (EuclideanSpace.single (Equiv.swap (1 : Fin 3) 2 i) (1 : ℝ) :
    EuclideanSpace ℝ (Fin 3))).symm

/-- The field `∂₀ + |y₀| ∂₀` on `ℝ³`, which takes the value `∂₀` at the origin, is not
differentiable there. -/
theorem not_mdifferentiableAt_add_absField :
    ¬ MDiffAt (T% (fun y ↦ scaledFrame (fun _ _ ↦ 1) 0 y + absField y))
      (0 : EuclideanSpace ℝ (Fin 3)) := by
  intro h
  refine not_mdifferentiableAt_absField (mdifferentiableAt_section_iff.mpr ?_)
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
        + |y 0| • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0 :=
    mdifferentiableAt_section_iff.mp h
  have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      |y 0| • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0 := by
    have h3 := h1.sub_const ((1 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    simpa only [add_sub_cancel_left] using h3
  exact h2

end Riemannian
