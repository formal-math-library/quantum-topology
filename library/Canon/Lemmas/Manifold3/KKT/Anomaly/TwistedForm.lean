/-
The form of a direction twisted by a connection.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.WindowIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The twisted solid angle form

An `𝔰𝔬(3)`-connection, seen as a vector valued one-form `A` acting by the cross product, twists
the solid angle form of a direction to the form of the covariant differential plus a multiple of
the component of the curvature `dA + A × A` along the direction.  It differs from the solid angle
form by the exterior derivative of that multiple of the component of `A` along the direction, and
its integral over screens is the coefficient of the graph times the squares of the curvature.

## Main definitions

* `Manifold3.KKT.cross`: the cross product.
* `Manifold3.KKT.transgressedForm`: the solid angle form plus the derivative of the component.
* `Manifold3.KKT.curvature`: the curvature.

## Main results

* `Manifold3.KKT.transgressedForm_eq`: it is the twisted form.
* `Manifold3.KKT.setIntegral_screenValue_transgressed`: its integral over screens.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Manifold3.KKT

/-- The cross product of three-space. -/
def cross : R3 →ₗ[ℝ] R3 →ₗ[ℝ] R3 :=
  LinearMap.mk₂ ℝ
    (fun x y => WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2,
      x 0 * y 1 - x 1 * y 0])
    (fun x x' y => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)

theorem cross_apply (x y : R3) : cross x y = WithLp.toLp 2
    ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0] := rfl

/-- The constant that makes the twisted form closed: minus one over the area of the sphere. -/
def anomalyConstant : ℝ := -(4 * Real.pi)⁻¹

/-- The differential of the direction `u / ‖u‖` on `ξ`. -/
def directionDeriv (u : R3) : R3 →ₗ[ℝ] R3 :=
  ‖u‖⁻¹ • LinearMap.id - (‖u‖ ^ 3)⁻¹ • (innerSL ℝ u).toLinearMap.smulRight u

theorem directionDeriv_apply (u ξ : R3) :
    directionDeriv u ξ = ‖u‖⁻¹ • ξ - ((‖u‖ ^ 3)⁻¹ * ⟪u, ξ⟫) • u := by
  simp [directionDeriv, smul_smul]

theorem inner_eq_sum (x y : R3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

open Jacobi.Convergence (tripleDet solidAngleForm_eq)

/-- The pointwise identity between the twisted form and the transgression. -/
theorem solidAngleForm_twist {u : R3} (hu : u ≠ 0) (A B ξ η : R3) :
    Manifold.solidAngleForm u ![ξ + cross A u, η + cross B u] +
        anomalyConstant * (⟪u, cross A B⟫ / ‖u‖) =
      Manifold.solidAngleForm u ![ξ, η] +
        anomalyConstant * (⟪B, directionDeriv u ξ⟫ - ⟪A, directionDeriv u η⟫) := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : ‖u‖ ^ 2 = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [directionDeriv_apply, anomalyConstant, solidAngleForm_eq, inner_sub_right,
    real_inner_smul_right]
  field_simp
  simp only [inner_eq_sum, tripleDet, cross_apply, PiLp.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  linear_combination (B 0 * ξ 0 + B 1 * ξ 1 + B 2 * ξ 2 - (A 0 * η 0 + A 1 * η 1 + A 2 * η 2) -
    (u 0 * (A 1 * B 2 - A 2 * B 1) + u 1 * (A 2 * B 0 - A 0 * B 2) +
      u 2 * (A 0 * B 1 - A 1 * B 0))) * hsq

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [AddCommGroup P] [Module ℝ P]
  {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)}

/-- The curvature of the connection with value `A` and exterior derivative `dA` at a point. -/
def curvature (A : P →ₗ[ℝ] R3) (dA : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (i : Fin 3) :
    P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  dA i + (cross.compl₁₂ A A).compr₂ (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

omit [Fintype V] [DecidableEq V] in
theorem curvature_apply (A : P →ₗ[ℝ] R3) (dA : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (i : Fin 3) (X Z : P) :
    curvature A dA i X Z = dA i X Z + cross (A X) (A Z) i := by
  simp [curvature]

/-- The form of an edge: the solid angle form plus the exterior derivative of the multiple of the
component of the connection along the direction of the edge. -/
def transgressedForm (k : ℝ) (p : V × Fin 3 → V × Fin 3) (u : V → R3) (A : P →ₗ[ℝ] R3)
    (dA : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (h : V × Fin 3) :
    P × (V → R3) →ₗ[ℝ] P × (V → R3) →ₗ[ℝ] ℝ :=
  flatEdgeForm k p u dA h +
    k • ((innerₗ R3).compl₁₂ ((directionDeriv (edgeDifference p h u)).comp
          ((edgeDifference p h).comp (LinearMap.snd ℝ P (V → R3))))
        (A.comp (LinearMap.fst ℝ P (V → R3))) -
      (innerₗ R3).compl₁₂ (A.comp (LinearMap.fst ℝ P (V → R3)))
        ((directionDeriv (edgeDifference p h u)).comp
          ((edgeDifference p h).comp (LinearMap.snd ℝ P (V → R3)))))

/-- The infinitesimal rotation of a screen by the connection. -/
def rotationShear (A : P →ₗ[ℝ] R3) (u : V → R3) : P →ₗ[ℝ] (V → R3) :=
  LinearMap.pi fun v => (cross.flip (u v)).comp A

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem rotationShear_apply (A : P →ₗ[ℝ] R3) (u : V → R3) (X : P) (v : V) :
    rotationShear A u X v = cross (A X) (u v) := rfl

omit [Fintype V] [DecidableEq V] in
/-- The transgressed form is the flat form of the curvature after the rotation of the screen. -/
theorem transgressedForm_eq (u : V → R3) (A : P →ₗ[ℝ] R3)
    (dA : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (h : V × Fin 3) (hne : edgeDifference p h u ≠ 0) :
    transgressedForm anomalyConstant p u A dA h =
      (flatEdgeForm anomalyConstant p u (curvature A dA) h).compl₁₂
        (LinearMap.prod (LinearMap.fst ℝ P (V → R3))
          (LinearMap.snd ℝ P (V → R3) + (rotationShear A u).comp (LinearMap.fst ℝ P (V → R3))))
        (LinearMap.prod (LinearMap.fst ℝ P (V → R3))
          (LinearMap.snd ℝ P (V → R3) +
            (rotationShear A u).comp (LinearMap.fst ℝ P (V → R3)))) := by
  refine LinearMap.ext₂ fun X Z => ?_
  set y := edgeDifference p h u with hy
  have hrot : ∀ W : P, edgeDifference p h (rotationShear A u W) = cross (A W) y := fun W => by
    simp [hy, edgeDifference, map_sub]
  have hF : ∑ i, y i / ‖y‖ * curvature A dA i X.1 Z.1 =
      (∑ i, y i / ‖y‖ * dA i X.1 Z.1) + ⟪y, cross (A X.1) (A Z.1)⟫ / ‖y‖ := by
    rw [inner_eq_sum]
    simp only [curvature_apply, mul_add, Finset.sum_add_distrib, Fin.sum_univ_three]
    ring
  have key := solidAngleForm_twist hne (A X.1) (A Z.1)
    (edgeDifference p h X.2) (edgeDifference p h Z.2)
  simp only [transgressedForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
    innerₗ_apply_apply, flatEdgeForm_apply, LinearMap.prod_apply, Function.prod, map_add, hrot, hF,
    smul_eq_mul, ← hy, real_inner_comm (A Z.1)]
  linear_combination -key

variable {a : V} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

include hp hT

/-- The integral over screens of the product of transgressed forms of a graph without loop is its
coefficient times the sum of the squares of the components of the curvature. -/
theorem setIntegral_screenValue_transgressed (hloop : ∀ h ∈ T, (p h).1 ≠ h.1)
    (A : P →ₗ[ℝ] R3) (dA : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    ∫ x in screenWindow a, screenValue a hp hT
        (transgressedForm anomalyConstant p (screenOf a x) A dA) (gaugeSlope (screenOf a x)) Y =
      anomalyCoefficient a hp hT anomalyConstant *
        ∑ i, fourValue (curvature A dA i) (curvature A dA i) Y := by
  rw [← setIntegral_screenValue hp hT anomalyConstant (curvature A dA) Y
    (integrableOn_curvatureCoefficient hp hT hloop anomalyConstant)]
  refine setIntegral_congr_fun (measurableSet_screenWindow a) fun x hx => ?_
  have hne : ∀ h ∈ T, edgeDifference p h (screenOf a x) ≠ 0 := fun h hh e =>
    hloop h hh (hx.1 (sub_eq_zero.1 e))
  refine Eq.trans (edgeForm_congr hp hT fun h hh c d => ?_)
    (screenValue_shift hp hT (killsRadial_flatEdgeForm _ T (screenOf a x) (curvature A dA))
      (screenOf_anchor a x) (screenOf_ne_zero hx) (rotationShear A (screenOf a x))
      (fun X => by simp) (gaugeSlope (screenOf a x)) Y)
  rw [transgressedForm_eq _ A dA h (hne h hh)]

end Manifold3.KKT

end
