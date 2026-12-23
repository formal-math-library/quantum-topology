/-
The unit vector field of spherical coordinates on the space of triples of real numbers.
-/
import Canon.SeibergWitten.Dirac
import Canon.Manifold.DifferentialForm
import Canon.Manifold.SobolevJets
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameVolumeModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The field of spherical coordinates on flat space

The file starts with the values on two vectors of a combination of wedge products of real
one-forms on a normed space, `Manifold.smul_sum_smul_wedgeOneAt_apply`.

For the direction `n` of a vector field on a three-manifold with a frame, the two-form
`∑ l, n l • (d (n (l + 1)) ∧ d (n (l + 2)))`, the pull-back by `n` of the area form of the unit
sphere, is minus the curvature of the base gauge field divided by `i`
(`SeibergWitten.smul_sum_direction_smul_wedgeOneAt_apply_frame`).

On `Fin 3 → ℝ` with the coordinate frame, the vector field `SeibergWitten.sphereField` has at the
point `y` the value `(cos (y 1) * sin (y 0), sin (y 1) * sin (y 0), cos (y 0))`: the point of the
unit sphere with polar angle `y 0` and azimuth `y 1`.  It is a field of unit vectors, so it is
its own direction, and its direction is not constant.  The file computes the direction and the
differentials of its three components; they serve as an example for two-forms which are
pull-backs of forms on the sphere by the direction of a field.

For the spin-c structure of this field the curvature of the base gauge field on the first two
coordinate fields is `-sin (y 0)` (`SeibergWitten.curvature_sphereField_zero_one`), a function
which is not square integrable on the space of triples
(`SeibergWitten.not_memLp_sin_apply_zero`): no gauge field of class `L²_1` cancels a square
integrable perturbation (`SeibergWitten.not_exists_curvature_add_sphereField`).
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The wedge product of two real one-forms `a` and `b` on a normed space, on the vectors `v` and
`w`, is `a v * b w - a w * b v`. -/
theorem wedgeOneAt_mul_ofSubsingleton_apply (a b : E →L[ℝ] ℝ) (v w : E) :
    wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) a)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) b) ![v, w] =
      a v * b w - a w * b v := by
  unfold wedgeOneAt
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one]
  simp

/-- The value on the vectors `v` and `w` of the two-form `c • ∑ i, n i • (A i ∧ B i)`, for real
one-forms `A i` and `B i` on a normed space. -/
theorem smul_sum_smul_wedgeOneAt_apply {ι : Type*} [Fintype ι] (c : ℝ) (n : ι → ℝ)
    (A B : ι → E →L[ℝ] ℝ) (v w : E) :
    (c • ∑ i, n i • wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (A i))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (B i))) ![v, w] =
      c * ∑ i, n i * (A i v * B i w - A i w * B i v) := by
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeOneAt_mul_ofSubsingleton_apply]

end Manifold

namespace SeibergWitten

section DirectionForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The pull-back of the area form by the direction and the curvature of the base gauge
field.**  Let `n` be the direction of the vector field `u`, differentiable at `x`.  The value on
the frame fields `e i, e j` of the two-form `c • ∑ l, n l • (d (n (l + 1)) ∧ d (n (l + 2)))`,
which is `c` times the pull-back by `n` of the area form of the unit sphere, is `-c` times the
curvature of the base gauge field `A₀` divided by `i`: `F_{A₀} = -i n^* (area form)`. -/
theorem smul_sum_direction_smul_wedgeOneAt_apply_frame (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (c : ℝ) (i j : Fin 3) :
    (c • ∑ l : Fin 3, direction he u x l •
      wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
          (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (l + 1)) x))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
          (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (l + 2)) x)))
      ![e i x, e j x] = -c * curvature he u x 0 0 i j := by
  have hcomp : ∀ (l : Fin 3) (v : TangentSpace I x),
      mfderiv I 𝓘(ℝ) (fun y => direction he u y l) x v =
        (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x v) l := by
    intro l v
    have h1 : (fun y => direction he u y l) =
        (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘ direction he u := rfl
    have hL : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
        (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) (direction he u x) :=
      (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
    rw [h1, mfderiv_comp x hL hd, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  set a : Fin 3 → ℝ := frameDeriv e i (direction he u) x with ha
  set b : Fin 3 → ℝ := frameDeriv e j (direction he u) x with hb
  set A : Fin 3 → E →L[ℝ] ℝ := fun l => mfderiv I 𝓘(ℝ) (fun y => direction he u y l) x with hAdef
  have hA : ∀ l : Fin 3, A l (e i x) = a l := fun l => hcomp l (e i x)
  have hB : ∀ l : Fin 3, A l (e j x) = b l := fun l => hcomp l (e j x)
  have hcurv : curvature he u x 0 0 i j = -(dotProduct (direction he u x) (crossProduct a b)) := by
    unfold curvature
    simp only [Pi.zero_apply, sub_self, mul_zero, Finset.sum_const_zero, zero_sub]
    rfl
  rw [hcurv, cross_apply]
  refine (Manifold.smul_sum_smul_wedgeOneAt_apply (E := E) c (direction he u x)
    (fun l => A (l + 1)) (fun l => A (l + 2)) (e i x) (e j x)).trans ?_
  simp only [hA, hB, dotProduct, Fin.sum_univ_three]
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [h01, h02, h11, h12, h21, h22, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

end DirectionForm

/-- The vector field on `Fin 3 → ℝ` whose value at `y` is the point of the unit sphere with polar
angle `y 0` and azimuth `y 1`, namely
`(cos (y 1) * sin (y 0), sin (y 1) * sin (y 0), cos (y 0))`. -/
def sphereField (y : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  (![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0), Real.cos (y 0)] :
    Fin 3 → ℝ)

/-- The field of spherical coordinates consists of unit vectors: in the coordinate frame it is
its own direction. -/
theorem direction_sphereField (y : Fin 3 → ℝ) :
    direction isLocalFrameOn_stdFrame sphereField y =
      ![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0), Real.cos (y 0)] := by
  have hc : ∀ j, isLocalFrameOn_stdFrame.coeff j y (sphereField y) =
      (![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0), Real.cos (y 0)] :
        Fin 3 → ℝ) j := fun j => coeff_stdFrame j y _
  have h1 : (Real.cos (y 1) * Real.sin (y 0)) ^ 2 + (Real.sin (y 1) * Real.sin (y 0)) ^ 2
      + Real.cos (y 0) ^ 2 = 1 := by
    linear_combination Real.sin (y 0) ^ 2 * Real.sin_sq_add_cos_sq (y 1)
      + Real.sin_sq_add_cos_sq (y 0)
  simp only [direction, hc, Fin.sum_univ_three]
  have h2 : (![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0),
      Real.cos (y 0)] : Fin 3 → ℝ) 0 ^ 2
      + (![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0),
        Real.cos (y 0)] : Fin 3 → ℝ) 1 ^ 2
      + (![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0),
        Real.cos (y 0)] : Fin 3 → ℝ) 2 ^ 2 = 1 := h1
  rw [h2, Real.sqrt_one, inv_one, one_smul]

/-- The first component of the direction of the field of spherical coordinates has the
differential `cos (y 1) * cos (y 0) * d(x 0) - sin (y 1) * sin (y 0) * d(x 1)` at `y`. -/
theorem mfderiv_direction_sphereField_zero (y : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
        (fun z => direction isLocalFrameOn_stdFrame sphereField z 0) y =
      (Real.cos (y 1) * Real.cos (y 0)) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)
        - (Real.sin (y 1) * Real.sin (y 0)) •
          (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) := by
  have hf : (fun z => direction isLocalFrameOn_stdFrame sphereField z 0) =
      fun z : Fin 3 → ℝ => Real.cos (z 1) * Real.sin (z 0) := by
    funext z
    rw [direction_sphereField]
    rfl
  have h0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply 0 y
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ => z 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply 1 y
  have hd := ((Real.hasDerivAt_cos (y 1)).comp_hasFDerivAt y h1).mul
    ((Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y h0)
  have hd' : HasFDerivAt (fun z : Fin 3 → ℝ => Real.cos (z 1) * Real.sin (z 0)) _ y := hd
  rw [mfderiv_eq_fderiv, hf, hd'.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change Real.cos (y 1) * (Real.cos (y 0) * v 0) + Real.sin (y 0) * (-Real.sin (y 1) * v 1) =
    Real.cos (y 1) * Real.cos (y 0) * v 0 - Real.sin (y 1) * Real.sin (y 0) * v 1
  ring

/-- The second component of the direction of the field of spherical coordinates has the
differential `sin (y 1) * cos (y 0) * d(x 0) + cos (y 1) * sin (y 0) * d(x 1)` at `y`. -/
theorem mfderiv_direction_sphereField_one (y : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
        (fun z => direction isLocalFrameOn_stdFrame sphereField z 1) y =
      (Real.sin (y 1) * Real.cos (y 0)) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)
        + (Real.cos (y 1) * Real.sin (y 0)) •
          (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) := by
  have hf : (fun z => direction isLocalFrameOn_stdFrame sphereField z 1) =
      fun z : Fin 3 → ℝ => Real.sin (z 1) * Real.sin (z 0) := by
    funext z
    rw [direction_sphereField]
    rfl
  have h0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply 0 y
  have h1 : HasFDerivAt (fun z : Fin 3 → ℝ => z 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply 1 y
  have hd := ((Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y h1).mul
    ((Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y h0)
  have hd' : HasFDerivAt (fun z : Fin 3 → ℝ => Real.sin (z 1) * Real.sin (z 0)) _ y := hd
  rw [mfderiv_eq_fderiv, hf, hd'.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change Real.sin (y 1) * (Real.cos (y 0) * v 0) + Real.sin (y 0) * (Real.cos (y 1) * v 1) =
    Real.sin (y 1) * Real.cos (y 0) * v 0 + Real.cos (y 1) * Real.sin (y 0) * v 1
  ring

/-- The third component of the direction of the field of spherical coordinates has the
differential `-sin (y 0) * d(x 0)` at `y`. -/
theorem mfderiv_direction_sphereField_two (y : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
        (fun z => direction isLocalFrameOn_stdFrame sphereField z 2) y =
      (-Real.sin (y 0)) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) := by
  have hf : (fun z => direction isLocalFrameOn_stdFrame sphereField z 2) =
      fun z : Fin 3 → ℝ => Real.cos (z 0) := by
    funext z
    rw [direction_sphereField]
    rfl
  have h0 : HasFDerivAt (fun z : Fin 3 → ℝ => z 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := hasFDerivAt_apply 0 y
  have hd := (Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt y h0
  have hd' : HasFDerivAt (fun z : Fin 3 → ℝ => Real.cos (z 0)) _ y := hd
  rw [mfderiv_eq_fderiv, hf, hd'.fderiv]

/-- The direction of the field of spherical coordinates, as a function. -/
theorem direction_sphereField_eq :
    direction isLocalFrameOn_stdFrame sphereField = fun y : Fin 3 → ℝ =>
      (![Real.cos (y 1) * Real.sin (y 0), Real.sin (y 1) * Real.sin (y 0), Real.cos (y 0)] :
        Fin 3 → ℝ) :=
  funext direction_sphereField

/-- The direction of the field of spherical coordinates is differentiable. -/
theorem differentiableAt_direction_sphereField (y : Fin 3 → ℝ) :
    DifferentiableAt ℝ (direction isLocalFrameOn_stdFrame sphereField) y := by
  rw [direction_sphereField_eq, differentiableAt_pi]
  intro m
  fin_cases m
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    fun_prop

/-- The components of the derivative of the direction of the field of spherical coordinates
along a coordinate field are the differentials of its components on the coordinate vector. -/
theorem frameDeriv_direction_sphereField (i : Fin 3) (y : Fin 3 → ℝ) (m : Fin 3) :
    frameDeriv stdFrame i (direction isLocalFrameOn_stdFrame sphereField) y m =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
        (fun z => direction isLocalFrameOn_stdFrame sphereField z m) y (Pi.single i 1) := by
  rw [frameDeriv_stdFrame_apply, mfderiv_eq_fderiv,
    fderiv_apply (differentiableAt_direction_sphereField y) m]
  rfl

/-- The derivative of the direction of the field of spherical coordinates along the first
coordinate field, the polar angle. -/
theorem frameDeriv_direction_sphereField_zero (y : Fin 3 → ℝ) :
    frameDeriv stdFrame 0 (direction isLocalFrameOn_stdFrame sphereField) y =
      ![Real.cos (y 1) * Real.cos (y 0), Real.sin (y 1) * Real.cos (y 0), -Real.sin (y 0)] := by
  have e0 := frameDeriv_direction_sphereField 0 y 0
  have e1 := frameDeriv_direction_sphereField 0 y 1
  have e2 := frameDeriv_direction_sphereField 0 y 2
  rw [mfderiv_direction_sphereField_zero] at e0
  rw [mfderiv_direction_sphereField_one] at e1
  rw [mfderiv_direction_sphereField_two] at e2
  funext m
  fin_cases m
  · refine e0.trans ?_
    change Real.cos (y 1) * Real.cos (y 0) * (Pi.single 0 1 : Fin 3 → ℝ) 0
      - Real.sin (y 1) * Real.sin (y 0) * (Pi.single 0 1 : Fin 3 → ℝ) 1 = _
    simp
  · refine e1.trans ?_
    change Real.sin (y 1) * Real.cos (y 0) * (Pi.single 0 1 : Fin 3 → ℝ) 0
      + Real.cos (y 1) * Real.sin (y 0) * (Pi.single 0 1 : Fin 3 → ℝ) 1 = _
    simp
  · refine e2.trans ?_
    change -Real.sin (y 0) * (Pi.single 0 1 : Fin 3 → ℝ) 0 = _
    simp

/-- The derivative of the direction of the field of spherical coordinates along the second
coordinate field, the azimuth. -/
theorem frameDeriv_direction_sphereField_one (y : Fin 3 → ℝ) :
    frameDeriv stdFrame 1 (direction isLocalFrameOn_stdFrame sphereField) y =
      ![-(Real.sin (y 1) * Real.sin (y 0)), Real.cos (y 1) * Real.sin (y 0), 0] := by
  have e0 := frameDeriv_direction_sphereField 1 y 0
  have e1 := frameDeriv_direction_sphereField 1 y 1
  have e2 := frameDeriv_direction_sphereField 1 y 2
  rw [mfderiv_direction_sphereField_zero] at e0
  rw [mfderiv_direction_sphereField_one] at e1
  rw [mfderiv_direction_sphereField_two] at e2
  funext m
  fin_cases m
  · refine e0.trans ?_
    change Real.cos (y 1) * Real.cos (y 0) * (Pi.single 1 1 : Fin 3 → ℝ) 0
      - Real.sin (y 1) * Real.sin (y 0) * (Pi.single 1 1 : Fin 3 → ℝ) 1 = _
    simp
  · refine e1.trans ?_
    change Real.sin (y 1) * Real.cos (y 0) * (Pi.single 1 1 : Fin 3 → ℝ) 0
      + Real.cos (y 1) * Real.sin (y 0) * (Pi.single 1 1 : Fin 3 → ℝ) 1 = _
    simp
  · refine e2.trans ?_
    change -Real.sin (y 0) * (Pi.single 1 1 : Fin 3 → ℝ) 0 = _
    simp

/-- The curvature of the gauge field `A₀ + i a`, for the spin-c structure of the field of
spherical coordinates on flat space, on the first two coordinate fields: the base gauge field
contributes minus the area form of the unit sphere, `-sin (y 0)`. -/
theorem curvature_sphereField_zero_one (y a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) :
    curvature isLocalFrameOn_stdFrame sphereField y a da 0 1 =
      da 0 1 - da 1 0 - Real.sin (y 0) := by
  have hs : ∀ k, structureFunction isLocalFrameOn_stdFrame 0 1 k y = 0 := fun k => by
    unfold structureFunction
    rw [mlieBracket_stdFrame]
    simp
  unfold curvature
  rw [frameDeriv_direction_sphereField_zero, frameDeriv_direction_sphereField_one,
    direction_sphereField]
  simp only [hs, zero_mul, Finset.sum_const_zero, sub_zero, crossProduct, dotProduct,
    Fin.sum_univ_three, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-Real.sin (y 0) * (Real.sin (y 0) ^ 2 + Real.cos (y 0) ^ 2))
      * Real.sin_sq_add_cos_sq (y 1)
    - Real.sin (y 0) * Real.sin_sq_add_cos_sq (y 0)

/-- The function `sin (x 0)` on the space of triples of real numbers is not square integrable:
it is at least `1 / 2` on a slab of infinite volume. -/
theorem not_memLp_sin_apply_zero :
    ¬ MemLp (fun x : Fin 3 → ℝ => Real.sin (x 0)) 2 (volume : Measure (Fin 3 → ℝ)) := by
  intro h
  have h1 : (volume : Measure (Fin 3 → ℝ)) {x | (2⁻¹ : NNReal) ≤ ‖Real.sin (x 0)‖₊} < ⊤ :=
    h.meas_ge_lt_top (by norm_num) (by norm_num) (by norm_num)
  have h2 : Set.pi univ (fun i : Fin 3 => if i = 0 then Icc (Real.pi / 6) (Real.pi / 2)
      else (univ : Set ℝ)) ⊆ {x : Fin 3 → ℝ | (2⁻¹ : NNReal) ≤ ‖Real.sin (x 0)‖₊} := by
    intro x hx
    have hx0 : x 0 ∈ Icc (Real.pi / 6) (Real.pi / 2) := by
      have := hx 0 (mem_univ 0)
      simpa using this
    have hsin : (1 / 2 : ℝ) ≤ Real.sin (x 0) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx0.2 hx0.1
    rw [mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    have : (1 / 2 : ℝ) ≤ |Real.sin (x 0)| := hsin.trans (le_abs_self _)
    simpa using this
  have h3 : (volume : Measure (Fin 3 → ℝ)) (Set.pi univ (fun i : Fin 3 =>
      if i = 0 then Icc (Real.pi / 6) (Real.pi / 2) else (univ : Set ℝ))) = ⊤ := by
    rw [volume_pi_pi, Fin.prod_univ_three]
    simp only [if_true, Real.volume_Icc]
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    simp only [h10, h20, if_false, Real.volume_univ]
    have hpos : ENNReal.ofReal (Real.pi / 2 - Real.pi / 6) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      linarith [Real.pi_pos]
    rw [ENNReal.mul_top hpos, ENNReal.top_mul_top]
  exact absurd (h3 ▸ measure_mono h2) (not_le.2 h1)

/-- **No wall for the field of spherical coordinates on flat space.**  For the spin-c structure
of the field of spherical coordinates, no gauge field `A₀ + i a` with `a` of class `L²_1` has a
curvature whose component on the first two coordinate fields cancels a square integrable
function `f`: that component is `(d a) (e 0, e 1) - sin (x 0)`, and `sin (x 0)` is not square
integrable on the space of triples. -/
theorem not_exists_curvature_add_sphereField {f : (Fin 3 → ℝ) → ℝ}
    (hf : MemLp f 2 (frameVolume stdFrame)) :
    ¬ ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) isLocalFrameOn_stdFrame),
      ∀ᵐ x ∂frameVolume stdFrame,
        curvature isLocalFrameOn_stdFrame sphereField x (a.1 x).1 (a.1 x).2 0 1 + f x = 0 := by
  rintro ⟨a, ha⟩
  apply not_memLp_sin_apply_zero
  rw [← frameVolume_stdFrame]
  have hJ : MemLp (fun x => (a.1 x).2 0 1 - (a.1 x).2 1 0) 2 (frameVolume stdFrame) :=
    (((ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj 0 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ))))
      - ((ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj 1 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ))))).comp_memLp'
      (Lp.memLp a.1)
  refine (hJ.add hf).ae_eq ?_
  filter_upwards [ha] with x hx
  rw [curvature_sphereField_zero_one] at hx
  simp only [Pi.add_apply]
  linarith

end SeibergWitten
