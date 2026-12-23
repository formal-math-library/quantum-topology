/-
The exponential polar covering of the complement of a line in `ℝ³`.
-/
import Canon.Lemmas.Skein.CoverBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The exponential polar covering

The map `Skein.Kink.cover` sends `(x, y, z)` to the point of `ℝ³` at distance
`exp (π (x - y) / 96)` from the third axis, at the angle `π (x + y) / 96` and at the height `z`.
It is an orientation-preserving local diffeomorphism of `ℝ³` onto the complement of the third
axis, and two points have the same image exactly when they differ by an integer multiple of
`(96, 96, 0)`.  Curves winding around the third axis, such as a closed curve with one kink, are
graphs in the source of this covering, which is how the kink is written down explicitly.

## Main definitions and results

* `Skein.Kink.cover`, `Skein.Kink.lattice`: the covering and its group of translations.
* `Skein.Kink.isLatticeCover_cover`: it is a smooth immersion with the cosets of the lattice as
  fibres.
* `Skein.Kink.preserves_cover`: it preserves the standard orientation.
* `Skein.Kink.lattice_coord_lt`: nonzero elements of the lattice are large, so that cubes of
  half-side less than `48` are embedded.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.Kink

/-- The exponential polar covering of `ℝ³` minus the third axis by `ℝ³`: in the coordinates
`u = x - y` and `v = x + y` it sends `(x, y, z)` to the point at distance `exp (π u / 96)` from
the third axis, at the angle `π v / 96` and at the height `z`.  It is a local diffeomorphism
preserving orientation, and it is invariant exactly under the translations by the integer
multiples of `(96, 96, 0)`, which turn the angle by a full turn. -/
def cover (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[exp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1)),
    exp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1)), p 2]

/-- The generator `(96, 96, 0)` of the group of translations under which the exponential polar
covering is invariant. -/
def period : EuclideanSpace ℝ (Fin 3) :=
  !₂[96, 96, 0]

/-- The group of the translations under which the exponential polar covering is invariant: the
integer multiples of `(96, 96, 0)`. -/
def lattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples period

/-- The first coordinate of the exponential polar covering. -/
theorem cover_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    cover p 0 = exp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1)) := by
  simp [cover]

/-- The second coordinate of the exponential polar covering. -/
theorem cover_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    cover p 1 = exp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1)) := by
  simp [cover]

/-- The exponential polar covering preserves the third coordinate. -/
theorem cover_apply_two (p : EuclideanSpace ℝ (Fin 3)) : cover p 2 = p 2 := by
  simp [cover]

/-- A point of `ℝ³` lies in the lattice exactly when it is `(96 k, 96 k, 0)` for an integer
`k`. -/
theorem mem_lattice_iff (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ lattice ↔ ∃ k : ℤ, γ 0 = 96 * k ∧ γ 1 = 96 * k ∧ γ 2 = 0 := by
  unfold lattice
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, ?_, ?_⟩ <;> simp [period, mul_comm]
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨k, ?_⟩
    ext i
    fin_cases i
    · simp [period, h0, mul_comm]
    · simp [period, h1, mul_comm]
    · simp [period, h2]

/-- The exponential polar covering is smooth. -/
theorem contDiff_cover : ContDiff ℝ ∞ cover := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hE : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => exp (π / 96 * (p 0 - p 1)) :=
    contDiff_exp.comp (contDiff_const.mul (h0.sub h1))
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, cover_apply_zero]
    exact hE.mul (contDiff_cos.comp (contDiff_const.mul (h0.add h1)))
  · simp only [Fin.mk_one, cover_apply_one]
    exact hE.mul (contDiff_sin.comp (contDiff_const.mul (h0.add h1)))
  · simp only [Fin.reduceFinMk, cover_apply_two]
    exact h2

/-- The matrix of the derivative of the exponential polar covering. -/
def coverJacobian (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![π / 96 * exp (π / 96 * (p 0 - p 1)) *
        (cos (π / 96 * (p 0 + p 1)) - sin (π / 96 * (p 0 + p 1))),
      -(π / 96 * exp (π / 96 * (p 0 - p 1)) *
        (cos (π / 96 * (p 0 + p 1)) + sin (π / 96 * (p 0 + p 1)))), 0;
    π / 96 * exp (π / 96 * (p 0 - p 1)) *
        (sin (π / 96 * (p 0 + p 1)) + cos (π / 96 * (p 0 + p 1))),
      π / 96 * exp (π / 96 * (p 0 - p 1)) *
        (cos (π / 96 * (p 0 + p 1)) - sin (π / 96 * (p 0 + p 1))), 0;
    0, 0, 1]

/-- The determinant of the derivative of the exponential polar covering is positive. -/
theorem det_coverJacobian_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (coverJacobian p).det := by
  have h : (coverJacobian p).det =
      2 * (π / 96 * exp (π / 96 * (p 0 - p 1))) ^ 2 := by
    simp only [coverJacobian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have hcs := sin_sq_add_cos_sq (π / 96 * (p 0 + p 1))
    linear_combination (2 * (π / 96 * exp (π / 96 * (p 0 - p 1))) ^ 2) * hcs
  rw [h]
  have := exp_pos (π / 96 * (p 0 - p 1))
  have := pi_pos
  positivity

/-- The derivative of the exponential polar covering. -/
theorem hasFDerivAt_cover (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt cover (Matrix.toLpLin 2 2 (coverJacobian p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hU : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => π / 96 * (x 0 - x 1))
      ((π / 96) • ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) p :=
    (h0.fun_sub h1).const_mul (π / 96)
  have hV : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => π / 96 * (x 0 + x 1))
      ((π / 96) • ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) p :=
    (h0.fun_add h1).const_mul (π / 96)
  have hE := hU.exp
  have hC := hV.cos
  have hS := hV.sin
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, cover_apply_zero]
    refine (hE.fun_mul hC).congr_fderiv ?_
    ext v
    simp [coverJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.mk_one, cover_apply_one]
    refine (hE.fun_mul hS).congr_fderiv ?_
    ext v
    simp [coverJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.reduceFinMk, cover_apply_two]
    refine h2.congr_fderiv ?_
    ext v
    simp [coverJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The determinant of the derivative of the exponential polar covering is positive. -/
theorem det_fderiv_cover_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (fderiv ℝ cover p).det := by
  rw [(hasFDerivAt_cover p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 (coverJacobian p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (coverJacobian p) := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact det_coverJacobian_pos p

/-- The exponential polar covering preserves the standard orientation of `ℝ³`. -/
theorem preserves_cover :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) cover :=
  fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_cover_pos p)

/-- Two points have the same image under the exponential polar covering exactly when they
differ by an element of the lattice. -/
theorem cover_eq_iff (p q : EuclideanSpace ℝ (Fin 3)) : cover p = cover q ↔ p - q ∈ lattice := by
  rw [mem_lattice_iff]
  have hpi := pi_pos
  constructor
  · intro h
    have e0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    have e2 := congrFun (congrArg WithLp.ofLp h) 2
    change cover p 0 = cover q 0 at e0
    change cover p 1 = cover q 1 at e1
    change cover p 2 = cover q 2 at e2
    rw [cover_apply_zero, cover_apply_zero] at e0
    rw [cover_apply_one, cover_apply_one] at e1
    rw [cover_apply_two, cover_apply_two] at e2
    have hEp := exp_pos (π / 96 * (p 0 - p 1))
    have hEq := exp_pos (π / 96 * (q 0 - q 1))
    have hsq : exp (π / 96 * (p 0 - p 1)) ^ 2 = exp (π / 96 * (q 0 - q 1)) ^ 2 := by
      have hp := sin_sq_add_cos_sq (π / 96 * (p 0 + p 1))
      have hq := sin_sq_add_cos_sq (π / 96 * (q 0 + q 1))
      have : exp (π / 96 * (p 0 - p 1)) ^ 2 =
          (exp (π / 96 * (p 0 - p 1)) * cos (π / 96 * (p 0 + p 1))) ^ 2 +
          (exp (π / 96 * (p 0 - p 1)) * sin (π / 96 * (p 0 + p 1))) ^ 2 := by
        linear_combination (-(exp (π / 96 * (p 0 - p 1)) ^ 2)) * hp
      rw [this, e0, e1]
      linear_combination (exp (π / 96 * (q 0 - q 1)) ^ 2) * hq
    have hE : exp (π / 96 * (p 0 - p 1)) = exp (π / 96 * (q 0 - q 1)) := by
      nlinarith
    have hU : p 0 - p 1 = q 0 - q 1 := by
      have := exp_injective hE
      have h96 : (π / 96) ≠ 0 := by positivity
      exact mul_left_cancel₀ h96 this
    rw [hE] at e0 e1
    have hC : cos (π / 96 * (p 0 + p 1)) = cos (π / 96 * (q 0 + q 1)) :=
      mul_left_cancel₀ hEq.ne' e0
    have hS : sin (π / 96 * (p 0 + p 1)) = sin (π / 96 * (q 0 + q 1)) :=
      mul_left_cancel₀ hEq.ne' e1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hC hS)
    have hV : (p 0 + p 1) - (q 0 + q 1) = 192 * k := by
      have : π * ((p 0 + p 1) - (q 0 + q 1)) = π * (192 * k) := by linear_combination 96 * hk
      exact mul_left_cancel₀ hpi.ne' this
    refine ⟨k, ?_, ?_, ?_⟩
    · simp only [PiLp.sub_apply]; linarith
    · simp only [PiLp.sub_apply]; linarith
    · simp only [PiLp.sub_apply]; linarith
  · rintro ⟨k, h0, h1, h2⟩
    simp only [PiLp.sub_apply] at h0 h1 h2
    have hU : p 0 - p 1 = q 0 - q 1 := by linarith
    have hV : π / 96 * (p 0 + p 1) = π / 96 * (q 0 + q 1) + k * (2 * π) := by
      have : p 0 + p 1 = q 0 + q 1 + 192 * k := by linarith
      rw [this]; ring
    have hz : p 2 = q 2 := by linarith
    unfold cover
    rw [hU, hV, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hz]

/-- The exponential polar covering is a smooth immersion of `ℝ³` in `ℝ³` whose fibres are the
cosets of the lattice. -/
theorem isLatticeCover_cover :
    IsLatticeCover 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cover lattice := by
  refine ⟨contDiff_cover.contMDiff, fun p => ?_, fun p => ?_, cover_eq_iff⟩
  · rw [mfderiv_eq_fderiv]
    have hdet := (det_fderiv_cover_pos p).ne'
    rw [ContinuousLinearMap.det] at hdet
    exact (LinearEquiv.ofIsUnitDet (f := (fderiv ℝ cover p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3))) (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (by
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hdet
        exact hdet.isUnit)).injective
  · exact BoundarylessManifold.isInteriorPoint

/-- A nonzero element of the lattice has first coordinate of absolute value at least `96`. -/
theorem lattice_coord_lt {l : ℝ} (hl : l < 16) (γ : EuclideanSpace ℝ (Fin 3)) (hγ : γ ∈ lattice)
    (h0 : γ ≠ 0) : ∃ k, 6 * l < |γ k| := by
  obtain ⟨k, hk0, hk1, hk2⟩ := (mem_lattice_iff γ).1 hγ
  have hk : k ≠ 0 := by
    rintro rfl
    apply h0
    ext i
    fin_cases i
    · simpa using hk0
    · simpa using hk1
    · simpa using hk2
  refine ⟨0, ?_⟩
  rw [hk0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 96)]
  have : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  linarith

end Skein.Kink
