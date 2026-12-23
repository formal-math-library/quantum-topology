/-
A frame of the twisted solid torus which is flat on the end after a rotation about the normal.
-/
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Coordinates
import Canon.Lemmas.SeibergWitten.SolidTorus.Equations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The end frame

The coordinate fields of the end turn once around the core with respect to a frame which extends
over it.  Let the axis `a` move from `e 0` near the core to the normal direction on the end, and
let `R a ψ` be the rotation about it by `ψ = θ - π / 2`.  The frame with the matrix
`R a ψ * R (e 0) (-ψ)` in the frame of the solid torus is global, its last field is the normal on
the end, and it is turned there from the coordinate fields by the angle `ψ` about the normal,
which does not depend on the coordinate across.

## Main definitions

* `SeibergWitten.SolidTorus.endFrameMatrix`, `SeibergWitten.SolidTorus.endFrame`: the frame.
* `SeibergWitten.SolidTorus.endExhaustion`: the coordinate across, continued over the core.

## Main results

* `SeibergWitten.SolidTorus.isLocalFrameOn_endFrame`: it is a frame.
* `SeibergWitten.SolidTorus.endFrame_endMap`: on the end it is the turned coordinate frame.
* `SeibergWitten.SolidTorus.direction_endFrame_endMap`: the direction of the core field there.
* `SeibergWitten.SolidTorus.frameDeriv_endExhaustion`: the exhaustion is the last coordinate.
-/

open scoped Manifold ContDiff
open Set Real Filter Topology Manifold Matrix

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s : ℝ}

/-- The product of the rotation about the axis `(x, 0, z)` with cosine `c` and sine `d` and of the
rotation about the first axis with cosine `c` and sine `-d`. -/
def doubleTurn (x z c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c + (1 - c) * x ^ 2, -(d * z), (1 - c) * x * z;
    d * z, c, -(d * x);
    (1 - c) * x * z, d * x, c + (1 - c) * z ^ 2] *
  !![1, 0, 0; 0, c, d; 0, -d, c]

theorem doubleTurn_mul_transpose {x z c d : ℝ} (ha : x ^ 2 + z ^ 2 = 1)
    (hc : c ^ 2 + d ^ 2 = 1) : doubleTurn x z c d * (doubleTurn x z c d)ᵀ = 1 := by
  have h1 : !![1, 0, 0; 0, c, d; 0, -d, c] * !![1, 0, 0; 0, c, d; 0, -d, c]ᵀ =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination hc
  rw [doubleTurn, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _
    (!![c + (1 - c) * x ^ 2, -(d * z), (1 - c) * x * z;
      d * z, c, -(d * x);
      (1 - c) * x * z, d * x, c + (1 - c) * z ^ 2]ᵀ), h1, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination ((1 - c) ^ 2 * x ^ 2 + 1 - c ^ 2) * ha + z ^ 2 * hc
  · ring
  · linear_combination ((1 - c) ^ 2 * x * z) * ha - x * z * hc
  · ring
  · linear_combination hc + d ^ 2 * ha
  · ring
  · linear_combination ((1 - c) ^ 2 * x * z) * ha - x * z * hc
  · ring
  · linear_combination ((1 - c) ^ 2 * z ^ 2 + 1 - c ^ 2) * ha + x ^ 2 * hc

theorem det_doubleTurn {x z c d : ℝ} (ha : x ^ 2 + z ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) :
    (doubleTurn x z c d).det = 1 := by
  have h1 : (!![1, 0, 0; 0, c, d; 0, -d, c] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    simp [Matrix.det_fin_three]
    linear_combination hc
  rw [doubleTurn, Matrix.det_mul, h1, mul_one]
  simp [Matrix.det_fin_three]
  linear_combination (x ^ 2 + z ^ 2) * hc +
    (1 - c ^ 3 + d ^ 2 * (1 - c) * (x ^ 2 + z ^ 2)) * ha

/-- The angle of the axis. -/
def axisAngle (σ : ℝ) : ℝ := π / 2 * smoothTransition (σ - 1)

open Classical in
/-- The matrix of the end frame in the frame of the solid torus. -/
def endFrameMatrix (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if coreDistSq y ≤ 1 / 2 then 1
  else doubleTurn (cos (axisAngle (coreDistSq y))) (sin (axisAngle (coreDistSq y)))
    (y 2 / √(coreDistSq y)) (-(y 1 / √(coreDistSq y)))

theorem sq_div_sqrt_coreDistSq {y : Fin 3 → ℝ} (hy : 0 < coreDistSq y) :
    (y 2 / √(coreDistSq y)) ^ 2 + (-(y 1 / √(coreDistSq y))) ^ 2 = 1 := by
  rw [neg_sq, div_pow, div_pow, ← add_div, sq_sqrt hy.le, add_comm]
  exact div_self hy.ne'

/-- Near the core the end frame is the frame of the solid torus. -/
theorem endFrameMatrix_of_le {y : Fin 3 → ℝ} (hy : coreDistSq y ≤ 1) :
    endFrameMatrix y = 1 := by
  rw [endFrameMatrix]
  split_ifs with h
  · rfl
  · have h0 : 0 < coreDistSq y := by linarith [not_le.1 h]
    have hs := sq_div_sqrt_coreDistSq h0
    rw [axisAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero, cos_zero, sin_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [doubleTurn, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination hs

theorem endFrameMatrix_mul_transpose (y : Fin 3 → ℝ) :
    endFrameMatrix y * (endFrameMatrix y)ᵀ = 1 := by
  rw [endFrameMatrix]
  split_ifs with h
  · simp
  · exact doubleTurn_mul_transpose (cos_sq_add_sin_sq _)
      (sq_div_sqrt_coreDistSq (by linarith [not_le.1 h]))

theorem det_endFrameMatrix (y : Fin 3 → ℝ) : (endFrameMatrix y).det = 1 := by
  rw [endFrameMatrix]
  split_ifs with h
  · simp
  · exact det_doubleTurn (cos_sq_add_sin_sq _)
      (sq_div_sqrt_coreDistSq (by linarith [not_le.1 h]))

theorem endFrameMatrix_add (y : Fin 3 → ℝ) (t : ℝ) :
    endFrameMatrix (y + Pi.single 0 t) = endFrameMatrix y := by
  simp [endFrameMatrix, coreDistSq]

theorem contDiff_endFrameMatrix (i j : Fin 3) : ContDiff ℝ ∞ fun y => endFrameMatrix y i j := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases lt_or_ge (coreDistSq y) 1 with h | h
  · refine (contDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_coreDistSq (n := ∞)).continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds h)] with z hz
    rw [endFrameMatrix_of_le (le_of_lt hz)]
  · have hne : coreDistSq y ≠ 0 := by linarith
    have hS : ∀ k, ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => z k / √(coreDistSq z)) y := fun k =>
      (contDiff_apply ℝ ℝ k).contDiffAt.div (contDiff_coreDistSq.contDiffAt.sqrt hne)
        (Real.sqrt_pos.2 (by linarith)).ne'
    have hχ : ContDiffAt ℝ ∞ (fun z => axisAngle (coreDistSq z)) y :=
      (contDiff_const.mul (smoothTransition.contDiff.comp
        (contDiff_coreDistSq.sub contDiff_const))).contDiffAt
    have hc := hS 2
    have hd := (hS 1).neg
    have hx := hχ.cos
    have hz := hχ.sin
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z => doubleTurn (cos (axisAngle (coreDistSq z)))
      (sin (axisAngle (coreDistSq z))) (z 2 / √(coreDistSq z)) (-(z 1 / √(coreDistSq z))) i j) ?_ ?_
    · simp only [doubleTurn, Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] <;>
        fun_prop
    · filter_upwards [(contDiff_coreDistSq (n := ∞)).continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show (1 : ℝ) / 2 < coreDistSq y by linarith))] with z hz'
      rw [endFrameMatrix, if_neg (not_le.2 hz')]

/-- The end frame. -/
def endFrame (q : ℝ → ℝ) (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  ∑ k, endFrameMatrix y i k • torusFrame q s k y

/-- It is invariant under the translations along the core. -/
theorem endFrame_add (i : Fin 3) (y : Fin 3 → ℝ) (t : ℝ) :
    (endFrame q s i (y + Pi.single 0 t) : Fin 3 → ℝ) = endFrame q s i y := by
  show ∑ k, _ • frameField q s k _ = ∑ k, _ • frameField q s k y
  simp only [endFrameMatrix_add, frameField_add]

/-- **The end frame is a frame.** -/
theorem isLocalFrameOn_endFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ (endFrame q s) univ :=
  isLocalFrameOn_sum_smul (isLocalFrameOn_torusFrame hqs hq)
    (fun i j => (contDiff_endFrameMatrix i j).contMDiff)
    fun y => by rw [det_endFrameMatrix]; exact isUnit_one

/-- Its matrix in the frame of the solid torus. -/
theorem frameMatrix_endFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (y : Fin 3 → ℝ) :
    frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) y = endFrameMatrix y :=
  frameMatrix_eq_of_forall_eq_sum_smul _ fun _ => rfl

/-- The rotation about the normal from the coordinate fields to the end frame. -/
def normalTurn (s : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sin (endAngle s u), cos (endAngle s u), 0; -cos (endAngle s u), sin (endAngle s u), 0; 0, 0, 1]

/-- On the end the matrix is the product of the turn about the normal and the rotation. -/
theorem endFrameMatrix_endMap {u : Fin 3 → ℝ} (hu : 2 ≤ exp (2 * u 2)) :
    endFrameMatrix (endMap s u) = normalTurn s u * endRotation s u := by
  have hsq : √(coreDistSq (endMap s u)) = exp (u 2) := by
    rw [coreDistSq_endMap, two_mul, exp_add, sqrt_mul_self (exp_pos _).le]
  have hne := (exp_pos (u 2)).ne'
  rw [endFrameMatrix, coreDistSq_endMap, if_neg (by linarith), axisAngle,
    smoothTransition.one_of_one_le (by linarith), mul_one, cos_pi_div_two, sin_pi_div_two,
    ← coreDistSq_endMap s u, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleTurn, normalTurn, endRotation, endMap, Matrix.mul_apply, Fin.sum_univ_three,
      mul_div_cancel_left₀, hne]

/-- **On the end the frame is the turned coordinate frame.** -/
theorem endFrame_endMap {u : Fin 3 → ℝ} (hu : 2 ≤ exp (2 * u 2))
    (hq : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹) (i : Fin 3) :
    (endFrame q s i (endMap s u) : Fin 3 → ℝ) =
      ∑ k, normalTurn s u i k • fderiv ℝ (endMap s) u (Pi.single k 1) := by
  show ∑ k, _ • frameField q s k _ = _
  simp only [fderiv_endMap_single hq, endFrameMatrix_endMap hu, Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- The last field of the frame is the coordinate field across. -/
theorem endFrame_two_endMap {u : Fin 3 → ℝ} (hu : 2 ≤ exp (2 * u 2))
    (hq : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹) :
    (endFrame q s 2 (endMap s u) : Fin 3 → ℝ) = fderiv ℝ (endMap s) u (Pi.single 2 1) := by
  refine (endFrame_endMap hu hq 2).trans ?_
  simp [normalTurn, Fin.sum_univ_three]
  rfl

/-- **The direction of the core field** in the end frame, on the end: the angle of the turn. -/
theorem direction_endFrame_endMap (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {u : Fin 3 → ℝ} (hu : 2 ≤ exp (2 * u 2)) :
    direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) (endMap s u) =
      ![sin (endAngle s u), -cos (endAngle s u), 0] := by
  rw [direction_eq_mulVec (isLocalFrameOn_torusFrame hqs hq) _
      (by rw [frameMatrix_endFrame hqs hq]; exact endFrameMatrix_mul_transpose _),
    frameMatrix_endFrame hqs hq, direction_torusFrame hqs hq, endFrameMatrix_endMap hu]
  funext i
  fin_cases i <;> simp [normalTurn, endRotation, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The exhaustion: on the end `σ ≥ 2` the coordinate across less `log 2`. -/
def endExhaustion (y : Fin 3 → ℝ) : ℝ :=
  smoothTransition (coreDistSq y - 1) * (log (coreDistSq y) / 2 - log 2)

theorem endExhaustion_add (y : Fin 3 → ℝ) (t : ℝ) :
    endExhaustion (y + Pi.single 0 t) = endExhaustion y := by
  simp [endExhaustion, coreDistSq]

theorem contDiff_endExhaustion : ContDiff ℝ ∞ endExhaustion := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases lt_or_ge (coreDistSq y) 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_coreDistSq (n := ∞)).continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds h)] with z hz
    rw [endExhaustion, smoothTransition.zero_of_nonpos (by linarith [show coreDistSq z < 1 from hz]),
      zero_mul]
  · exact (smoothTransition.contDiff.comp
      (contDiff_coreDistSq.sub contDiff_const)).contDiffAt.mul
        (((contDiff_coreDistSq.contDiffAt.log (by linarith)).div_const 2).sub contDiffAt_const)

/-- Where the exhaustion is positive the point is on the end. -/
theorem four_lt_coreDistSq_of_endExhaustion_pos {y : Fin 3 → ℝ} (hy : 0 < endExhaustion y) :
    4 < coreDistSq y := by
  by_contra hle
  push Not at hle
  refine hy.not_ge ?_
  rcases le_or_gt (coreDistSq y) 1 with h | h
  · rw [endExhaustion, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · refine mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) ?_
    have := Real.log_le_log (by linarith) hle
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
    push_cast at this
    linarith

/-- On the end it is the coordinate across less `log 2`. -/
theorem endExhaustion_endMap {u : Fin 3 → ℝ} (hu : 2 ≤ exp (2 * u 2)) :
    endExhaustion (endMap s u) = u 2 - log 2 := by
  rw [endExhaustion, coreDistSq_endMap, smoothTransition.one_of_one_le (by linarith), log_exp]
  ring

/-- The sublevel sets of the exhaustion are tubes about the core. -/
theorem exists_coreDistSq_le_of_endExhaustion_le (R : ℝ) :
    ∃ B, ∀ y, endExhaustion y ≤ R → coreDistSq y ≤ B := by
  refine ⟨max 2 (exp (2 * (R + log 2))), fun y hy => ?_⟩
  by_contra h
  push Not at h
  have h2 : 2 < coreDistSq y := lt_of_le_of_lt (le_max_left _ _) h
  rw [endExhaustion, smoothTransition.one_of_one_le (by linarith), one_mul] at hy
  have := Real.log_lt_log (exp_pos _) (lt_of_le_of_lt (le_max_right _ _) h)
  rw [log_exp] at this
  linarith

/-- **The exhaustion is the last coordinate of the frame on the end.** -/
theorem frameDeriv_endExhaustion {q : ℝ → ℝ} (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) {y : Fin 3 → ℝ}
    (hy : 0 < endExhaustion y) (i : Fin 3) :
    frameDeriv (endFrame q s) i endExhaustion y = if i = 2 then 1 else 0 := by
  have h4 := four_lt_coreDistSq_of_endExhaustion_pos hy
  obtain ⟨u, rfl, hu⟩ := exists_endMap_eq (s := s) (show 0 < coreDistSq y by linarith)
  rw [frameDeriv, mfderiv_eq_fderiv]
  show fderiv ℝ endExhaustion (endMap s u) _ = _
  have hu2 : 2 ≤ exp (2 * u 2) := by linarith
  have hq : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹ := hA _ hu2
  have hev : (endExhaustion ∘ endMap s) =ᶠ[𝓝 u] fun z => z 2 - log 2 := by
    filter_upwards [((continuous_apply 2).const_mul (2 : ℝ)).rexp.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 2 < exp (2 * u 2) by linarith))] with z hz
    exact endExhaustion_endMap (le_of_lt hz)
  have hcomp : ∀ w, fderiv ℝ endExhaustion (endMap s u) (fderiv ℝ (endMap s) u w) = w 2 := fun w => by
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp u
      (contDiff_endExhaustion.differentiable (by simp) _)
      ((contDiff_endMap (n := 1)).differentiable one_ne_zero u), hev.fderiv_eq,
      ((hasFDerivAt_apply 2 u).sub_const (log 2)).fderiv, ContinuousLinearMap.proj_apply]
  rw [show (endFrame q s i (endMap s u) : Fin 3 → ℝ) = _ from endFrame_endMap hu2 hq i]
  simp only [map_sum, map_smul, hcomp, smul_eq_mul]
  fin_cases i <;> simp [normalTurn, Fin.sum_univ_three]

end SeibergWitten.SolidTorus

end
