/-
A motion of a framed edge in space that undoes a full twist.
-/
import Canon.Lemmas.SLnSkein.TwistWeb

/-!
# A motion of a framed edge in space that undoes a full twist

An edge runs along the first axis from a source at `x = -5` to a sink at `x = 5`, and its framing
makes a full turn on the way.  So the frame of the edge is the standard frame turned about the first
axis.  For `u` in `[0, 1]` turn the frame instead by the square of the quaternion
`(1 - u) cos + sin i + u k`, divided by its norm, and let the points of the edge follow the first
vector of the frame.  For `u = 0` this is the edge with its full turn, and for `u = 1` it is the
axis with the vertical framing.  The framing at the source and at the sink never changes, but the
directions of the edge there do.

The edge stays above the plane of the source, the sink and the second axis.  So it does not meet
other edges that run from the source to the sink below this plane.

## Main definitions

* `Skein.BeltTrick.beltCurve`: the moving edge.
* `Skein.BeltTrick.IsTheta`: framed edges in space from a source to a sink.
* `Skein.BeltTrick.thetaCurve`: the moving edge and other edges below it.

## Main results

* `Skein.BeltTrick.beltCurve_zero`, `Skein.BeltTrick.beltCurve_one`: the full twist is undone.
* `Skein.BeltTrick.isTheta_thetaCurve`: the edges meet only in the source and in the sink.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.BeltTrick

open WebPicture

/-! ### The rotation of the frame -/

/-- The angle `π / 2` times the profile of the full turn of `Skein.WebPicture.twist`. -/
def quarter (t : ℝ) : ℝ :=
  π / 2 * smoothTransition ((t + 1) / 2)

/-- The square of the norm of the quaternion `(1 - u) cos + sin i + u k`. -/
def size (u t : ℝ) : ℝ :=
  ((1 - u) * cos (quarter t)) ^ 2 + sin (quarter t) ^ 2 + u ^ 2

/-- The square of the quaternion `(1 - u) cos + sin i + u k`, divided by its norm: its real part and
its coefficients at `i` and `k`. -/
def quat (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(((1 - p.1) * cos (quarter p.2)) ^ 2 - sin (quarter p.2) ^ 2 - p.1 ^ 2) / size p.1 p.2,
    2 * ((1 - p.1) * cos (quarter p.2)) * sin (quarter p.2) / size p.1 p.2,
    2 * ((1 - p.1) * cos (quarter p.2)) * p.1 / size p.1 p.2]

/-- The first axis turned by the unit quaternion `q 0 + q 1 i + q 2 k`. -/
def turnedAxis (q : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2, 2 * q 0 * q 2, 2 * q 1 * q 2]

/-- The vertical direction turned by the unit quaternion `q 0 + q 1 i + q 2 k`. -/
def turnedUp (q : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * q 1 * q 2, -(2 * q 0 * q 1), q 0 ^ 2 + q 2 ^ 2 - q 1 ^ 2]

/-- The quaternion is not zero. -/
theorem size_pos (u t : ℝ) : 0 < size u t := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [size, sub_zero, one_mul, cos_sq_add_sin_sq]
    norm_num
  · unfold size
    positivity

/-- The quaternion divided by its norm has norm one. -/
theorem quat_sq (p : ℝ × ℝ) : quat p 0 ^ 2 + quat p 1 ^ 2 + quat p 2 ^ 2 = 1 := by
  have h := (size_pos p.1 p.2).ne'
  simp only [quat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h), size]
  ring

/-- The quaternion depends smoothly on the stage and the time. -/
theorem contDiff_quat (i : Fin 3) : ContDiff ℝ ∞ fun p => quat p i := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => quarter p.2 :=
    contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_snd.add contDiff_const).div_const 2))
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * cos (quarter p.2) :=
    (contDiff_const.sub contDiff_fst).mul hq.cos
  have hN : ContDiff ℝ ∞ fun p : ℝ × ℝ => size p.1 p.2 :=
    ((hc.pow 2).add (hq.sin.pow 2)).add (contDiff_fst.pow 2)
  have h0 : ∀ p : ℝ × ℝ, size p.1 p.2 ≠ 0 := fun p => (size_pos _ _).ne'
  fin_cases i
  · exact (((hc.pow 2).sub (hq.sin.pow 2)).sub (contDiff_fst.pow 2)).div hN h0
  · exact ((contDiff_const.mul hc).mul hq.sin).div hN h0
  · exact ((contDiff_const.mul hc).mul contDiff_fst).div hN h0

/-- The turned axis has length one. -/
theorem norm_turnedAxis {q : Fin 3 → ℝ} (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) :
    ‖turnedAxis q‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_eq_one]
  simp only [norm_eq_abs, sq_abs, turnedAxis, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + 1) * h

/-- The turned vertical direction has length one. -/
theorem norm_turnedUp {q : Fin 3 → ℝ} (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) :
    ‖turnedUp q‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, sqrt_eq_one]
  simp only [norm_eq_abs, sq_abs, turnedUp, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + 1) * h

/-- The turned axis and the turned vertical direction are orthogonal. -/
theorem inner_turnedAxis_turnedUp (q : Fin 3 → ℝ) : inner ℝ (turnedAxis q) (turnedUp q) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [turnedAxis, turnedUp]
  ring

/-- The turned axis depends smoothly on the stage and the time. -/
theorem contDiff_turnedAxis : ContDiff ℝ ∞ fun p => turnedAxis (quat p) := by
  have h := contDiff_quat
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (((h 0).pow 2).add ((h 1).pow 2)).sub ((h 2).pow 2)
  · exact (contDiff_const.mul (h 0)).mul (h 2)
  · exact (contDiff_const.mul (h 1)).mul (h 2)

/-- The turned vertical direction depends smoothly on the stage and the time. -/
theorem contDiff_turnedUp : ContDiff ℝ ∞ fun p => turnedUp (quat p) := by
  have h := contDiff_quat
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul (h 1)).mul (h 2)
  · exact ((contDiff_const.mul (h 0)).mul (h 1)).neg
  · exact (((h 0).pow 2).add ((h 2).pow 2)).sub ((h 1).pow 2)

/-! ### The moving edge -/

/-- **The moving edge** in the stage `u` at the time `t`: it leaves the source at `x = -5` and
follows the turned axis, with the turned vertical direction as its framing. -/
def beltCurve (u t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(t + 5) • turnedAxis (quat (u, t)) - !₂[5, 0, 0], turnedUp (quat (u, t))⟩

/-- **In the beginning the edge is the axis with a full twist of the framing.** -/
theorem beltCurve_zero (t : ℝ) : beltCurve 0 t = twistCurve t := by
  have h : quat (0, t) = ![cos (π * smoothTransition ((t + 1) / 2)),
      sin (π * smoothTransition ((t + 1) / 2)), 0] := by
    have e : π * smoothTransition ((t + 1) / 2) = 2 * quarter t := by
      unfold quarter
      ring
    have hN : size 0 t = 1 := by
      rw [size, sub_zero, one_mul, cos_sq_add_sin_sq]
      norm_num
    rw [e, cos_two_mul', sin_two_mul]
    simp only [quat, hN]
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
  refine tangentBundle_ext ?_ ?_
  · show (t + 5) • turnedAxis (quat (0, t)) - !₂[5, 0, 0] = !₂[t, 0, 0]
    rw [h]
    ext i
    fin_cases i <;> simp [turnedAxis]
  · show turnedUp (quat (0, t)) = (!₂[0, -sin (2 * π * smoothTransition ((t + 1) / 2)),
      cos (2 * π * smoothTransition ((t + 1) / 2))] : EuclideanSpace ℝ (Fin 3))
    rw [h, mul_assoc, sin_two_mul, cos_two_mul']
    ext i
    fin_cases i <;> simp [turnedUp]
    ring

/-- Where the quaternion is real, the edge is the axis with the vertical framing. -/
theorem beltCurve_of_quat {u t : ℝ} (h1 : quat (u, t) 1 = 0) (h2 : quat (u, t) 2 = 0) :
    beltCurve u t = axisCurve t := by
  have h0 : quat (u, t) 0 ^ 2 = 1 := by simpa [h1, h2] using quat_sq (u, t)
  refine tangentBundle_ext ?_ ?_
  · show (t + 5) • turnedAxis (quat (u, t)) - !₂[5, 0, 0] = !₂[t, 0, 0]
    ext i
    fin_cases i <;> simp [turnedAxis, h0, h1, h2]
  · show turnedUp (quat (u, t)) = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    ext i
    fin_cases i <;> simp [turnedUp, h0, h1, h2]

/-- **In the end the edge is the axis with the vertical framing.** -/
theorem beltCurve_one (t : ℝ) : beltCurve 1 t = axisCurve t :=
  beltCurve_of_quat (by simp [quat]) (by simp [quat])

/-- At the source and at the sink the framing is vertical all the time. -/
theorem beltCurve_ends (u : ℝ) :
    beltCurve u (-5) = axisCurve (-5) ∧ beltCurve u 5 = axisCurve 5 := by
  have h1 : quarter (-5) = 0 := by
    rw [quarter, smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  have h2 : quarter 5 = π / 2 := by
    rw [quarter, smoothTransition.one_of_one_le (by norm_num), mul_one]
  refine ⟨?_, beltCurve_of_quat (by simp [quat, h2]) (by simp [quat, h2])⟩
  have h3 : quat (u, -5) 1 = 0 := by simp [quat, h1]
  have h4 := quat_sq (u, -5)
  refine tangentBundle_ext ?_ ?_
  · show ((-5 : ℝ) + 5) • turnedAxis (quat (u, -5)) - !₂[5, 0, 0] = !₂[-5, 0, 0]
    rw [neg_add_cancel, zero_smul, zero_sub]
    ext i
    fin_cases i <;> simp
  · show turnedUp (quat (u, -5)) = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    ext i
    fin_cases i <;> simp [turnedUp, h3]
    linear_combination h4 - quat (u, -5) 1 * h3

/-- The points of the edge depend smoothly on the stage and the time, and its framing
continuously. -/
theorem contMDiff_beltCurve :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => (beltCurve p.1 p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => beltCurve p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 + 5) • turnedAxis (quat p) - !₂[5, 0, 0] :=
    ((contDiff_snd.add contDiff_const).smul contDiff_turnedAxis).sub contDiff_const
  exact ⟨h.contMDiff, (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
    (h.continuous.prodMk contDiff_turnedUp.continuous)⟩

/-- The framing is transversal to the edge. -/
theorem linearIndependent_beltCurve (u t : ℝ) :
    LinearIndependent ℝ ![curveVelocity (beltCurve u) univ t, (beltCurve u t).2] := by
  have hq := quat_sq (u, t)
  set a' : EuclideanSpace ℝ (Fin 3) := deriv (fun t => turnedAxis (quat (u, t))) t
  have h1 : HasDerivAt (fun t => turnedAxis (quat (u, t))) a' t :=
    ((contDiff_turnedAxis.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  have h2 := (((hasDerivAt_id t).add_const 5).smul h1).sub_const !₂[5, 0, 0]
  have hv : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity (beltCurve u) univ t)
      ((t + 5) • a' + (1 : ℝ) • turnedAxis (quat (u, t))) := by
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun t => (beltCurve u t).proj) univ t (1 : ℝ) = _
    rw [mfderivWithin_univ, mfderiv_eq_fderiv]
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h2.hasFDerivAt.fderiv).trans
      (one_smul ℝ _)
  have h3 : inner ℝ (turnedAxis (quat (u, t))) a' = 0 := by
    have h4 := h1.inner ℝ h1
    simp only [real_inner_self_eq_norm_sq, norm_turnedAxis (quat_sq _)] at h4
    have h5 := h4.unique (hasDerivAt_const t _)
    rw [real_inner_comm (turnedAxis (quat (u, t)))] at h5
    linarith
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hab' : a • ((t + 5) • a' + (1 : ℝ) • turnedAxis (quat (u, t))) +
      b • turnedUp (quat (u, t)) = 0 :=
    (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => a • x + b • y) hv.symm rfl).trans hab
  have ha := congrArg (inner ℝ (turnedAxis (quat (u, t)))) hab'
  simp only [inner_add_right, inner_smul_right, h3, inner_turnedAxis_turnedUp, inner_zero_right,
    real_inner_self_eq_norm_sq, norm_turnedAxis hq] at ha
  obtain rfl : a = 0 := by linarith
  have hb := congrArg norm hab'
  rw [zero_smul, zero_add, norm_smul, norm_turnedUp hq, norm_zero, mul_one, norm_eq_zero] at hb
  exact ⟨rfl, hb⟩

/-- The edge stays above the plane of its ends. -/
theorem beltCurve_nonneg {u t : ℝ} (hu : 0 ≤ u) (ht : -5 ≤ t) : 0 ≤ (beltCurve u t).proj 2 := by
  have hs : 0 ≤ sin (quarter t) := by
    have h0 := smoothTransition.nonneg ((t + 1) / 2)
    have h1 := smoothTransition.le_one ((t + 1) / 2)
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) h0)
      (by unfold quarter; nlinarith [pi_pos])
  have h : (beltCurve u t).proj 2 = (t + 5) * (2 * quat (u, t) 1 * quat (u, t) 2) := by
    simp [beltCurve, turnedAxis]
  have h' : 2 * quat (u, t) 1 * quat (u, t) 2 = 2 * (4 * ((1 - u) * cos (quarter t)) ^ 2 *
      (sin (quarter t) * u) / (size u t * size u t)) := by
    simp only [quat, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h, h']
  have := size_pos u t
  have : 0 ≤ t + 5 := by linarith
  positivity

/-- The distance from the source grows with the time. -/
theorem norm_beltCurve {u t : ℝ} (ht : -5 ≤ t) : ‖(beltCurve u t).proj + !₂[5, 0, 0]‖ = t + 5 := by
  show ‖(t + 5) • turnedAxis (quat (u, t)) - !₂[5, 0, 0] + !₂[5, 0, 0]‖ = t + 5
  rw [sub_add_cancel, norm_smul, norm_turnedAxis (quat_sq _), mul_one,
    norm_of_nonneg (by linarith)]

/-! ### Edges from the source to the sink -/

/-- The framed curves `F j` in space, run through from `-5` to `5`, are **edges from a source to a
sink**: they have the same ends with the same framings, and do not meet between them. -/
structure IsTheta {n : ℕ} (F : Fin n → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Prop where
  smooth : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (F j t).proj
  continuous : ∀ j, Continuous (F j)
  regular : ∀ j t, LinearIndependent ℝ ![curveVelocity (F j) univ t, (F j t).2]
  ends : ∀ i j, F i (-5) = F j (-5) ∧ F i 5 = F j 5
  apart : ∀ i j, ∀ t ∈ Icc (-5 : ℝ) 5, ∀ t' ∈ Icc (-5 : ℝ) 5,
    (F i t).proj = (F j t').proj → t = t' ∧ (i = j ∨ t = -5 ∨ t = 5)

variable {n : ℕ}

/-- The edge number `j` in the stage `u`: the moving edge for `j = 0`, and below it the others. -/
def thetaCurve (u : ℝ) (j : Fin n) : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  if (j : ℕ) = 0 then beltCurve u else
    graphCurve (fun t => j * (25 - t ^ 2)) fun t => (t ^ 2 - 25) / 4

/-- The edge number zero moves. -/
theorem thetaCurve_of_eq_zero (u : ℝ) {j : Fin n} (hj : (j : ℕ) = 0) :
    thetaCurve u j = beltCurve u :=
  if_pos hj

/-- The other edges do not move. -/
theorem thetaCurve_of_ne_zero (u : ℝ) {j : Fin n} (hj : (j : ℕ) ≠ 0) :
    thetaCurve u j = graphCurve (fun t => j * (25 - t ^ 2)) fun t => (t ^ 2 - 25) / 4 :=
  if_neg hj

/-- The ends of the edges and the framings there never change. -/
theorem thetaCurve_ends (u : ℝ) (j : Fin n) :
    thetaCurve u j (-5) = axisCurve (-5) ∧ thetaCurve u j 5 = axisCurve 5 := by
  by_cases hj : (j : ℕ) = 0
  · rw [thetaCurve_of_eq_zero u hj]
    exact beltCurve_ends u
  · rw [thetaCurve_of_ne_zero u hj]
    constructor <;> refine tangentBundle_ext ?_ rfl <;> ext i <;> fin_cases i <;>
      norm_num [graphCurve, axisCurve, spaceCurve]

/-- The moving edge meets the others only at its ends. -/
theorem eq_of_proj_beltCurve_eq {u : ℝ} (hu : 0 ≤ u) {y t t' : ℝ} (ht : t ∈ Icc (-5 : ℝ) 5)
    (ht' : t' ∈ Icc (-5 : ℝ) 5)
    (e : (beltCurve u t).proj = !₂[t', y * (25 - t' ^ 2), (t' ^ 2 - 25) / 4]) :
    t = t' ∧ (t = -5 ∨ t = 5) := by
  have h2 := beltCurve_nonneg hu ht.1
  rw [e] at h2
  have h3 : 0 ≤ (t' ^ 2 - 25) / 4 := h2
  have h4 : t' = -5 ∨ t' = 5 := by
    have h5 : (t' + 5) * (t' - 5) = 0 := by nlinarith [ht'.1, ht'.2]
    exact (mul_eq_zero.1 h5).imp (fun h => by linarith) fun h => by linarith
  have h5 := norm_beltCurve (u := u) ht.1
  have h7 : t' ^ 2 = 25 := by rcases h4 with rfl | rfl <;> norm_num
  rw [e, EuclideanSpace.norm_eq, Fin.sum_univ_three] at h5
  simp [h7, sqrt_sq (show 0 ≤ t' + 5 by linarith [ht'.1])] at h5
  subst h5
  exact ⟨rfl, h4⟩

/-- The points of the edges depend smoothly on the stage and the time, and their framings
continuously. -/
theorem contMDiff_thetaCurve (j : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => (thetaCurve p.1 j p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => thetaCurve p.1 j p.2 := by
  by_cases hj : (j : ℕ) = 0
  · simp only [thetaCurve_of_eq_zero _ hj]
    exact contMDiff_beltCurve
  · simp only [thetaCurve_of_ne_zero _ hj]
    have h := (contMDiff_graph (g := fun t => (j : ℝ) * (25 - t ^ 2))
      (k := fun t => (t ^ 2 - 25) / 4) (by fun_prop) (by fun_prop)).comp
        (contDiff_snd (E := ℝ)).contMDiff
    exact ⟨h, (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (h.continuous.prodMk (continuous_const
        (y := (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))))⟩

/-- **The edges meet only in the source and in the sink**, in every stage. -/
theorem isTheta_thetaCurve {u : ℝ} (hu : 0 ≤ u) : IsTheta (thetaCurve (n := n) u) := by
  have h0 : ∀ {j : Fin n}, (j : ℕ) = 0 → thetaCurve u j = beltCurve u := thetaCurve_of_eq_zero u
  have h1 : ∀ {j : Fin n}, (j : ℕ) ≠ 0 → thetaCurve u j = _ := thetaCurve_of_ne_zero u
  have hp : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  refine ⟨fun j => ((contMDiff_thetaCurve j).1.comp hp.contMDiff :),
    fun j => ((contMDiff_thetaCurve j).2.comp hp.continuous :),
    fun j t => ?_, fun i j => ⟨(thetaCurve_ends u i).1.trans (thetaCurve_ends u j).1.symm,
      (thetaCurve_ends u i).2.trans (thetaCurve_ends u j).2.symm⟩, fun i j t ht t' ht' e => ?_⟩
  · by_cases hj : (j : ℕ) = 0
    · rw [h0 hj]
      exact linearIndependent_beltCurve u t
    · rw [h1 hj]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have hv := curveVelocity_graph (g := fun t => (j : ℝ) * (25 - t ^ 2))
        (k := fun t => (t ^ 2 - 25) / 4) (t := t) (DifferentiableAt.hasDerivAt (by fun_prop))
        (DifferentiableAt.hasDerivAt (by fun_prop))
      have hab' : a • (!₂[1, deriv (fun t => (j : ℝ) * (25 - t ^ 2)) t,
          deriv (fun t : ℝ => (t ^ 2 - 25) / 4) t] : EuclideanSpace ℝ (Fin 3)) +
            b • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 :=
        (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => a • x + b • y) hv.symm rfl).trans hab
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hab'
      have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hab'
      simp at e0 e2
      subst e0
      exact ⟨rfl, by simpa using e2⟩
  · by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
    · obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
      rw [h0 hi] at e
      have h1 := norm_beltCurve (u := u) ht.1
      rw [e, norm_beltCurve ht'.1] at h1
      exact ⟨by linarith, .inl rfl⟩
    · rw [h0 hi, h1 hj] at e
      exact (eq_of_proj_beltCurve_eq hu ht ht' e).imp_right .inr
    · rw [h1 hi, h0 hj] at e
      obtain ⟨rfl, h⟩ := eq_of_proj_beltCurve_eq hu ht' ht e.symm
      exact ⟨rfl, .inr h⟩
    · rw [h1 hi, h1 hj] at e
      obtain rfl : t = t' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      have h1 : (i : ℝ) * (25 - t ^ 2) = j * (25 - t ^ 2) :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
      refine ⟨rfl, (mul_eq_mul_right_iff.1 h1).imp (fun h => Fin.ext (Nat.cast_injective h))
        fun h => ?_⟩
      have h5 : (t + 5) * (t - 5) = 0 := by linear_combination -h
      exact (mul_eq_zero.1 h5).imp (fun h => by linarith) fun h => by linarith

/-- The velocity of the edge number `j` at the two ends of the motion. -/
def thetaVelocity (j : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, -(2 * j * t), if (j : ℕ) = 0 then 0 else t / 2]

/-- At the two ends of the motion the edges have these velocities. -/
theorem curveVelocity_thetaCurve {u : ℝ} (hu : u = 0 ∨ u = 1) (j : Fin n) (t : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity (thetaCurve u j) univ t) (thetaVelocity j t) := by
  by_cases hj : (j : ℕ) = 0
  · have ha : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity axisCurve univ t) !₂[1, 0, 0] :=
      curveVelocity_graph (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    rw [thetaCurve_of_eq_zero u hj,
      show thetaVelocity j t = !₂[1, 0, 0] by simp [thetaVelocity, hj]]
    rcases hu with rfl | rfl
    · rw [show beltCurve 0 = twistCurve from funext beltCurve_zero]
      exact (curveVelocity_twistCurve t).trans ha
    · rwa [show beltCurve 1 = axisCurve from funext beltCurve_one]
  · rw [thetaCurve_of_ne_zero u hj]
    refine (curveVelocity_graph (g' := -(2 * j * t)) (k' := t / 2) ?_ ?_).trans
      (by simp only [thetaVelocity, if_neg hj])
    · refine (((hasDerivAt_pow 2 t).const_sub 25).const_mul (j : ℝ)).congr_deriv ?_
      norm_num
      ring
    · refine (((hasDerivAt_pow 2 t).sub_const 25).div_const 4).congr_deriv ?_
      norm_num
      ring

/-- Inside the standard ball only the moving edge is seen. -/
theorem iUnion_pieceFrames_inter [NeZero n] (u : ℝ) :
    (⋃ j : Fin n, pieceFrames (thetaCurve u j)) ∩ pairsOver standardBall =
      pieceFrames (beltCurve u) ∩ pairsOver standardBall := by
  refine Subset.antisymm (fun x ⟨hx, hB⟩ => ?_) fun x ⟨hx, hB⟩ =>
    ⟨mem_iUnion.2 ⟨0, by rwa [thetaCurve_of_eq_zero u (by simp)]⟩, hB⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  by_cases h0 : (j : ℕ) = 0
  · rw [thetaCurve_of_eq_zero u h0] at hj
    exact ⟨hj, hB⟩
  · rw [thetaCurve_of_ne_zero u h0] at hj
    obtain ⟨t, _, a, b, c, _, _, rfl⟩ := hj
    have h1 : |t| ≤ 3 := hB 0
    have h2 : |(t ^ 2 - 25) / 4| ≤ 3 := hB 2
    have h3 := (abs_le.1 h2).1
    have h4 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    linarith

/-- Outside the standard ball the edges are the same at the two ends of the motion. -/
theorem iUnion_pieceFrames_sdiff :
    (⋃ j : Fin n, pieceFrames (thetaCurve 0 j)) \ pairsOver standardBall =
      (⋃ j : Fin n, pieceFrames (thetaCurve 1 j)) \ pairsOver standardBall := by
  rw [iUnion_sdiff, iUnion_sdiff]
  refine iUnion_congr fun j => ?_
  by_cases h0 : (j : ℕ) = 0
  · rw [thetaCurve_of_eq_zero 0 h0, thetaCurve_of_eq_zero 1 h0,
      show beltCurve 0 = twistCurve from funext beltCurve_zero,
      show beltCurve 1 = axisCurve from funext beltCurve_one]
    exact pieceFrames_twist_sdiff
  · rw [thetaCurve_of_ne_zero 0 h0, thetaCurve_of_ne_zero 1 h0]

end Skein.BeltTrick

end
