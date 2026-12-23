/-
Flat coordinates on the end of the twisted solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Frame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Flat coordinates on the end

Where the metric factor is `1 / σ` the solid torus is the flat cylinder: with `w = exp (u 2 + i θ)`
and `θ = -(u 1 + s u 0)` the point `(u 0, w)` has the coordinate fields `e 0`,
`sin θ e 1 - cos θ e 2` and `cos θ e 1 + sin θ e 2`, an orthonormal frame of the orientation of
`e`.  Two points agree up to the periods of the solid torus exactly when they differ by an
element of the lattice spanned by `(ℓ, -s ℓ, 0)` and `(0, 2π, 0)` for the core length `ℓ`, whose
second coordinates are dense for an irrational twist.

## Main definitions

* `SeibergWitten.SolidTorus.endMap`: the coordinates.
* `SeibergWitten.SolidTorus.endRotation`: the matrix of the coordinate fields in the frame.
* `SeibergWitten.SolidTorus.endLattice`: the periods.

## Main results

* `SeibergWitten.SolidTorus.fderiv_endMap_single`: the coordinate fields.
* `SeibergWitten.SolidTorus.exists_endMap_add_iff`: the periods.
* `SeibergWitten.SolidTorus.exists_endMap_eq`: the coordinates cover the complement of the core.
* `SeibergWitten.SolidTorus.dense_endLattice`: the second coordinates of the periods are dense.
-/

open Set Real

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ : ℝ}

/-- The angle in the disc of the coordinates. -/
def endAngle (s : ℝ) (u : Fin 3 → ℝ) : ℝ := -(u 1 + s * u 0)

/-- The coordinates of the end. -/
def endMap (s : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0, exp (u 2) * cos (endAngle s u), exp (u 2) * sin (endAngle s u)]

/-- The coordinate fields in the frame of the solid torus. -/
def endRotation (s : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, sin (endAngle s u), -cos (endAngle s u);
    0, cos (endAngle s u), sin (endAngle s u)]

/-- The periods of the coordinates. -/
def endLattice (s ℓ : ℝ) : AddSubgroup (Fin 3 → ℝ) where
  carrier := {l | ∃ m n : ℤ, l = ![(m : ℝ) * ℓ, -(s * (m * ℓ)) + 2 * π * n, 0]}
  zero_mem' := ⟨0, 0, by funext i; fin_cases i <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by simp; constructor <;> ring⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, by simp; ring⟩

theorem mem_endLattice {l : Fin 3 → ℝ} :
    l ∈ endLattice s ℓ ↔ ∃ m n : ℤ, l = ![(m : ℝ) * ℓ, -(s * (m * ℓ)) + 2 * π * n, 0] :=
  Iff.rfl

theorem coreDistSq_endMap (s : ℝ) (u : Fin 3 → ℝ) :
    coreDistSq (endMap s u) = exp (2 * u 2) := by
  rw [two_mul, exp_add]
  simp [coreDistSq, endMap]
  linear_combination exp (u 2) * exp (u 2) * cos_sq_add_sin_sq (endAngle s u)

theorem contDiff_endAngle {n : WithTop ℕ∞} : ContDiff ℝ n (endAngle s) :=
  ((contDiff_apply ℝ ℝ 1).add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))).neg

theorem contDiff_endMap {n : WithTop ℕ∞} : ContDiff ℝ n (endMap s) := contDiff_pi.2 fun i => by
  fin_cases i
  · exact contDiff_apply ℝ ℝ 0
  · exact (contDiff_apply ℝ ℝ 2).exp.mul contDiff_endAngle.cos
  · exact (contDiff_apply ℝ ℝ 2).exp.mul contDiff_endAngle.sin

/-- The differential of the coordinates. -/
theorem fderiv_endMap (u v : Fin 3 → ℝ) :
    fderiv ℝ (endMap s) u v = ![v 0,
      exp (u 2) * (v 2 * cos (endAngle s u) + (v 1 + s * v 0) * sin (endAngle s u)),
      exp (u 2) * (v 2 * sin (endAngle s u) - (v 1 + s * v 0) * cos (endAngle s u))] := by
  have hθ : HasFDerivAt (endAngle s)
      (-(ContinuousLinearMap.proj 1 + s • ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) u :=
    ((hasFDerivAt_apply 1 u).add ((hasFDerivAt_apply 0 u).const_mul s)).neg
  have he := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 u).exp
  have hd : DifferentiableAt ℝ (endMap s) u := contDiff_endMap.differentiable (n := 1) one_ne_zero u
  funext i
  rw [show fderiv ℝ (endMap s) u v i = fderiv ℝ (fun z => endMap s z i) u v by
    rw [fderiv_pi fun j => differentiableAt_pi.1 hd j]; rfl]
  fin_cases i
  · simp [endMap, fderiv_apply]
  · have h : HasFDerivAt (fun z => endMap s z 1) _ u := he.mul hθ.cos
    simp [h.fderiv]
    ring
  · have h : HasFDerivAt (fun z => endMap s z 2) _ u := he.mul hθ.sin
    simp [h.fderiv]
    ring

/-- **The coordinate fields** are the rotated frame where the metric factor is `1 / σ`. -/
theorem fderiv_endMap_single {u : Fin 3 → ℝ} (hq : q (exp (2 * u 2)) = (exp (2 * u 2))⁻¹)
    (i : Fin 3) :
    fderiv ℝ (endMap s) u (Pi.single i 1) =
      ∑ k, endRotation s u i k • frameField q s k (endMap s u) := by
  have hscale : scale q (endMap s u) = exp (u 2) := by
    rw [scale, radialScale, coreDistSq_endMap, hq, sqrt_inv, inv_inv, two_mul, exp_add,
      sqrt_mul_self (exp_pos _).le]
  rw [fderiv_endMap, sum_smul_frameField, hscale]
  fin_cases i <;> simp [endRotation, endMap] <;> ring_nf <;> simp

theorem endRotation_mul_transpose (s : ℝ) (u : Fin 3 → ℝ) :
    endRotation s u * (endRotation s u).transpose = 1 := by
  have h := sin_sq_add_cos_sq (endAngle s u)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem det_endRotation (s : ℝ) (u : Fin 3 → ℝ) : (endRotation s u).det = 1 := by
  simp [endRotation, Matrix.det_fin_three]
  linear_combination sin_sq_add_cos_sq (endAngle s u)

/-- **The periods.** -/
theorem exists_endMap_add_iff {u v : Fin 3 → ℝ} :
    (∃ m : ℤ, endMap s v = endMap s u + Pi.single 0 ((m : ℝ) * ℓ)) ↔ v - u ∈ endLattice s ℓ := by
  have hc : ∀ x : Fin 3 → ℝ, endMap s x 0 = x 0 := fun _ => rfl
  constructor
  · rintro ⟨m, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [endMap] at h0 h1 h2
    have he : exp (v 2) = exp (u 2) := by
      refine (pow_left_inj₀ (exp_pos _).le (exp_pos _).le two_ne_zero).1 ?_
      linear_combination
        (exp (v 2) * cos (endAngle s v) + exp (u 2) * cos (endAngle s u)) * h1 +
        (exp (v 2) * sin (endAngle s v) + exp (u 2) * sin (endAngle s u)) * h2 -
        exp (v 2) ^ 2 * sin_sq_add_cos_sq (endAngle s v) +
        exp (u 2) ^ 2 * sin_sq_add_cos_sq (endAngle s u)
    rw [he] at h1 h2
    have hcos := mul_left_cancel₀ (exp_pos _).ne' h1
    have hsin := mul_left_cancel₀ (exp_pos _).ne' h2
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hcos hsin)
    refine ⟨m, -n, ?_⟩
    funext i
    fin_cases i
    · simp
      linarith
    · simp [endAngle] at hn ⊢
      linear_combination -hn - s * h0
    · simp [exp_injective he]
  · rintro ⟨m, n, h⟩
    refine ⟨m, ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    have hθ : endAngle s v = endAngle s u + ((-n : ℤ) : ℝ) * (2 * π) := by
      simp [endAngle]
      linear_combination -h1 - s * h0
    funext i
    fin_cases i
    · simp [endMap]
      linarith
    · simp only [endMap, hθ, cos_add_int_mul_two_pi]
      simp [show v 2 = u 2 by linarith]
    · simp only [endMap, hθ, sin_add_int_mul_two_pi]
      simp [show v 2 = u 2 by linarith]

/-- The coordinates cover the complement of the core. -/
theorem exists_endMap_eq {y : Fin 3 → ℝ} (hy : 0 < coreDistSq y) :
    ∃ u, endMap s u = y ∧ exp (2 * u 2) = coreDistSq y := by
  set z : ℂ := ⟨y 1, y 2⟩
  have hn : ‖z‖ ^ 2 = coreDistSq y := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, coreDistSq, sq]
  have hz : z ≠ 0 := fun h => by
    rw [h] at hn
    simp at hn
    linarith
  refine ⟨![y 0, -(z.arg + s * y 0), log ‖z‖], ?_, ?_⟩
  · have h1 : endAngle s ![y 0, -(z.arg + s * y 0), log ‖z‖] = z.arg := by simp [endAngle]
    funext i
    fin_cases i
    · rfl
    · show exp (log ‖z‖) * cos (endAngle s _) = z.re
      rw [h1, exp_log (norm_pos_iff.2 hz), Complex.norm_mul_cos_arg]
    · show exp (log ‖z‖) * sin (endAngle s _) = z.im
      rw [h1, exp_log (norm_pos_iff.2 hz), Complex.norm_mul_sin_arg]
  · rw [← hn]
    simp [two_mul, exp_add, exp_log (norm_pos_iff.2 hz), sq]

/-- **The second coordinates of the periods are dense** for an irrational twist. -/
theorem dense_endLattice (hs : Irrational (s * ℓ / (2 * π))) :
    Dense {x : ℝ | ∃ l ∈ endLattice s ℓ, l 1 = x} := by
  have h := dense_addSubgroupClosure_pair_iff.2 (show Irrational (-(s * ℓ) / (2 * π)) by
    rw [neg_div]; exact hs.neg)
  refine h.mono fun x hx => ?_
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
  exact ⟨_, ⟨m, n, rfl⟩, by simp; ring⟩

end SeibergWitten.SolidTorus

end
