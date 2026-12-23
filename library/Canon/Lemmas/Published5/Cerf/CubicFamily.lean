/-
The critical points of the model of a birth, and of a cut-off of the model.
-/
import Canon.Published5.Cerf.BirthModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The model of a birth

We find the critical points of the functions `birthModel σ` and their second derivatives, and change
the function `birthModel η` to `birthModel (-η)` in a small ball without making other critical
points.

## Main definitions

* `Published5.Cerf.birthSize ρ`: the parameter `η` that belongs to the ball of the radius `ρ`.
* `Published5.Cerf.cutBirth ρ s`: the functions that agree with `birthModel s` on the ball of the
  radius `ρ` and with `birthModel η` outside the ball of the radius `2 * ρ`.

## Main results

* `Published5.Cerf.fderiv_birthModel_eq_zero_iff`: the critical points of the model.
* `Published5.Cerf.fderiv_cutBirth_eq_zero`: the critical points of the cut-off functions are in the
  smaller ball.
-/

open Metric Set
open scoped ContDiff

noncomputable section

namespace Published5.Cerf

/-! ### The derivatives of the model -/

/-- The derivative of the model. -/
theorem hasFDerivAt_birthModel (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (birthModel σ) ((3 * x 0 ^ 2 + σ) • (EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) - (2 * x 1) • EuclideanSpace.proj 1 +
        (2 * x 2) • EuclideanSpace.proj 2 + (2 * x 3) • EuclideanSpace.proj 3) x := by
  have hp : ∀ i : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have h := ((((hp 0).pow 3).add ((hp 0).const_mul σ)).sub ((hp 1).pow 2)).add ((hp 2).pow 2)
    |>.add ((hp 3).pow 2)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- The model is smooth. -/
theorem contDiff_birthModel (σ : ℝ) : ContDiff ℝ ∞ (birthModel σ) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  exact (((((hp 0).pow 3).add (contDiff_const.mul (hp 0))).sub ((hp 1).pow 2)).add
    ((hp 2).pow 2)).add ((hp 3).pow 2)

/-- The critical points of the model. -/
theorem fderiv_birthModel_eq_zero_iff {σ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} :
    fderiv ℝ (birthModel σ) x = 0 ↔ 3 * x 0 ^ 2 + σ = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [(hasFDerivAt_birthModel σ x).fderiv]
  constructor
  · intro h
    have e := fun i : Fin 4 => congrArg
      (fun φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => φ (EuclideanSpace.single i 1)) h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp [h0, h1, h2, h3]

/-- The second derivative of the model. -/
theorem fderiv_fderiv_birthModel (σ : ℝ) (x u v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fderiv ℝ (birthModel σ)) x u v =
      6 * x 0 * u 0 * v 0 - 2 * u 1 * v 1 + 2 * u 2 * v 2 + 2 * u 3 * v 3 := by
  have h0 : fderiv ℝ (birthModel σ) = fun x => (3 * x 0 ^ 2 + σ) • (EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) - (2 * x 1) • EuclideanSpace.proj 1 +
        (2 * x 2) • EuclideanSpace.proj 2 + (2 * x 3) • EuclideanSpace.proj 3 :=
    funext fun x => (hasFDerivAt_birthModel σ x).fderiv
  have hp : ∀ i : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have h := (((((((hp 0).pow 2).const_mul 3).add_const σ).smul_const (EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).sub (((hp 1).const_mul 2).smul_const
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))).add
      (((hp 2).const_mul 2).smul_const
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))).add
      (((hp 3).const_mul 2).smul_const
        (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
  rw [h0]
  refine (congrArg (fun φ => φ u v) h.fderiv).trans ?_
  simp [-mul_eq_mul_right_iff]
  ring

/-! ### The cut-off model -/

/-- A bump function that is `1` on the unit ball and `0` outside the ball of radius two. -/
def birthBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump function has a bounded derivative. -/
theorem exists_lipschitz_birthBump :
    ∃ C, LipschitzWith C (birthBump : EuclideanSpace ℝ (Fin 4) → ℝ) :=
  (birthBump.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport birthBump.hasCompactSupport
    one_ne_zero

/-- A bound for the derivative of the bump function. -/
def bumpSlope : ℝ := exists_lipschitz_birthBump.choose

/-- The bound is not negative. -/
theorem bumpSlope_nonneg : 0 ≤ bumpSlope := NNReal.coe_nonneg _

/-- The parameter of the model that belongs to the ball of the radius `ρ`. -/
def birthSize (ρ : ℝ) : ℝ := ρ ^ 2 / (4 * (1 + bumpSlope))

/-- The parameter is positive. -/
theorem birthSize_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < birthSize ρ := by
  have := bumpSlope_nonneg
  unfold birthSize
  positivity

/-- The parameter is small. -/
theorem birthSize_mul (ρ : ℝ) : birthSize ρ * (1 + bumpSlope) = ρ ^ 2 / 4 := by
  have := bumpSlope_nonneg
  unfold birthSize
  field_simp

/-- The bump function that is `1` on the ball of the radius `ρ` and `0` outside the ball of the
radius `2 * ρ`. -/
def scaledBump (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ := birthBump (ρ⁻¹ • x)

/-- The scaled bump function is smooth. -/
theorem contDiff_scaledBump (ρ : ℝ) : ContDiff ℝ ∞ (scaledBump ρ) :=
  birthBump.contDiff.comp (contDiff_const_smul _)

/-- The scaled bump function is `1` on the smaller ball. -/
theorem scaledBump_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ ρ) :
    scaledBump ρ x = 1 :=
  birthBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    exact (inv_mul_le_one₀ hρ).2 hx))

/-- The scaled bump function vanishes outside the larger ball. -/
theorem scaledBump_of_le_norm {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 2 * ρ ≤ ‖x‖) : scaledBump ρ x = 0 :=
  birthBump.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    exact (le_inv_mul_iff₀ hρ).2 ((mul_comm _ _).trans_le hx))

/-- The derivative of the scaled bump function vanishes on the smaller ball. -/
theorem fderiv_scaledBump_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ ≤ ρ) : fderiv ℝ (scaledBump ρ) x = 0 := by
  refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [scaledBump_of_norm_le hρ hx]
  exact birthBump.le_one

/-- A bound for the derivative of the scaled bump function. -/
theorem norm_fderiv_scaledBump_le {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (scaledBump ρ) x‖ ≤ bumpSlope / ρ := by
  have h : HasFDerivAt (scaledBump ρ) ((fderiv ℝ birthBump (ρ⁻¹ • x)).comp
      (ρ⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
    ((birthBump.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul ρ⁻¹)
  rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_inv,
    Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_fderiv_le_of_lipschitz ℝ exists_lipschitz_birthBump.choose_spec) (inv_nonneg.2 hρ.le)

/-- The functions that agree with `birthModel s` on the ball of the radius `ρ` and with
`birthModel η` outside the ball of the radius `2 * ρ`, for `η = birthSize ρ`. -/
def cutBirth (ρ s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  birthModel (birthSize ρ) x - (birthSize ρ - s) * (scaledBump ρ x * x 0)

/-- The cut-off functions on the smaller ball. -/
theorem cutBirth_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ ≤ ρ) : cutBirth ρ s x = birthModel s x := by
  unfold cutBirth birthModel
  rw [scaledBump_of_norm_le hρ hx]
  ring

/-- The derivative of the cut-off functions. -/
theorem hasFDerivAt_cutBirth (ρ s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : HasFDerivAt (cutBirth ρ s)
    ((3 * x 0 ^ 2 + birthSize ρ - (birthSize ρ - s) * scaledBump ρ x) •
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) -
      ((birthSize ρ - s) * x 0) • fderiv ℝ (scaledBump ρ) x -
      (2 * x 1) • EuclideanSpace.proj 1 + (2 * x 2) • EuclideanSpace.proj 2 +
      (2 * x 3) • EuclideanSpace.proj 3) x := by
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have hb : HasFDerivAt (scaledBump ρ) (fderiv ℝ (scaledBump ρ) x) x :=
    ((contDiff_scaledBump ρ).differentiable (by simp) x).hasFDerivAt
  refine ((hasFDerivAt_birthModel _ x).sub
    ((hb.mul hp).const_mul (birthSize ρ - s))).congr_fderiv ?_
  ext v
  simp
  ring

/-- The critical points of the cut-off functions are in the smaller ball, on the first axis. -/
theorem fderiv_cutBirth_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-birthSize ρ) (birthSize ρ)) {x : EuclideanSpace ℝ (Fin 4)}
    (h : fderiv ℝ (cutBirth ρ s) x = 0) :
    ‖x‖ ≤ ρ ∧ 3 * x 0 ^ 2 + s = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [(hasFDerivAt_cutBirth ρ s x).fderiv] at h
  have e := fun i : Fin 4 => congrArg
    (fun φ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => φ (EuclideanSpace.single i 1)) h
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp at e0 e1 e2 e3
  have hl := bumpSlope_nonneg
  have hsz := birthSize_pos hρ
  have hsm := birthSize_mul ρ
  rcases le_or_gt ‖x‖ ρ with hx | hx
  · rw [fderiv_scaledBump_of_norm_le hρ hx, scaledBump_of_norm_le hρ hx] at e0
    rw [fderiv_scaledBump_of_norm_le hρ hx] at e1 e2 e3
    simp at e0 e1 e2 e3
    exact ⟨hx, by linarith, e1, e2, e3⟩
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, birthSize ρ - s = 2 * m := ⟨(birthSize ρ - s) / 2, by ring⟩
    have hm0 : 0 ≤ m := by linarith [hs.2]
    have hm1 : m ≤ birthSize ρ := by linarith [hs.1]
    rw [hm] at e0 e1 e2 e3
    set d : Fin 4 → ℝ := fun i => fderiv ℝ (scaledBump ρ) x (EuclideanSpace.single i 1) with hd
    have he : ∀ i : Fin 4, |d i| ≤ bumpSlope / ρ := fun i => by
      have h1 := (fderiv ℝ (scaledBump ρ) x).le_opNorm (EuclideanSpace.single i 1)
      rw [PiLp.norm_single, norm_one, mul_one] at h1
      exact h1.trans (norm_fderiv_scaledBump_le hρ x)
    have hk : ∀ i, (m * d i) ^ 2 ≤ ρ ^ 2 / 16 := fun i => by
      have h1 : |m * d i| ≤ ρ / 4 := by
        rw [abs_mul, abs_of_nonneg hm0]
        calc m * |d i| ≤ birthSize ρ * (bumpSlope / ρ) :=
              mul_le_mul hm1 (he i) (abs_nonneg _) hsz.le
          _ = birthSize ρ * bumpSlope / ρ := by ring
          _ ≤ ρ / 4 := by
              rw [div_le_iff₀ hρ]
              nlinarith
      have h2 := abs_le.1 h1
      nlinarith [h2.1, h2.2]
    have hsq : ∀ {y k : ℝ}, y ^ 2 = k ^ 2 * x 0 ^ 2 → k ^ 2 ≤ ρ ^ 2 / 16 → y ^ 2 ≤ x 0 ^ 2 / 16 :=
      fun {y k} hy hk => by
        have h1 : k ^ 2 ≤ 1 / 16 := by nlinarith
        nlinarith [sq_nonneg (x 0)]
    have h1 : x 1 ^ 2 ≤ x 0 ^ 2 / 16 := hsq (k := m * d 1) (by
      have : x 1 = -(m * d 1 * x 0) := by linear_combination (-1 / 2) * e1
      rw [this]; ring) (hk 1)
    have h2 : x 2 ^ 2 ≤ x 0 ^ 2 / 16 := hsq (k := m * d 2) (by
      have : x 2 = m * d 2 * x 0 := by linear_combination (1 / 2) * e2
      rw [this]; ring) (hk 2)
    have h3 : x 3 ^ 2 ≤ x 0 ^ 2 / 16 := hsq (k := m * d 3) (by
      have : x 3 = m * d 3 * x 0 := by linear_combination (1 / 2) * e3
      rw [this]; ring) (hk 3)
    have hn : ρ ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      have h4 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp
      rw [← h4]
      nlinarith
    have hsb : m * scaledBump ρ x ≤ birthSize ρ :=
      (mul_le_mul hm1 birthBump.le_one birthBump.nonneg hsz.le).trans_eq (mul_one _)
    have h4 : 3 * x 0 ^ 2 = 2 * (m * scaledBump ρ x) - birthSize ρ + 2 * x 0 * (m * d 0) := by
      linear_combination e0
    have h5 : 2 * x 0 * (m * d 0) ≤ x 0 ^ 2 + (m * d 0) ^ 2 := two_mul_le_add_sq _ _
    have h6 : 2 * (m * scaledBump ρ x) - birthSize ρ ≤ ρ ^ 2 / 4 := by nlinarith
    have := pow_pos hρ 2
    linarith [hk 0]

end Published5.Cerf
