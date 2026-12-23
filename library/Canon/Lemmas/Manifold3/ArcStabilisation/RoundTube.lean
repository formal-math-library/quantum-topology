/-
The round tube about a half circle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.ArcStabilisation
import Canon.Manifold3.Stabilisation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The round tube about a half circle

The tube `Manifold3.stabilisationTube ≤ 0` about the upper half of the unit circle in the plane
`y = 0` has coordinates: the angle `π t` along the circle and a point `w` of the plane across it.

## Main definitions

* `Manifold3.ArcStabilisation.roundTube`: the coordinates of the tube.

## Main results

* `Manifold3.ArcStabilisation.isLocalDiffeomorphAt_roundTube`,
  `Manifold3.ArcStabilisation.injOn_roundTube`: they are a diffeomorphism.
* `Manifold3.ArcStabilisation.exists_roundTube_eq`: they cover the tube.
-/

open Set Filter Function Metric Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

/-- The radius of the circle through the points with second coordinate `w` of the round tube. -/
def tubeRadius (w : ℂ) : ℝ := √(1 + w.re / 4)

/-- The coordinates of the round tube about the upper half of the unit circle. -/
def roundTube (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[tubeRadius p.2 * cos (π * p.1), p.2.im / 4, tubeRadius p.2 * sin (π * p.1)]

/-- The domain of the coordinates. -/
def tubeDomain : Set (ℝ × ℂ) := Ioo (-1 / 2) (3 / 2) ×ˢ ball 0 2

variable {p : ℝ × ℂ} {w : ℂ}

/-- The square of the radius is not small. -/
theorem one_half_lt (hw : ‖w‖ < 2) : 1 / 2 < 1 + w.re / 4 := by
  have := (abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)).1
  linarith

/-- The square of the radius. -/
theorem tubeRadius_sq (hw : ‖w‖ < 2) : tubeRadius w ^ 2 = 1 + w.re / 4 :=
  sq_sqrt (by linarith [one_half_lt hw])

/-- The radius is positive. -/
theorem tubeRadius_pos (hw : ‖w‖ < 2) : 0 < tubeRadius w :=
  sqrt_pos.2 (by linarith [one_half_lt hw])

/-- The square of the distance from the axis of rotation. -/
theorem roundTube_sq (hw : ‖p.2‖ < 2) :
    roundTube p 0 ^ 2 + roundTube p 2 ^ 2 = 1 + p.2.re / 4 := by
  rw [← tubeRadius_sq hw]
  simp only [roundTube, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val]
  nlinarith [cos_sq_add_sin_sq (π * p.1)]

/-- The function of the tube in its coordinates. -/
theorem stabilisationTube_roundTube (hw : ‖p.2‖ < 2) :
    stabilisationTube (roundTube p) = (‖p.2‖ ^ 2 - 1) / 16 := by
  rw [stabilisationTube, roundTube_sq hw, Complex.sq_norm, Complex.normSq_apply]
  simp only [roundTube, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The tube leaves the lower half-space at its start and returns to it at its end. -/
theorem roundTube_two_nonpos_iff (hp : p ∈ tubeDomain) :
    roundTube p 2 ≤ 0 ↔ p.1 ≤ 0 ∨ 1 ≤ p.1 := by
  have hr := tubeRadius_pos (mem_ball_zero_iff.1 hp.2)
  have h1 : roundTube p 2 = tubeRadius p.2 * sin (π * p.1) := rfl
  rw [h1, ← not_lt, mul_pos_iff_of_pos_left hr, not_lt]
  have hπ := pi_pos
  constructor
  · intro h
    by_contra! h2
    exact h.not_gt (sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
  · rintro (h | h)
    · exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [hp.1.1])
    · have h2 := sin_nonneg_of_nonneg_of_le_pi (x := π * p.1 - π) (by nlinarith)
        (by nlinarith [hp.1.2])
      rw [sin_sub_pi] at h2
      linarith

/-- The coordinates are injective. -/
theorem injOn_roundTube : InjOn roundTube tubeDomain := fun p hp p' hp' h => by
  have hw := mem_ball_zero_iff.1 hp.2
  have hw' := mem_ball_zero_iff.1 hp'.2
  have h1 : p.2 = p'.2 := by
    refine Complex.ext ?_ ?_
    · have h1 := roundTube_sq hw
      rw [h, roundTube_sq hw'] at h1
      linarith
    · have h1 : p.2.im / 4 = p'.2.im / 4 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
      linarith
  have hr := (tubeRadius_pos hw).ne'
  have hc : tubeRadius p.2 * cos (π * p.1) = tubeRadius p'.2 * cos (π * p'.1) :=
    congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
  have hs : tubeRadius p.2 * sin (π * p.1) = tubeRadius p'.2 * sin (π * p'.1) :=
    congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
  rw [← h1] at hc hs
  have h2 := Real.Angle.cos_sin_inj (mul_left_cancel₀ hr hc) (mul_left_cancel₀ hr hs)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
  have hπ := pi_pos
  have h3 : p.1 - p'.1 = 2 * k := by
    have : π * (p.1 - p'.1) = π * (2 * k) := by linarith
    exact mul_left_cancel₀ hπ.ne' this
  have h4 : k = 0 := by
    have h5 : (-1 : ℝ) < k := by linarith [hp.1.1, hp'.1.2]
    have h6 : (k : ℝ) < 1 := by linarith [hp.1.2, hp'.1.1]
    have h5' : -1 < k := by exact_mod_cast h5
    have h6' : k < 1 := by exact_mod_cast h6
    omega
  refine Prod.ext ?_ h1
  rw [h4] at h3
  simpa [sub_eq_zero] using h3

/-- The coordinates are smooth. -/
theorem contDiffAt_roundTube (hw : ‖p.2‖ < 2) : ContDiffAt ℝ ∞ roundTube p := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => tubeRadius p.2) p :=
    ContDiffAt.sqrt (contDiff_const.add (hre.div_const 4)).contDiffAt
      (by linarith [one_half_lt hw])
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => π * p.1 := contDiff_const.mul contDiff_fst
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h1.mul h2.cos.contDiffAt, (him.div_const 4).contDiffAt, h1.mul h2.sin.contDiffAt]

/-- **The coordinates are a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_roundTube (hw : ‖p.2‖ < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ roundTube p := by
  have hev : ∀ᶠ z in 𝓝 p, ‖z.2‖ < 2 := continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hw)
  set D := fderiv ℝ roundTube p
  have hD : HasFDerivAt roundTube D p :=
    ((contDiffAt_roundTube hw).differentiableAt (by simp)).hasFDerivAt
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (hev.mono fun z hz => contDiffAt_roundTube hz) hD ?_
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hg : ∀ i, HasDerivAt (fun s : ℝ => roundTube (p + s • v) i) 0 0 := fun i => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hD.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
      rw [hv, map_zero] at h1
      exact h1
    have hw' : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(p + s • v).2‖ < 2 :=
      hline.continuousAt.eventually (by simpa using hev)
    have hre : v.2.re = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => roundTube (p + s • v) 0 ^ 2 + roundTube (p + s • v) 2 ^ 2)
          0 0 := (((hg 0).pow 2).add ((hg 2).pow 2)).congr_deriv (by simp)
      have h2 : HasDerivAt (fun s : ℝ => 1 + (p.2.re + s * v.2.re) / 4) (v.2.re / 4) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add p.2.re).div_const
          4).const_add 1
      have h3 := h1.unique (h2.congr_of_eventuallyEq (hw'.mono fun s hs =>
        (roundTube_sq hs).trans (by simp)))
      linarith
    have him : v.2.im = 0 := by
      have h2 : HasDerivAt (fun s : ℝ => (p.2.im + s * v.2.im) / 4) (v.2.im / 4) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add p.2.im).div_const 4
      have h3 := (hg 1).unique (h2.congr_of_eventuallyEq (.of_forall fun s => by
        simp [roundTube]))
      linarith
    have hv2 : v.2 = 0 := Complex.ext hre him
    refine Prod.ext ?_ hv2
    have hr := (tubeRadius_pos hw).ne'
    have hang : HasDerivAt (fun s : ℝ => π * (p.1 + s * v.1)) (π * v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).const_mul π
    have h0 := (hg 0).unique ((hang.cos.const_mul (tubeRadius p.2)).congr_of_eventuallyEq
      (.of_forall fun s => by simp [roundTube, hv2]))
    have h2 := (hg 2).unique ((hang.sin.const_mul (tubeRadius p.2)).congr_of_eventuallyEq
      (.of_forall fun s => by simp [roundTube, hv2]))
    have h3 : sin (π * p.1) * v.1 = 0 := by simpa [hr, pi_ne_zero] using h0
    have h4 : cos (π * p.1) * v.1 = 0 := by simpa [hr, pi_ne_zero] using h2
    have h5 : v.1 ^ 2 = 0 := by
      linear_combination sin (π * p.1) * v.1 * h3 + cos (π * p.1) * v.1 * h4 -
        v.1 ^ 2 * sin_sq_add_cos_sq (π * p.1)
    simpa using h5
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hinj

/-- **The coordinates cover the tube** in the upper half-space. -/
theorem exists_roundTube_eq {q : EuclideanSpace ℝ (Fin 3)} (h0 : 0 ≤ q 2)
    (h : stabilisationTube q ≤ 1 / 16) :
    ∃ p : ℝ × ℂ, p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ ^ 2 ≤ 2 ∧ roundTube p = q := by
  set w : ℂ := ⟨4 * (q 0 ^ 2 + q 2 ^ 2 - 1), 4 * q 1⟩ with hwdef
  have hw : ‖w‖ ^ 2 ≤ 2 := by
    rw [stabilisationTube] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hwdef]
    nlinarith
  have hw2 : ‖w‖ < 2 := by nlinarith [norm_nonneg w]
  set r := tubeRadius w
  have hr : 0 < r := tubeRadius_pos hw2
  have hr2 : r ^ 2 = q 0 ^ 2 + q 2 ^ 2 := by
    rw [tubeRadius_sq hw2]
    simp only [hwdef]
    ring
  have hx : |q 0 / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 2)]) hr.le
  have hπ := pi_pos
  refine ⟨(arccos (q 0 / r) / π, w), ⟨div_nonneg (arccos_nonneg _) hπ.le,
    (div_le_one hπ).2 (arccos_le_pi _)⟩, hw, ?_⟩
  have hcos : cos (π * (arccos (q 0 / r) / π)) = q 0 / r := by
    rw [mul_div_cancel₀ _ hπ.ne', cos_arccos (abs_le.1 hx).1 (abs_le.1 hx).2]
  have hsin : sin (π * (arccos (q 0 / r) / π)) = q 2 / r := by
    have h1 : 1 - (q 0 / r) ^ 2 = (q 2 / r) ^ 2 := by
      field_simp
      linarith
    rw [mul_div_cancel₀ _ hπ.ne', sin_arccos, h1, sqrt_sq (div_nonneg h0 hr.le)]
  ext i
  fin_cases i
  · show r * cos _ = q 0
    rw [hcos, mul_div_cancel₀ _ hr.ne']
  · show w.im / 4 = q 1
    simp [hwdef]
  · show r * sin _ = q 2
    rw [hsin, mul_div_cancel₀ _ hr.ne']

/-- Near its two ends the tube has a direction that leaves both the tube and the half-space. -/
theorem exists_leaving_direction (hp : p.1 ∈ Icc (0 : ℝ) 1) (hw : ‖p.2‖ ^ 2 ≤ 2)
    (hz : roundTube p 2 ≤ 1 / 16) :
    ∃ c : ℝ, 0 < (1 - 2 * p.1) * c ∧ 0 < fderiv ℝ (fun z => roundTube z 2) p (c, p.2) := by
  have hw2 : ‖p.2‖ < 2 := by nlinarith [norm_nonneg p.2]
  set r := tubeRadius p.2
  have hr : 0 < r := tubeRadius_pos hw2
  have hr2 : r ^ 2 = 1 + p.2.re / 4 := tubeRadius_sq hw2
  have hre := abs_le.1 (Complex.abs_re_le_norm p.2)
  have hπ := two_le_pi
  have hz' : r * sin (π * p.1) ≤ 1 / 16 := hz
  have hs0 : 0 ≤ sin (π * p.1) := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hp.1])
    (by nlinarith [hp.2])
  have hr1 : 1 / 2 < r := by nlinarith [one_half_lt hw2]
  have hs1 : sin (π * p.1) ≤ 1 / 8 := by nlinarith
  have hcs := sin_sq_add_cos_sq (π * p.1)
  set S := sin (π * p.1)
  set c := cos (π * p.1)
  have hd : HasDerivAt (fun s : ℝ => roundTube (p + s • ((c, p.2) : ℝ × ℂ)) 2)
      (p.2.re / 4 / (2 * r) * S + r * (c * (π * c))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + (p.2.re + s * p.2.re) / 4) (p.2.re / 4) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const p.2.re).const_add p.2.re).div_const
        4).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => π * (p.1 + s * c)) (π * c) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p.1).const_mul π
    have h3 := (h1.sqrt (by simp; linarith [one_half_lt hw2])).mul h2.sin
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp only [zero_mul, add_zero]
      rfl
    · simp [roundTube, tubeRadius]
  refine ⟨c, ?_, ?_⟩
  · rcases lt_trichotomy p.1 (1 / 2) with h | h | h
    · exact mul_pos (by linarith) (cos_pos_of_mem_Ioo ⟨by nlinarith [hp.1], by nlinarith⟩)
    · have h1 : S = 1 := (congrArg sin (by rw [h]; ring)).trans sin_pi_div_two
      linarith
    · exact mul_pos_of_neg_of_neg (by linarith)
        (cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith [hp.2]))
  · have h1 : HasDerivAt (fun s : ℝ => p + s • ((c, p.2) : ℝ × ℂ)) (c, p.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((c, p.2) : ℝ × ℂ)).const_add p
    have h2 : DifferentiableAt ℝ (fun z => roundTube z 2) p :=
      (contDiffAt_euclidean.1 (contDiffAt_roundTube hw2) 2).differentiableAt (by simp)
    rw [(h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique hd]
    have h3 : -(1 / 8) ≤ p.2.re / 4 / (2 * r) * S := by
      have h4 : -1 ≤ p.2.re / 4 / (2 * r) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      nlinarith
    have h5 : 1 / 2 < r * (c * (π * c)) := by
      have h6 : 63 / 64 ≤ c ^ 2 := by nlinarith
      have h7 : 63 / 32 ≤ π * c ^ 2 := by nlinarith
      nlinarith
    linarith

end Manifold3.ArcStabilisation
