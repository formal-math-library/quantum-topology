/-
The model of a unit field that is twisted once in a disc.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A twist in a disc

The unit vector `twistDirection δ z` is `e 0` near the centre of the disc of radius `δ` and `-e 0`
near its boundary, and points outwards in between. After a turn by a unit quaternion, which is
`twistTurn δ z`, it is `-e 0` near the centre too. The turned field is conjugate to the constant
`-e 0` by a quaternion that vanishes at the centre only, where it is the complex number `z`.

## Main definitions

* `SeibergWitten.VortexSurface.twistDirection`: the field.
* `SeibergWitten.VortexSurface.twistTurn`: the turn.
* `SeibergWitten.VortexSurface.twistSection`: the quaternion that vanishes at the centre.

## Main results

* `SeibergWitten.VortexSurface.imQ_mul_twistSection`: it conjugates the constant into the field.
-/

open Complex
open scoped ContDiff Quaternion Matrix Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable (δ : ℝ) (z : ℂ)

/-- A function that is one near the centre of the disc and zero near its boundary. -/
def twistCut : ℝ := Real.smoothTransition (3 / 2 - 5 * (‖z‖ / δ) ^ 2)

/-- The length of the vector with the coordinates `twistCut δ z` and `1 - twistCut δ z`. -/
def twistNorm : ℝ := √(twistCut δ z ^ 2 + (1 - twistCut δ z) ^ 2)

/-- The twisted field. -/
def twistDirection : Fin 3 → ℝ :=
  (twistNorm δ z ^ 2)⁻¹ • ![2 * twistCut δ z - 1,
    2 * twistCut δ z * (1 - twistCut δ z) / ‖z‖ * z.re,
    2 * twistCut δ z * (1 - twistCut δ z) / ‖z‖ * z.im]

/-- A unit quaternion that turns the twisted field. -/
def twistTurn : ℍ[ℝ] :=
  (twistNorm δ z)⁻¹ • (((1 - twistCut δ z : ℝ) : ℍ[ℝ]) - twistCut δ z • imQ ![0, 0, 1])

/-- The quaternion that conjugates the constant field into the twisted and turned one. -/
def twistSection : ℍ[ℝ] :=
  (twistNorm δ z / (twistCut δ z + (1 - twistCut δ z) * ‖z‖)) •
    ((((1 - twistCut δ z) * ‖z‖ : ℝ) : ℍ[ℝ]) + twistCut δ z • imQ ![0, -z.im, z.re]) * twistTurn δ z

variable {δ z}

theorem twistCut_eq_one (hδ : 0 < δ) (hz : ‖z‖ ≤ δ / 4) : twistCut δ z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : ‖z‖ / δ ≤ 1 / 4 := by rw [div_le_iff₀ hδ]; linarith
  nlinarith [div_nonneg (norm_nonneg z) hδ.le]

theorem twistCut_eq_zero (hδ : 0 < δ) (hz : 3 / 5 * δ ≤ ‖z‖) : twistCut δ z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 3 / 5 ≤ ‖z‖ / δ := by rw [le_div_iff₀ hδ]; exact hz
  nlinarith

theorem twistCut_zero : twistCut δ 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

theorem twistCut_nonneg : 0 ≤ twistCut δ z := Real.smoothTransition.nonneg _

theorem twistCut_le_one : twistCut δ z ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_twistCut : ContDiff ℝ ∞ (twistCut δ) := by
  unfold twistCut
  simp only [div_pow]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    ((contDiff_norm_sq ℝ).div_const _)))

theorem sq_twistNorm : twistNorm δ z ^ 2 = twistCut δ z ^ 2 + (1 - twistCut δ z) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem twistNorm_pos : 0 < twistNorm δ z :=
  Real.sqrt_pos.2 (by nlinarith [sq_nonneg (2 * twistCut δ z - 1)])

theorem contDiff_twistNorm : ContDiff ℝ ∞ (twistNorm δ) :=
  ((contDiff_twistCut.pow 2).add ((contDiff_const.sub contDiff_twistCut).pow 2)).sqrt fun _ =>
    (Real.sqrt_pos.1 twistNorm_pos).ne'

theorem twistDirection_dotProduct_self : twistDirection δ z ⬝ᵥ twistDirection δ z = 1 := by
  have h := twistNorm_pos (δ := δ) (z := z)
  have h1 := sq_twistNorm (δ := δ) (z := z)
  rcases eq_or_ne z 0 with rfl | hz
  · rw [twistCut_zero] at h1
    simp [twistDirection, h1, twistCut_zero]
    norm_num
  · have h2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    simp only [twistDirection, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp [Fin.sum_univ_three, dotProduct]
    field_simp
    linear_combination -(4 * twistCut δ z ^ 2 * (1 - twistCut δ z) ^ 2) * h3 -
      (twistNorm δ z ^ 2 + twistCut δ z ^ 2 + (1 - twistCut δ z) ^ 2) * ‖z‖ ^ 2 * h1

/-- The twisted field points outwards, and along the first vector near the centre. -/
theorem exists_twistDirection_eq (hδ : 0 < δ) :
    ∃ a b : ℝ, twistDirection δ z = ![a, b * z.re, b * z.im] ∧ 0 ≤ b ∧
      (5 * ‖z‖ ^ 2 ≤ δ ^ 2 → 0 ≤ a) ∧ (δ ^ 2 ≤ 5 * ‖z‖ ^ 2 → a ≤ 0) := by
  have h := twistNorm_pos (δ := δ) (z := z)
  have h1 := sub_nonneg.2 (twistCut_le_one (δ := δ) (z := z))
  have h2 := twistCut_nonneg (δ := δ) (z := z)
  have h3 : Real.smoothTransition 2⁻¹ = 2⁻¹ := by
    have := expNegInvGlue.pos_of_pos (x := (2 : ℝ)⁻¹) (by positivity)
    rw [Real.smoothTransition, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
    field_simp
    norm_num
  refine ⟨(twistNorm δ z ^ 2)⁻¹ * (2 * twistCut δ z - 1),
    (twistNorm δ z ^ 2)⁻¹ * (2 * twistCut δ z * (1 - twistCut δ z) / ‖z‖), ?_, by positivity,
    fun h4 => mul_nonneg (by positivity) ?_,
    fun h4 => mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_⟩
  · ext i
    fin_cases i <;> simp [twistDirection, mul_assoc]
  · have h5 : (‖z‖ / δ) ^ 2 ≤ 1 / 5 := by
      rw [div_pow, div_le_iff₀ (pow_pos hδ 2)]
      linarith
    have h6 := h3.symm.trans_le (Real.smoothTransition.monotone
      (show 2⁻¹ ≤ 3 / 2 - 5 * (‖z‖ / δ) ^ 2 by linarith))
    rw [twistCut]
    linarith
  · have h5 : 1 / 5 ≤ (‖z‖ / δ) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hδ 2)]
      linarith
    have h6 := (Real.smoothTransition.monotone
      (show 3 / 2 - 5 * (‖z‖ / δ) ^ 2 ≤ 2⁻¹ by linarith)).trans_eq h3
    rw [twistCut]
    linarith

theorem normSq_twistTurn : Quaternion.normSq (twistTurn δ z) = 1 := by
  have h := twistNorm_pos (δ := δ) (z := z)
  have h1 := sq_twistNorm (δ := δ) (z := z)
  rw [twistTurn, Quaternion.normSq_smul, Quaternion.normSq_def']
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  field_simp
  linear_combination -h1

/-- The quaternion conjugates the constant field into the twisted and turned one. -/
theorem imQ_mul_twistSection : imQ ![-1, 0, 0] * twistSection δ z =
    twistSection δ z * (star (twistTurn δ z) * imQ (twistDirection δ z) * twistTurn δ z) := by
  have h := twistNorm_pos (δ := δ) (z := z)
  have h1 := sq_twistNorm (δ := δ) (z := z)
  have h2 : twistTurn δ z * star (twistTurn δ z) = 1 := by
    rw [Quaternion.self_mul_star, normSq_twistTurn, Quaternion.coe_one]
  rw [twistSection, mul_assoc (_ • _) (twistTurn δ z), ← mul_assoc (twistTurn δ z),
    ← mul_assoc (twistTurn δ z), h2, one_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  rcases eq_or_ne z 0 with rfl | hz
  · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · have h2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, twistDirection]
    · ring
    · field_simp
      linear_combination -((1 - twistCut δ z) * ‖z‖ ^ 2) * h1 -
        2 * twistCut δ z ^ 2 * (1 - twistCut δ z) * h3
    · field_simp
      linear_combination twistCut δ z * z.re * h1
    · field_simp
      linear_combination twistCut δ z * z.im * h1

private theorem pos_aux : 0 < twistCut δ z + (1 - twistCut δ z) * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [twistCut_zero]
  · have h := mul_nonneg (sub_nonneg.2 (twistCut_le_one (δ := δ) (z := z))) (norm_nonneg z)
    rcases (twistCut_nonneg (δ := δ) (z := z)).eq_or_lt with h1 | h1
    · simpa [← h1] using hz
    · exact add_pos_of_pos_of_nonneg h1 h

theorem twistSection_ne_zero (hz : z ≠ 0) : twistSection δ z ≠ 0 := by
  refine mul_ne_zero (smul_ne_zero (div_pos twistNorm_pos pos_aux).ne' fun h => hz ?_) fun h => ?_
  · have h1 := congrArg QuaternionAlgebra.re h
    have h2 := congrArg QuaternionAlgebra.imJ h
    have h3 := congrArg QuaternionAlgebra.imK h
    simp [imQ_re, imQ_imJ, imQ_imK, hz, sub_eq_zero] at h1 h2 h3
    rw [← h1] at h2 h3
    exact Complex.ext (h3.resolve_left one_ne_zero) (h2.resolve_left one_ne_zero)
  · simpa [h] using normSq_twistTurn (δ := δ) (z := z)

/-- Near the centre the twisted field is the first vector. -/
theorem twistDirection_of_le (hδ : 0 < δ) (hz : ‖z‖ ≤ δ / 4) : twistDirection δ z = ![1, 0, 0] := by
  have h := sq_twistNorm (δ := δ) (z := z)
  rw [twistCut_eq_one hδ hz] at h
  ext i
  fin_cases i <;> simp [twistDirection, twistCut_eq_one hδ hz, h]
  norm_num

theorem twistDirection_of_ge (hδ : 0 < δ) (hz : 3 / 5 * δ ≤ ‖z‖) :
    twistDirection δ z = ![-1, 0, 0] := by
  have h := sq_twistNorm (δ := δ) (z := z)
  rw [twistCut_eq_zero hδ hz] at h
  ext i
  fin_cases i <;> simp [twistDirection, twistCut_eq_zero hδ hz, h]

theorem twistTurn_of_le (hδ : 0 < δ) (hz : ‖z‖ ≤ δ / 4) : twistTurn δ z = -imQ ![0, 0, 1] := by
  have h : twistNorm δ z = 1 := by simp [twistNorm, twistCut_eq_one hδ hz]
  simp [twistTurn, twistCut_eq_one hδ hz, h]

theorem twistTurn_of_ge (hδ : 0 < δ) (hz : 3 / 5 * δ ≤ ‖z‖) : twistTurn δ z = 1 := by
  have h : twistNorm δ z = 1 := by simp [twistNorm, twistCut_eq_zero hδ hz]
  simp [twistTurn, twistCut_eq_zero hδ hz, h]

/-- Near the centre the quaternion is the complex number `z`. -/
theorem mul_twistSection_of_le (hδ : 0 < δ) (hz : ‖z‖ ≤ δ / 4) (q : ℍ[ℝ]) :
    q * twistSection δ z = spinorSMul ![-1, 0, 0] z q := by
  have h : twistNorm δ z = 1 := by simp [twistNorm, twistCut_eq_one hδ hz]
  rw [spinorSMul, twistSection, twistTurn_of_le hδ hz]
  congr 1
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, twistCut_eq_one hδ hz, h]

theorem twistSection_of_ge (hδ : 0 < δ) (hz : 3 / 5 * δ ≤ ‖z‖) : twistSection δ z = 1 := by
  have h : twistNorm δ z = 1 := by simp [twistNorm, twistCut_eq_zero hδ hz]
  have h1 : ‖z‖ ≠ 0 := ((mul_pos (by norm_num) hδ).trans_le hz).ne'
  rw [twistSection, twistTurn_of_ge hδ hz]
  simp [twistCut_eq_zero hδ hz, h, Quaternion.smul_coe, h1]

/-- A function of the plane is smooth if it is smooth near the centre and away from it. -/
private theorem contDiff_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    (hδ : 0 < δ) (hg : ContDiff ℝ ∞ g) (h : ∀ z, ‖z‖ ≤ δ / 4 → f z = g z)
    (h0 : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < δ / 4)] with z hz
    exact h z (by simpa using hz)
  · exact h0 z hz

theorem contDiff_twistDirection (hδ : 0 < δ) : ContDiff ℝ ∞ (twistDirection δ) := by
  refine contDiff_of_near hδ contDiff_const (fun z => twistDirection_of_le hδ) fun z hz => ?_
  have h := (contDiff_twistCut (δ := δ)).contDiffAt (x := z)
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
  have h2 := norm_ne_zero_iff.2 hz
  have h3 : ContDiffAt ℝ ∞ (fun z => 2 * twistCut δ z * (1 - twistCut δ z) / ‖z‖) z :=
    ((contDiffAt_const.mul h).mul (contDiffAt_const.sub h)).div h1 h2
  refine ContDiffAt.smul ((contDiff_twistNorm.contDiffAt.pow 2).inv (pow_pos twistNorm_pos 2).ne')
    (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  · exact (contDiffAt_const.mul h).sub contDiffAt_const
  · exact h3.mul reCLM.contDiff.contDiffAt
  · exact h3.mul imCLM.contDiff.contDiffAt

theorem contDiff_twistTurn : ContDiff ℝ ∞ (twistTurn δ) :=
  (contDiff_twistNorm.inv fun _ => twistNorm_pos.ne').smul
    (((algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp (contDiff_const.sub contDiff_twistCut)).sub
      (contDiff_twistCut.smul contDiff_const))

theorem contDiff_twistSection (hδ : 0 < δ) : ContDiff ℝ ∞ (twistSection δ) := by
  refine contDiff_of_near hδ (g := fun z => spinorSMul ![-1, 0, 0] z 1) ?_
    (fun z hz => by rw [← mul_twistSection_of_le hδ hz, one_mul]) fun z hz => ?_
  · exact contDiff_const.mul (((algebraMapCLM ℝ ℍ[ℝ]).contDiff.comp reCLM.contDiff).sub
      (imCLM.contDiff.smul contDiff_const))
  · have h := (contDiff_twistCut (δ := δ)).contDiffAt (x := z)
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
    have h2 : ContDiffAt ℝ ∞ (fun z => (1 - twistCut δ z) * ‖z‖) z :=
      (contDiffAt_const.sub h).mul h1
    refine ContDiffAt.mul
      (ContDiffAt.smul (contDiff_twistNorm.contDiffAt.div (h.add h2) pos_aux.ne')
      (((algebraMapCLM ℝ ℍ[ℝ]).contDiff.contDiffAt.comp z h2).add (h.smul
        (imQCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ?_)))))
          contDiff_twistTurn.contDiffAt
    fin_cases i
    exacts [contDiffAt_const, imCLM.contDiff.contDiffAt.neg, reCLM.contDiff.contDiffAt]

end SeibergWitten.VortexSurface
