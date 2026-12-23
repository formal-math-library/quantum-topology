/-
A large oval through a neighbourhood of the origin.
-/
import Canon.Lemmas.Diagram.Descending

/-!
# The oval

The image of a unit circle under an inversion in a point `ε` off the circle is a large circle;
its shadow in the vertical plane is the oval `(-ε / D, sin / D)`, `D = 2 (1 - cos) + ε ^ 2`.
Near the origin it is almost the vertical line, its other branch is far to the left and its two
horizontal points are far above and below.

## Main definitions

* `SkeinStructure.LoopExpansion.oval`, `SkeinStructure.LoopExpansion.ovalTop`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- The denominator of the oval. -/
def ovalDen (ε τ : ℝ) : ℝ := 2 * (1 - Real.cos (2 * Real.pi * τ)) + ε ^ 2

/-- The oval of the parameter `ε`, in the vertical plane. -/
def oval (ε τ : ℝ) : ℝ × ℝ × ℝ :=
  (-ε / ovalDen ε τ, 0, Real.sin (2 * Real.pi * τ) / ovalDen ε τ)

/-- The parameter of the highest point of the oval; the lowest is its negative. -/
def ovalTop (ε : ℝ) : ℝ := Real.arccos (2 / (2 + ε ^ 2)) / (2 * Real.pi)

variable {ε : ℝ}

/-- The denominator is positive. -/
theorem ovalDen_pos (hε : 0 < ε) (τ : ℝ) : 0 < ovalDen ε τ := by
  have := Real.cos_le_one (2 * Real.pi * τ)
  unfold ovalDen
  positivity

/-- The oval has period `1`. -/
theorem periodic_oval : Function.Periodic (oval ε) 1 := fun τ => by
  simp [oval, ovalDen, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of the oval. -/
theorem hasDerivAt_oval (hε : 0 < ε) (τ : ℝ) :
    HasDerivAt (oval ε)
      (ε * (4 * Real.pi * Real.sin (2 * Real.pi * τ)) / ovalDen ε τ ^ 2, 0,
        2 * Real.pi * (Real.cos (2 * Real.pi * τ) * (2 + ε ^ 2) - 2) / ovalDen ε τ ^ 2) τ := by
  have hne := (ovalDen_pos hε τ).ne'
  have hin : HasDerivAt (fun u => 2 * Real.pi * u) (2 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
  have hD : HasDerivAt (ovalDen ε) (4 * Real.pi * Real.sin (2 * Real.pi * τ)) τ :=
    (((hin.cos.const_sub 1).const_mul 2).add_const (ε ^ 2)).congr_deriv (by ring)
  refine (((hasDerivAt_const τ (-ε)).div hD hne).congr_deriv (by ring)).prodMk
    ((hasDerivAt_const τ 0).prodMk ((hin.sin.div hD hne).congr_deriv ?_))
  simp only [ovalDen]
  congr 1
  linear_combination (-4 * Real.pi) * Real.sin_sq_add_cos_sq (2 * Real.pi * τ)

/-- The oval is smooth. -/
theorem contDiff_oval (hε : 0 < ε) : ContDiff ℝ ∞ (oval ε) := by
  have hc : ContDiff ℝ ∞ fun τ : ℝ => 2 * Real.pi * τ := contDiff_const.mul contDiff_id
  have hD : ContDiff ℝ ∞ (ovalDen ε) :=
    (contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp hc))).add contDiff_const
  exact (contDiff_const.div hD fun τ => (ovalDen_pos hε τ).ne').prodMk
    (contDiff_const.prodMk ((Real.contDiff_sin.comp hc).div hD fun τ => (ovalDen_pos hε τ).ne'))

/-- The projected velocity of the oval vanishes nowhere. -/
theorem proj_deriv_oval_ne_zero (hε : 0 < ε) (τ : ℝ) :
    ¬ ((deriv (oval ε) τ).1 = 0 ∧ (deriv (oval ε) τ).2.2 = 0) := by
  rw [(hasDerivAt_oval hε τ).deriv]
  rintro ⟨h1, h2⟩
  have hD := (ovalDen_pos hε τ).ne'
  simp [hε.ne', Real.pi_ne_zero, hD] at h1 h2
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * τ)
  rw [h1] at h
  rcases sq_eq_one_iff.1 (by linarith : Real.cos (2 * Real.pi * τ) ^ 2 = 1) with e | e <;>
    rw [e] at h2 <;> nlinarith

/-- Two parameters with the same point differ by an integer. -/
theorem eq_of_oval_eq (hε : 0 < ε) {τ τ' : ℝ} (h1 : (oval ε τ).1 = (oval ε τ').1)
    (h2 : (oval ε τ).2.2 = (oval ε τ').2.2) : ∃ n : ℤ, τ - τ' = n := by
  have hD := (ovalDen_pos hε τ).ne'
  have hD' := (ovalDen_pos hε τ').ne'
  have hDD : ovalDen ε τ = ovalDen ε τ' := by
    simp only [oval] at h1
    field_simp at h1
    linarith
  have hc : Real.cos (2 * Real.pi * τ) = Real.cos (2 * Real.pi * τ') := by
    unfold ovalDen at hDD
    linarith
  have hs : Real.sin (2 * Real.pi * τ) = Real.sin (2 * Real.pi * τ') := by
    simp only [oval] at h2
    rw [hDD] at h2
    field_simp at h2
    exact h2
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩

/-- The cosine of the angle of the highest point lies between `0` and `1`. -/
theorem two_div_mem_Ioo (hε : 0 < ε) : 2 / (2 + ε ^ 2) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by positivity, (div_lt_one (by positivity)).2 (by nlinarith)⟩

/-- The parameter of the top lies strictly between `0` and a quarter. -/
theorem ovalTop_mem_Ioo (hε : 0 < ε) : ovalTop ε ∈ Ioo (0 : ℝ) (1 / 4) := by
  obtain ⟨h0, h1⟩ := two_div_mem_Ioo hε
  have hπ := Real.pi_pos
  constructor
  · exact div_pos (Real.arccos_pos.2 h1) (by positivity)
  · rw [ovalTop, div_lt_iff₀ (by positivity)]
    have := Real.arccos_lt_pi_div_two.2 h0
    linarith

/-- The cosine at the parameter of the highest point. -/
theorem cos_ovalTop (hε : 0 < ε) : Real.cos (2 * Real.pi * ovalTop ε) = 2 / (2 + ε ^ 2) := by
  obtain ⟨h0, h1⟩ := two_div_mem_Ioo hε
  rw [ovalTop, mul_div_cancel₀ _ (by positivity), Real.cos_arccos (by linarith) h1.le]

/-- Between the lowest and the highest parameter the cosine is large. -/
theorem lt_cos_of_mem_Ioo (hε : 0 < ε) {τ : ℝ} (hτ : τ ∈ Ioo (-ovalTop ε) (ovalTop ε)) :
    2 / (2 + ε ^ 2) < Real.cos (2 * Real.pi * τ) := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ovalTop_mem_Ioo hε
  rw [← cos_ovalTop hε]
  refine CircleArc.cos_lt_cos_of_abs_lt (by nlinarith) ?_
  rw [abs_lt]
  constructor <;> nlinarith [hτ.1, hτ.2]

/-- Between the highest and the lowest parameter the cosine is small. -/
theorem cos_lt_of_mem_Ioo (hε : 0 < ε) {τ : ℝ} (hτ : τ ∈ Ioo (ovalTop ε) (1 - ovalTop ε)) :
    Real.cos (2 * Real.pi * τ) < 2 / (2 + ε ^ 2) := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := ovalTop_mem_Ioo hε
  rw [← cos_ovalTop hε]
  exact CircleArc.cos_lt_cos_of_mem_Ioo (by positivity) (by nlinarith [hτ.1]) (by nlinarith [hτ.2])

/-- The sign of the vertical velocity is that of `cos - 2 / (2 + ε ^ 2)`. -/
theorem deriv_oval_snd_snd (hε : 0 < ε) (τ : ℝ) :
    (0 < (deriv (oval ε) τ).2.2 ↔ 2 / (2 + ε ^ 2) < Real.cos (2 * Real.pi * τ)) ∧
    ((deriv (oval ε) τ).2.2 < 0 ↔ Real.cos (2 * Real.pi * τ) < 2 / (2 + ε ^ 2)) ∧
    ((deriv (oval ε) τ).2.2 = 0 ↔ Real.cos (2 * Real.pi * τ) = 2 / (2 + ε ^ 2)) := by
  have hk : (0 : ℝ) < 2 + ε ^ 2 := by positivity
  have hp : 0 < 2 * Real.pi / ovalDen ε τ ^ 2 :=
    div_pos (by positivity) (pow_pos (ovalDen_pos hε τ) 2)
  rw [(hasDerivAt_oval hε τ).deriv]
  simp only [mul_div_right_comm (2 * Real.pi)]
  rw [lt_div_iff₀ hk, div_lt_iff₀ hk, eq_div_iff hk.ne']
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · nlinarith
  · exact mul_pos hp (by linarith)
  · nlinarith
  · exact mul_neg_of_pos_of_neg hp (by linarith)
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hp.ne'
    · linarith
  · rw [show Real.cos (2 * Real.pi * τ) * (2 + ε ^ 2) - 2 = 0 by linarith, mul_zero]

/-- The abscissa of the highest and the lowest point, and the height of the highest. -/
theorem extremal_bounds (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (hτ : Real.cos (2 * Real.pi * τ) = 2 / (2 + ε ^ 2)) :
    (oval ε τ).1 ≤ -(1 / (4 * ε)) ∧ (1 / (4 * ε)) ^ 2 < (oval ε τ).2.2 ^ 2 ∧
      Real.sin (2 * Real.pi * τ) ≠ 0 := by
  have hk : (0 : ℝ) < 2 + ε ^ 2 := by positivity
  have hD : ovalDen ε τ = ε ^ 2 * (4 + ε ^ 2) / (2 + ε ^ 2) := by
    unfold ovalDen
    rw [hτ]
    field_simp
    ring
  have hs : Real.sin (2 * Real.pi * τ) ^ 2 = ε ^ 2 * (4 + ε ^ 2) / (2 + ε ^ 2) ^ 2 := by
    rw [Real.sin_sq, hτ]
    field_simp
    ring
  refine ⟨?_, ?_, fun h => ?_⟩
  · show -ε / ovalDen ε τ ≤ -(1 / (4 * ε))
    rw [hD, neg_div, neg_le_neg_iff, div_div_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [pow_pos hε 2, pow_pos hε 4]
  · show (1 / (4 * ε)) ^ 2 < (Real.sin (2 * Real.pi * τ) / ovalDen ε τ) ^ 2
    rw [div_pow (Real.sin _), hs, hD]
    field_simp
    nlinarith [pow_pos hε 2, pow_le_one₀ hε.le hε1 (n := 2)]
  · rw [h] at hs
    have : (0 : ℝ) < ε ^ 2 * (4 + ε ^ 2) / (2 + ε ^ 2) ^ 2 := by positivity
    simp at hs
    linarith

/-- The horizontal points of the oval are nondegenerate. -/
theorem iteratedDeriv_two_oval_ne_zero (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : ℝ}
    (h : (deriv (oval ε) τ).2.2 = 0) : iteratedDeriv 2 (fun u => (oval ε u).2.2) τ ≠ 0 := by
  have hc := (deriv_oval_snd_snd hε τ).2.2.1 h
  obtain ⟨-, -, hs⟩ := extremal_bounds hε hε1 hc
  have hk : (0 : ℝ) < 2 + ε ^ 2 := by positivity
  have h1 : deriv (fun u => (oval ε u).2.2) = fun u =>
      (2 * Real.pi / ovalDen ε u ^ 2) * (Real.cos (2 * Real.pi * u) * (2 + ε ^ 2) - 2) := by
    funext u
    erw [(((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_oval hε u)).deriv]
    show 2 * Real.pi * _ / _ = _
    ring
  have hin : HasDerivAt (fun u => 2 * Real.pi * u) (2 * Real.pi) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi)
  have hfac : DifferentiableAt ℝ (fun u => 2 * Real.pi / ovalDen ε u ^ 2) τ := by
    refine DifferentiableAt.div (differentiableAt_const _) ?_ (pow_ne_zero 2 (ovalDen_pos hε τ).ne')
    unfold ovalDen
    fun_prop
  have hzero : Real.cos (2 * Real.pi * τ) * (2 + ε ^ 2) - 2 = 0 := by
    rw [hc]; field_simp; ring
  have h2 := hfac.hasDerivAt.mul ((hin.cos.mul_const (2 + ε ^ 2)).sub_const 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  erw [h2.deriv]
  rw [hzero, mul_zero, zero_add]
  have hD := (ovalDen_pos hε τ).ne'
  simp [hD, Real.pi_ne_zero, hs, hk.ne']

/-- The oval stays in a bounded part of the plane. -/
theorem oval_bounds (hε : 0 < ε) (τ : ℝ) :
    |(oval ε τ).1| ≤ ε / ε ^ 2 ∧ |(oval ε τ).2.2| ≤ 1 / ε ^ 2 := by
  have hD := ovalDen_pos hε τ
  have hle : ε ^ 2 ≤ ovalDen ε τ := by
    have := Real.cos_le_one (2 * Real.pi * τ)
    unfold ovalDen
    linarith
  constructor
  · show |-ε / ovalDen ε τ| ≤ _
    rw [neg_div, abs_neg, abs_of_pos (div_pos hε hD)]
    exact div_le_div_of_nonneg_left hε.le (by positivity) hle
  · show |Real.sin _ / ovalDen ε τ| ≤ _
    rw [abs_div, abs_of_pos hD]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) hle

end SkeinStructure.LoopExpansion
