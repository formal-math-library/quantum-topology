/-
The tetrahedral weight as a holomorphic function of the parameter.
-/
import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight

/-!
# The weight as a function of the parameter

With `Q = b + b⁻¹` complex, the weight of a tetrahedron of either sign is the exponential of an
expression holomorphic in `b` on the right half plane, complex conjugation being replaced by
`Φ_b(z) ↦ Φ_b(z̄)⁻¹`.  Its modulus is bounded by the exponential of the piecewise linear rate for
`Re Q`, locally uniformly in `b`.

## Main results

* `QuantumTeichmuller.tetrahedralFactor_eq_holWeight`
* `QuantumTeichmuller.differentiableAt_holWeight`
* `QuantumTeichmuller.exists_norm_holWeight_le`
-/

noncomputable section

open Complex Metric
open scoped Real ComplexConjugate

namespace QuantumTeichmuller

/-- The exponent of the weight, continued holomorphically in the parameter. -/
def holExponent (b : ℂ) (ε : ℤˣ) (a₁ a₃ u x₀ : ℝ) : ℂ :=
  π * (b + b⁻¹) * a₃ * u + ((ε : ℤ) : ℂ) * (2 * π * I * u * x₀ +
    π / 4 * ((a₁ * a₃ + (a₁ - a₃) / 3) * (b + b⁻¹) ^ 2 - (2 + (b + b⁻¹) ^ 2) / 6) * I -
      faddeevPhiLog b (u - ((ε : ℤ) : ℂ) * (1 - a₁) * ((b + b⁻¹) / 2) * I))

/-- The weight of a tetrahedron, continued holomorphically in the parameter. -/
def holWeight (b : ℂ) (ε : ℤˣ) (a₁ a₃ u x₀ : ℝ) : ℂ :=
  exp (holExponent b ε a₁ a₃ u x₀)

/-- The continued weight has no zero. -/
theorem holWeight_ne_zero (b : ℂ) (ε : ℤˣ) (a₁ a₃ u x₀ : ℝ) : holWeight b ε a₁ a₃ u x₀ ≠ 0 :=
  exp_ne_zero _

/-- The width of the strip is the real part of `b + b⁻¹`. -/
theorem width_eq_re (b : ℂ) : AndersenKashaev.width b = (b + b⁻¹).re :=
  (add_re b b⁻¹).symm

/-- For real `b + b⁻¹ > 0` the continued weight is the weight. -/
theorem tetrahedralFactor_eq_holWeight {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (ε : ℤˣ) {a₁ : ℝ} (h₀ : 0 < a₁) (h₁ : a₁ ≤ 1) (a₃ : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b ε a₁ a₃ x = holWeight b ε a₁ a₃ (x 3 - x 2) (x 0) := by
  obtain ⟨hre, hw, hr⟩ := AndersenKashaev.parameter_cases hQ hb
  obtain ⟨d0, hd⟩ := AndersenKashaev.isHeight_default hre
  rw [tetrahedralFactor_eq_extWeight hQ hb]
  set u := x 3 - x 2
  have hpos : posWeight b Q a₁ a₃ u (x 0) = holWeight b 1 a₁ a₃ u (x 0) := by
    rw [posWeight, AndersenKashaev.faddeevPhiC_eq_exp_logPhi hre hr hd d0
      (by rw [hw]; simpa using abs_shift_lt hQ h₀ h₁), ← exp_sub, holWeight, holExponent, hb,
      weightPhase, AndersenKashaev.faddeevPhiLog_eq_logPhi]
    congr 1
    simp only [Units.val_one, Int.cast_one, one_mul]
    push_cast
    ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rwa [extWeight, if_pos rfl]
  rw [extWeight, if_neg (by decide), conj_ofReal, conj_ofReal, hpos, holWeight, holWeight,
    ← exp_conj]
  have hc : ∀ z : ℂ, faddeevPhiLog (conj b) z = faddeevPhiLog b z := fun z => by
    rcases hr with him | hn
    · rw [conj_eq_iff_im.2 him]
    · have : conj b = b⁻¹ := by simp [inv_def, hn]
      rw [this, AndersenKashaev.faddeevPhiLog_inv]
  congr 1
  simp only [holExponent, hb, map_add, map_mul, map_sub, map_div₀, map_pow, map_one, map_ofNat,
    conj_ofReal, conj_I, AndersenKashaev.conj_faddeevPhiLog, hc, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg, one_mul]
  ring_nf

/-- The argument of the dilogarithm of the continued weight lies in the strip. -/
theorem abs_im_holShift_lt {b : ℂ} (hb : 0 < b.re) (ε : ℤˣ) {a₁ : ℝ} (h₀ : 0 < a₁) (h₁ : a₁ ≤ 1)
    (u : ℝ) : |((u : ℂ) - ((ε : ℤ) : ℂ) * (1 - a₁) * ((b + b⁻¹) / 2) * I).im| <
      AndersenKashaev.width b / 2 := by
  refine lt_of_le_of_lt (le_of_eq ?_) (show (1 - a₁) * (AndersenKashaev.width b / 2) < _ by
    nlinarith [AndersenKashaev.width_pos hb])
  rw [width_eq_re, ← abs_of_nonneg (mul_nonneg (sub_nonneg.2 h₁) (by
    rw [← width_eq_re]; linarith [AndersenKashaev.width_pos hb] : 0 ≤ (b + b⁻¹).re / 2))]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [abs_mul, abs_sub_comm, -add_re, -inv_re, -add_im, -inv_im]

/-- The continued weight is continuous in the variables. -/
theorem continuous_holWeight {b : ℂ} (hb : 0 < b.re) (ε : ℤˣ) {a₁ : ℝ} (h₀ : 0 < a₁)
    (h₁ : a₁ ≤ 1) (a₃ : ℝ) {u x : ℝ → ℝ} (hu : Continuous u) (hx : Continuous x) :
    Continuous fun t => holWeight b ε a₁ a₃ (u t) (x t) := by
  obtain ⟨d0, hd⟩ := AndersenKashaev.isHeight_default hb
  simp only [holWeight, holExponent]
  refine continuous_exp.comp ((by fun_prop : Continuous fun t => π * (b + b⁻¹) * a₃ * (u t : ℂ)).add
    (continuous_const.mul ((by fun_prop : Continuous fun t =>
      2 * π * I * (u t : ℂ) * (x t : ℂ) + π / 4 *
        ((a₁ * a₃ + (a₁ - a₃) / 3) * (b + b⁻¹) ^ 2 - (2 + (b + b⁻¹) ^ 2) / 6) * I).sub
      (continuous_iff_continuousAt.2 fun t => ?_))))
  exact ContinuousAt.comp (g := faddeevPhiLog b)
    (AndersenKashaev.hasDerivAt_logPhi hb hd (abs_im_holShift_lt hb ε h₀ h₁ (u t))).continuousAt
    (by fun_prop)

/-- The continued weight is holomorphic in the parameter. -/
theorem differentiableAt_holWeight {b : ℂ} (hb : 0 < b.re) (ε : ℤˣ) {a₁ : ℝ} (h₀ : 0 < a₁)
    (h₁ : a₁ ≤ 1) (a₃ u x₀ : ℝ) :
    DifferentiableAt ℂ (fun b => holWeight b ε a₁ a₃ u x₀) b := by
  have hne := AndersenKashaev.ne_zero_of_re_pos hb
  refine DifferentiableAt.cexp ?_
  simp only [holExponent]
  refine DifferentiableAt.add (by fun_prop (disch := assumption)) (DifferentiableAt.const_mul
    (DifferentiableAt.sub (by fun_prop (disch := assumption)) ?_) _)
  refine AndersenKashaev.differentiableAt_faddeevPhiLog hb
    (ζ := fun b : ℂ => u - ((ε : ℤ) : ℂ) * (1 - a₁) * ((b + b⁻¹) / 2) * I) (fun c hc => ?_)
    (abs_im_holShift_lt hb ε h₀ h₁ u)
  have := AndersenKashaev.ne_zero_of_re_pos hc
  fun_prop (disch := assumption)

/-- **The modulus.**  Near a parameter with positive real part the continued weight is bounded by
the exponential of the rate for the real part of `b + b⁻¹`. -/
theorem exists_norm_holWeight_le {b₀ : ℂ} (hb : 0 < b₀.re) {a₁ : ℝ} (h₀ : 0 < a₁) (h₁ : a₁ ≤ 1)
    (ε : ℤˣ) (a₃ : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ ∀ b ∈ ball b₀ r, 0 < b.re ∧ ∀ u x₀ : ℝ,
      ‖holWeight b ε a₁ a₃ u x₀‖ ≤ Real.exp (weightRate (b + b⁻¹).re a₁ a₃ u + C) := by
  obtain ⟨r, C, hr, hC⟩ :=
    AndersenKashaev.exists_abs_re_faddeevPhiLog_le_nhds hb (s := 1 - a₁) (by linarith)
  have hinv : ContinuousOn (fun b : ℂ => b + b⁻¹) (closedBall b₀ r) :=
    continuousOn_id.add fun b hb' =>
      (continuousAt_inv₀ (AndersenKashaev.ne_zero_of_re_pos (hC b hb').1)).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall b₀ r).exists_bound_of_continuousOn hinv
  set P : ℝ := π / 4 * (|a₁ * a₃ + (a₁ - a₃) / 3| * M ^ 2 + (2 + M ^ 2) / 6)
  refine ⟨r, P + C + π * M * (1 - a₁) * M, hr, fun b hb' => ?_⟩
  have hbS := ball_subset_closedBall hb'
  obtain ⟨hre, hlog⟩ := hC b hbS
  have hQ := hM b hbS
  have hwQ := width_eq_re b
  have hw := AndersenKashaev.width_pos hre
  set Q : ℂ := b + b⁻¹ with hQdef
  have hQre : |Q.re| ≤ M := (abs_re_le_norm Q).trans hQ
  have hQim : |Q.im| ≤ M := (abs_im_le_norm Q).trans hQ
  refine ⟨hre, fun u x₀ => ?_⟩
  rw [holWeight, norm_exp]
  refine Real.exp_le_exp.2 ?_
  set e : ℝ := ((ε : ℤ) : ℝ) with he
  have he' : |e| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [he]
  have he2 : e * e = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [he]
  set z : ℂ := u - ((ε : ℤ) : ℂ) * (1 - a₁) * (Q / 2) * I with hz
  have hzre : z.re = u + e * (1 - a₁) * (Q.im / 2) := by simp [hz, he]
  have hzim : z.im = -(e * (1 - a₁) * (Q.re / 2)) := by simp [hz, he]
  have hφ : |(π / 4 * ((a₁ * a₃ + (a₁ - a₃) / 3) * Q ^ 2 - (2 + Q ^ 2) / 6) * I : ℂ).re| ≤ P := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_mul]
    refine mul_le_mul (le_of_eq ?_) ?_ (norm_nonneg _) (by positivity)
    · simp [abs_of_pos Real.pi_pos]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_pow]
      refine mul_le_mul (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) hQ 2) (by positivity)
        (abs_nonneg _)
      rw [← Real.norm_eq_abs, ← norm_real]
      push_cast
      rfl
    · rw [norm_div, RCLike.norm_ofNat]
      refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (by simp) ?_))
        (by norm_num)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hQ 2
  have hzY : |z.im| ≤ (1 - a₁) * (AndersenKashaev.width b / 2) := by
    rw [hzim, hwQ, abs_neg, abs_mul, abs_mul, he', one_mul, abs_of_nonneg (sub_nonneg.2 h₁),
      abs_of_nonneg (by linarith : 0 ≤ Q.re / 2)]
  have hmax : max u 0 - M ≤ max z.re 0 := by
    have h2 : |u - z.re| ≤ M := by
      rw [hzre, sub_add_cancel_left, abs_neg, abs_mul, abs_mul, he', one_mul, abs_div,
        abs_of_nonneg (sub_nonneg.2 h₁), abs_two]
      nlinarith [abs_nonneg Q.im]
    linarith [(abs_le.1 ((abs_max_sub_max_le_abs u z.re 0).trans h2)).2]
  have hG : (holExponent b ε a₁ a₃ u x₀).re = π * Q.re * a₃ * u +
      e * ((π / 4 * ((a₁ * a₃ + (a₁ - a₃) / 3) * Q ^ 2 - (2 + Q ^ 2) / 6) * I : ℂ).re -
        (faddeevPhiLog b z).re) := by
    simp only [holExponent, ← hQdef, ← hz, he]
    simp [-inv_re, -inv_im]
  have he1 : ∀ y : ℝ, e * y ≤ |y| := fun y => by
    simpa [abs_mul, he'] using le_abs_self (e * y)
  have h3 : -(2 * π * max z.re 0 * (-(e * (1 - a₁) * (Q.re / 2)))) * -e =
      -(π * Q.re * (1 - a₁) * max z.re 0) := by
    linear_combination (-(π * Q.re * (1 - a₁) * max z.re 0)) * he2
  have h4 : π * Q.re * (1 - a₁) * (max u 0 - M) ≤ π * Q.re * (1 - a₁) * max z.re 0 :=
    mul_le_mul_of_nonneg_left hmax (mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith))
      (sub_nonneg.2 h₁))
  have h5 : π * Q.re * (1 - a₁) * M ≤ π * M * (1 - a₁) * M := by
    have : 0 ≤ M := (norm_nonneg _).trans hQ
    gcongr
    exact (le_abs_self _).trans hQre
  rw [hG, weightRate, mul_sub]
  have h6 := he1 ((π / 4 * ((a₁ * a₃ + (a₁ - a₃) / 3) * Q ^ 2 - (2 + Q ^ 2) / 6) * I : ℂ).re)
  have h7 := he1 (-((faddeevPhiLog b z).re + 2 * π * max z.re 0 *
    -(e * (1 - a₁) * (Q.re / 2))))
  rw [abs_neg] at h7
  have h8 := hlog z hzY
  rw [hzim] at h8
  linarith [h3, h4, h5, h6, h7, h8, hφ]

end QuantumTeichmuller

end
