import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped

/-!
# The integrand at complex angles

Along a line of shapes `α + wβ` the weights of the tetrahedra extend holomorphically to complex `w`
in the strip over the shapes: the imaginary part of `w` moves the argument of the dilogarithm along
the real axis and gives a phase and a constant factor.

## Main results

* `RefinedNotions.AngledVolume.lineWeight_add_mul_I`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset QuantumTeichmuller
open scoped Real

namespace RefinedNotions.AngledVolume

variable {b : ℂ} {Q : ℝ}

/-- The weight of a tetrahedron with the angles `π (a₁ + w c₁)` and `π (a₃ + w c₃)`, where `w` is
complex. -/
def lineWeight (b : ℂ) (Q : ℝ) (ε : ℤˣ) (a₁ a₃ c₁ c₃ u x₀ : ℝ) (w : ℂ) : ℂ :=
  exp (((ε : ℤ) : ℝ) * (π / 4 * Q ^ 2 *
      (w * (a₁ * c₃ - a₃ * c₁ + (c₁ - c₃) / 3) + w ^ 2 * c₁ * c₃)) * I +
      π * Q * w * (c₁ * x₀ + c₃ * u)) *
    extWeight b Q ε a₁ a₃ (u + w * I * (((ε : ℤ) : ℝ) * c₁ * (Q / 2) : ℝ)) x₀

/-- The imaginary part of the angles moves the argument of the dilogarithm. -/
theorem lineWeight_add_mul_I (hQ : 0 < Q) (ε : ℤˣ) (a₁ a₃ c₁ c₃ u x₀ r s : ℝ) :
    lineWeight b Q ε a₁ a₃ c₁ c₃ u x₀ (r + s * I) =
      exp ((((ε : ℤ) : ℝ) * (π / 4 * Q ^ 2 * s * ((a₃ - 1 / 3) * c₁ - (a₁ - 1 / 3) * c₃)) : ℝ) +
        (π * Q * s * (c₁ * x₀ + c₃ * u) -
          ((ε : ℤ) : ℝ) * (π / 4 * Q ^ 2 * s ^ 2 * c₁ * c₃) : ℝ) * I) *
      extWeight b Q ε (a₁ + r * c₁) (a₃ + r * c₃)
        ((u - ((ε : ℤ) : ℝ) * s * c₁ * (Q / 2) : ℝ) : ℂ) x₀ := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hext := extWeight_add_mul_I (b := b) hQ ε a₁ a₃ (a₃ + r * c₃)
    (((ε : ℤ) : ℝ) * r * c₁ * (Q / 2)) 0 (u - ((ε : ℤ) : ℝ) * s * c₁ * (Q / 2)) x₀
  rw [shiftPhase] at hext
  set e : ℝ := ((ε : ℤ) : ℝ) with he
  have ha : a₁ + e * (e * r * c₁ * (Q / 2)) / (Q / 2) = a₁ + r * c₁ := by
    field_simp
    linear_combination c₁ * r * hε
  have h1 : (u : ℂ) + (r + s * I) * I * ((e * c₁ * (Q / 2) : ℝ) : ℂ) =
      ((u - e * s * c₁ * (Q / 2) : ℝ) : ℂ) + ((e * r * c₁ * (Q / 2) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (s * e * c₁ * (Q / 2) : ℂ) * I_sq
  rw [ha, ofReal_zero, zero_mul, add_zero, weightPhase, weightPhase] at hext
  rw [lineWeight, ← he, h1, hext, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  have hε' : (e : ℂ) * e = 1 := by exact_mod_cast hε
  push_cast
  linear_combination (e * (π / 4 * Q ^ 2) * (s * (a₁ * c₃ - a₃ * c₁ + (c₁ - c₃) / 3) +
    2 * r * s * c₁ * c₃ + c₁ * c₃ * s ^ 2 * I) : ℂ) * I_sq - (π * Q * r * c₁ * x₀ : ℂ) * hε'

/-- At a real point of the line the weight is that of the shape. -/
theorem lineWeight_ofReal (hQ : 0 < Q) (ε : ℤˣ) (a₁ a₃ c₁ c₃ u x₀ r : ℝ) :
    lineWeight b Q ε a₁ a₃ c₁ c₃ u x₀ r =
      extWeight b Q ε (a₁ + r * c₁) (a₃ + r * c₃) u x₀ := by
  simpa using lineWeight_add_mul_I (b := b) hQ ε a₁ a₃ c₁ c₃ u x₀ r 0

/-- The modulus of the weight at complex angles. -/
theorem norm_lineWeight (hQ : 0 < Q) (ε : ℤˣ) (a₁ a₃ c₁ c₃ u x₀ : ℝ) (w : ℂ) :
    ‖lineWeight b Q ε a₁ a₃ c₁ c₃ u x₀ w‖ =
      Real.exp (((ε : ℤ) : ℝ) * (π / 4 * Q ^ 2 * w.im *
        ((a₃ - 1 / 3) * c₁ - (a₁ - 1 / 3) * c₃))) *
      ‖extWeight b Q ε (a₁ + w.re * c₁) (a₃ + w.re * c₃)
        ((u - ((ε : ℤ) : ℝ) * w.im * c₁ * (Q / 2) : ℝ) : ℂ) x₀‖ := by
  have h := lineWeight_add_mul_I (b := b) hQ ε a₁ a₃ c₁ c₃ u x₀ w.re w.im
  rw [re_add_im] at h
  rw [h, norm_mul, exp_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_exp, ofReal_re]

/-- A translation of the variable `x₀` multiplies the weight by a phase. -/
theorem lineWeight_add_right (hQ : 0 < Q) (ε : ℤˣ) (a₁ a₃ c₁ c₃ u x₀ y : ℝ) (w : ℂ) :
    lineWeight b Q ε a₁ a₃ c₁ c₃ u (x₀ + y) w = lineWeight b Q ε a₁ a₃ c₁ c₃ u x₀ w *
      exp ((2 * π * (((ε : ℤ) : ℝ) * (y * u)) : ℝ) * I) := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [← re_add_im w, lineWeight_add_mul_I hQ, lineWeight_add_mul_I hQ, extWeight_add_right,
    mul_comm (extWeight _ _ _ _ _ _ _), ← mul_assoc, ← exp_add,
    mul_right_comm _ (extWeight _ _ _ _ _ _ _), ← exp_add]
  congr 2
  have hε' : (((ε : ℤ) : ℝ) : ℂ) * ((ε : ℤ) : ℝ) = 1 := by exact_mod_cast hε
  push_cast at hε' ⊢
  linear_combination -(π * Q * w.im * c₁ * y * I : ℂ) * hε'

/-- The argument of the dilogarithm stays in the strip over the shapes. -/
theorem abs_sub_lt_of_mem (hQ : 0 < Q) {ε : ℤˣ} {a₁ c₁ : ℝ} {w : ℂ} (h₀ : 0 < a₁ + w.re * c₁)
    (h₁ : a₁ + w.re * c₁ < 1) :
    |((ε : ℤ) : ℝ) * (w * I * (((ε : ℤ) : ℝ) * c₁ * (Q / 2) : ℝ)).im - (1 - a₁) * (Q / 2)| <
      Q / 2 := by
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have e : ((ε : ℤ) : ℝ) * (w * I * (((ε : ℤ) : ℝ) * c₁ * (Q / 2) : ℝ)).im - (1 - a₁) * (Q / 2) =
      -((1 - (a₁ + w.re * c₁)) * (Q / 2)) := by
    rw [im_mul_ofReal, mul_I_im]
    linear_combination w.re * c₁ * (Q / 2) * hε
  rw [e, abs_neg]
  exact abs_shift_lt hQ h₀ h₁.le

/-- The weight depends continuously on the variables and the complex angles. -/
theorem continuousAt_lineWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    (a₁ a₃ c₁ c₃ : ℝ) {p : ℂ × ℝ × ℝ} (h₀ : 0 < a₁ + p.1.re * c₁) (h₁ : a₁ + p.1.re * c₁ < 1) :
    ContinuousAt (fun p : ℂ × ℝ × ℝ => lineWeight b Q ε a₁ a₃ c₁ c₃ p.2.1 p.2.2 p.1) p := by
  have h1 := continuousAt_extWeight hQ hb ε a₁ a₃
    (q := (p.2.1 + p.1 * I * (((ε : ℤ) : ℝ) * c₁ * (Q / 2) : ℝ), p.2.2))
    (by simpa using abs_sub_lt_of_mem hQ (ε := ε) h₀ h₁)
  have h2 : Continuous fun p : ℂ × ℝ × ℝ =>
      ((p.2.1 + p.1 * I * (((ε : ℤ) : ℝ) * c₁ * (Q / 2) : ℝ), p.2.2) : ℂ × ℂ) := by
    fun_prop
  have h3 := ContinuousAt.comp (f := fun p : ℂ × ℝ × ℝ =>
    ((p.2.1 + p.1 * I * (((ε : ℤ) : ℝ) * c₁ * (Q / 2) : ℝ), p.2.2) : ℂ × ℂ)) h1 h2.continuousAt
  refine ContinuousAt.mul (Continuous.continuousAt ?_) h3
  fun_prop

/-- The weight is holomorphic in the complex angles. -/
theorem differentiableAt_lineWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    (a₁ a₃ c₁ c₃ u x₀ : ℝ) {w : ℂ} (h₀ : 0 < a₁ + w.re * c₁) (h₁ : a₁ + w.re * c₁ < 1) :
    DifferentiableAt ℂ (lineWeight b Q ε a₁ a₃ c₁ c₃ u x₀) w := by
  have h1 := differentiableAt_extWeight_line hQ hb ε a₁ a₃ u x₀ (((ε : ℤ) : ℝ) * c₁ * (Q / 2)) 0
    (z := w * I) (by simpa using abs_sub_lt_of_mem hQ (ε := ε) h₀ h₁)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w * I) w := by fun_prop
  have h3 := DifferentiableAt.comp w h1 h2
  refine DifferentiableAt.mul (by fun_prop) ?_
  simpa [Function.comp_def] using h3

/-- The rate of the weight of a shaped tetrahedron. -/
theorem weightRate_le (hQ : 0 < Q) {a₁ a₃ δ : ℝ} (h₃ : δ ≤ a₃) (h : δ ≤ 1 - a₁ - a₃) (u : ℝ) :
    weightRate Q a₁ a₃ u ≤ -(π * Q * δ * |u|) := by
  have e : -(π * Q * δ * |u|) = π * Q * -(δ * |u|) := by ring
  rw [weightRate, e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, abs_of_nonpos hu]
    nlinarith
  · rw [max_eq_left hu, abs_of_nonneg hu]
    nlinarith

/-- The weight decays exponentially in the argument of the dilogarithm, locally uniformly in the
complex angles. -/
theorem exists_norm_lineWeight_le (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    {a₁ a₃ c₁ c₃ : ℝ} {w₀ : ℂ} (h₁ : 0 < a₁ + w₀.re * c₁) (h₃ : 0 < a₃ + w₀.re * c₃)
    (h : 0 < 1 - (a₁ + w₀.re * c₁) - (a₃ + w₀.re * c₃)) :
    ∃ d C : ℝ, 0 < d ∧ ∀ᶠ w in 𝓝 w₀, ∀ u x₀ : ℝ,
      ‖lineWeight b Q ε a₁ a₃ c₁ c₃ u x₀ w‖ ≤ Real.exp (C - d * |u|) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (lt_min h₁ h₃) h)
  obtain ⟨hδ'', hδ3⟩ := lt_min_iff.1 hδ'
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 hδ''
  obtain ⟨C, hC⟩ := exists_norm_extWeight_bounds hQ hb hδ
  set M : ℝ := |w₀.im| + 1 with hM
  set k : ℝ := (a₃ - 1 / 3) * c₁ - (a₁ - 1 / 3) * c₃ with hk
  have hev : ∀ g : ℂ → ℝ, Continuous g → ∀ v, v < g w₀ → ∀ᶠ w in 𝓝 w₀, v < g w :=
    fun g hg v hv => hg.continuousAt.eventually_const_lt hv
  refine ⟨π * Q * δ, π / 4 * Q ^ 2 * M * |k| + C + π * Q * δ * (M * |c₁| * (Q / 2)),
    by positivity, ?_⟩
  filter_upwards [hev (fun w => a₁ + w.re * c₁) (by fun_prop) δ hδ1,
    hev (fun w => a₃ + w.re * c₃) (by fun_prop) δ hδ2,
    hev (fun w => 1 - (a₁ + w.re * c₁) - (a₃ + w.re * c₃)) (by fun_prop) δ hδ3,
    hev (fun w => M - |w.im|) (by fun_prop) 0 (by simp [hM])] with w h1 h2 h3 h4 u x₀
  have hu : |u| - M * |c₁| * (Q / 2) ≤ |u - ((ε : ℤ) : ℝ) * w.im * c₁ * (Q / 2)| := by
    have h5 : |((ε : ℤ) : ℝ) * w.im * c₁ * (Q / 2)| ≤ M * |c₁| * (Q / 2) := by
      have h6 : |((ε : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      rw [abs_mul, abs_mul, abs_mul, h6, one_mul, abs_of_pos (half_pos hQ)]
      gcongr
      linarith
    linarith [abs_sub_abs_le_abs_sub u (((ε : ℤ) : ℝ) * w.im * c₁ * (Q / 2))]
  have hexp : ((ε : ℤ) : ℝ) * (π / 4 * Q ^ 2 * w.im * k) ≤ π / 4 * Q ^ 2 * M * |k| := by
    refine (le_abs_self _).trans ?_
    have h6 : |((ε : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [abs_mul, h6, one_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π / 4 * Q ^ 2)]
    gcongr
    linarith
  rw [norm_lineWeight hQ, ← hk]
  calc _ ≤ Real.exp (π / 4 * Q ^ 2 * M * |k|) * Real.exp (weightRate Q (a₁ + w.re * c₁)
        (a₃ + w.re * c₃) (u - ((ε : ℤ) : ℝ) * w.im * c₁ * (Q / 2)) + C) :=
        mul_le_mul (Real.exp_le_exp.2 hexp) (hC ε _ _ h1.le (by linarith) _ _).2 (norm_nonneg _)
          (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h7 := weightRate_le hQ h2.le h3.le (u - ((ε : ℤ) : ℝ) * w.im * c₁ * (Q / 2))
        have h8 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ π * Q * δ)
        linarith

end RefinedNotions.AngledVolume

end
