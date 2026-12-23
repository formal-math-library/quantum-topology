/-
Solutions of the Seiberg-Witten equations at other scales.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FieldLength

/-!
# Solutions at other scales

The equations for a field `(c, w)` with the factor `κ` do not change under dilations, if the field
is divided by the scale `l` and `κ` is multiplied by its third power. For a field that vanishes in
first order this compares a small ball about a zero with the ball of radius one.

## Main result

* `SeibergWitten.ZeroLine.IsSolutionOn.comp_scale`
-/

open Complex EmbeddedContact
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {l : ℝ} {α : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (p₀ x u v : ℂ × ℂ)

private theorem fderiv_comp_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (f : ℂ × ℂ → E) :
    fderiv ℝ (fun x => a • f (p₀ + l • x)) x = (a * l) • fderiv ℝ f (p₀ + l • x) := by
  have h := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun x => f (p₀ + l • x)) a) x
  refine h.trans ?_
  rw [Pi.smul_apply, mul_smul, ← fderiv_comp_add_left p₀]
  exact congrArg (a • ·) (fderiv_comp_smul (f := fun x => f (p₀ + x)) l)

theorem connectionCurvature_comp_scale :
    connectionCurvature (fun x => l • A (p₀ + l • x)) x u v =
      l ^ 2 * connectionCurvature A (p₀ + l • x) u v := by
  have h : fderiv ℝ (fun x => l • A (p₀ + l • x)) x = (l * l) • fderiv ℝ A (p₀ + l • x) :=
    fderiv_comp_scale p₀ x l A
  simp only [connectionCurvature, h, smul_apply, smul_eq_mul]
  ring

theorem covariantDeriv_comp_scale :
    covariantDeriv (fun x => l • A (p₀ + l • x)) (fun x => (√l)⁻¹ • α (p₀ + l • x)) x v =
      ((√l)⁻¹ * l) • covariantDeriv A α (p₀ + l • x) v := by
  simp only [covariantDeriv, fderiv_comp_scale, smul_apply, smul_eq_mul]
  simp only [real_smul]
  push_cast
  ring

theorem gradientSq_comp_scale (hl : 0 < l) :
    gradientSq (fun x => l • A (p₀ + l • x)) (fun x => (√l)⁻¹ • α (p₀ + l • x)) x =
      l * gradientSq A α (p₀ + l • x) := by
  have h : ‖(√l)⁻¹ * l‖ ^ 2 = l := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hl.le]
    field_simp
  simp only [gradientSq, covariantDeriv_comp_scale, norm_smul, mul_pow, h, Finset.mul_sum]

theorem antiSelfDual_comp_scale (k : Fin 3) :
    antiSelfDual (fun x => l • A (p₀ + l • x)) x k = l ^ 2 * antiSelfDual A (p₀ + l • x) k := by
  have h (i j : Fin 4) : curvature (fun x => l • A (p₀ + l • x)) i j x =
    l ^ 2 * curvature A i j (p₀ + l • x) := connectionCurvature_comp_scale p₀ x _ _
  fin_cases k <;> simp [antiSelfDual, h] <;> ring

theorem fieldLength_comp_scale {κ : ℝ} (hκ : 0 < κ) (hl : 0 < l) (c : ℂ × ℂ → ℝ) (w : ℂ × ℂ → ℂ) :
    fieldLength (l ^ 3 * κ) (fun x => l⁻¹ * c (p₀ + l • x)) (fun x => l⁻¹ • w (p₀ + l • x)) x =
      l⁻¹ * fieldLength κ c w (p₀ + l • x) := by
  have h1 : (l ^ 3 * κ) ^ (-(2 / 3) : ℝ) = l⁻¹ ^ 2 * κ ^ (-(2 / 3) : ℝ) := by
    rw [Real.mul_rpow (by positivity) hκ.le, ← Real.rpow_natCast, ← Real.rpow_mul hl.le, inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_neg hl.le]
    norm_num
  have h2 : ‖l⁻¹‖ ^ 2 = l⁻¹ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [fieldLength, fieldLength, h1, norm_smul, mul_pow, mul_pow, h2, mul_left_comm, ← mul_add,
    ← mul_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end SeibergWitten.MovingField

namespace SeibergWitten.ZeroLine

open MovingField

variable {κ l : ℝ} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}

/-- **Solutions at other scales**. -/
theorem IsSolutionOn.comp_scale (h : IsSolutionOn κ c w U A α β) (hl : 0 < l) (p₀ : ℂ × ℂ) :
    IsSolutionOn (l ^ 3 * κ) (fun x => l⁻¹ * c (p₀ + l • x)) (fun x => l⁻¹ • w (p₀ + l • x))
      ((fun x => p₀ + l • x) ⁻¹' U) (fun x => l • A (p₀ + l • x))
        (fun x => (√l)⁻¹ • α (p₀ + l • x)) (fun x => (√l)⁻¹ • β (p₀ + l • x)) := by
  have hφ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E}
      (hf : ContDiffOn ℝ ∞ f U) (a : ℝ) :
      ContDiffOn ℝ ∞ (fun x => a • f (p₀ + l • x)) ((fun x => p₀ + l • x) ⁻¹' U) :=
    (hf.comp (contDiff_const.add (contDiff_const_smul l)).contDiffOn fun _ hx => hx).const_smul a
  have h1 : ((√l)⁻¹ : ℂ) ^ 2 = (l : ℂ)⁻¹ := by
    rw [inv_pow, ← ofReal_pow, Real.sq_sqrt hl.le]
  have h2 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  refine ⟨hφ h.contDiffOn_form l, hφ h.contDiffOn_first _, hφ h.contDiffOn_second _,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h3 := h.dbarAlong_fst _ hx
    simp only [dbarAlong, delAlong, covariantDeriv_comp_scale, mul_smul_comm] at h3 ⊢
    rw [← smul_add, h3, smul_sub]
  · have h3 := h.dbarAlong_snd _ hx
    simp only [dbarAlong, delAlong, covariantDeriv_comp_scale, mul_smul_comm] at h3 ⊢
    rw [← smul_add, h3, ← smul_sub, smul_neg]
  · have h3 := h.curvature_eq _ hx
    simp only [connectionCurvature_comp_scale, real_smul, map_mul, conj_ofReal]
    push_cast
    have h4 : (l : ℂ)⁻¹ * l = 1 := inv_mul_cancel₀ h2
    linear_combination (l : ℂ) ^ 2 * h3 -
      2 * l ^ 3 * κ * I * (conj (α (p₀ + l • x)) * β (p₀ + l • x)) * h1 -
      2 * l ^ 2 * κ * I * (conj (α (p₀ + l • x)) * β (p₀ + l • x) - w (p₀ + l • x)) * h4
  · have h3 := h.trace_eq _ hx
    simp only [connectionCurvature_comp_scale, norm_smul, mul_pow]
    have h4 : ‖(√l)⁻¹‖ ^ 2 = l⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hl.le]
    have h5 : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    rw [h4]
    linear_combination l ^ 2 * h3 -
      l ^ 2 * κ * (‖α (p₀ + l • x)‖ ^ 2 - ‖β (p₀ + l • x)‖ ^ 2 - c (p₀ + l • x)) * h5

end SeibergWitten.ZeroLine
