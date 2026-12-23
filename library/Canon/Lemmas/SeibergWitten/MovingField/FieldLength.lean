/-
The length of a field that may vanish, made smooth.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Bochner

/-!
# The length of a field that may vanish

The length of a field is not smooth at the zeros of the field. On the scale at which the solutions
of the Seiberg-Witten equations see a zero, we replace it by a smooth function.

## Main definition

* `SeibergWitten.MovingField.fieldLength`

## Main result

* `SeibergWitten.MovingField.flatLaplacian_fieldLength_le`: the Laplacian of the length.
-/

open Topology

noncomputable section

namespace SeibergWitten.MovingField

variable {κ D : ℝ} {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

/-- The length of the field with the components `c` and `w`, made smooth. -/
def fieldLength (κ : ℝ) (c : ℂ × ℂ → ℝ) (w : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  √(c p ^ 2 + 4 * ‖w p‖ ^ 2 + κ ^ (-(2 / 3) : ℝ))

private theorem rpow_neg_sq (hκ : 0 < κ) : κ ^ (-(2 / 3) : ℝ) = (κ ^ (-(1 / 3) : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
  norm_num

private theorem arg_pos (hκ : 0 < κ) : 0 < c p ^ 2 + 4 * ‖w p‖ ^ 2 + κ ^ (-(2 / 3) : ℝ) := by
  have := Real.rpow_pos_of_pos hκ (-(2 / 3))
  positivity

theorem fieldLength_pos (hκ : 0 < κ) : 0 < fieldLength κ c w p := Real.sqrt_pos.2 (arg_pos hκ)

theorem le_fieldLength (hκ : 0 < κ) : κ ^ (-(1 / 3) : ℝ) ≤ fieldLength κ c w p := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← rpow_neg_sq hκ]
  exact le_add_of_nonneg_left (by positivity)

theorem sqrt_le_fieldLength (hκ : 0 < κ) : √(c p ^ 2 + 4 * ‖w p‖ ^ 2) ≤ fieldLength κ c w p :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.rpow_pos_of_pos hκ _).le)

theorem fieldLength_le (hκ : 0 < κ) :
    fieldLength κ c w p ≤ √(c p ^ 2 + 4 * ‖w p‖ ^ 2) + κ ^ (-(1 / 3) : ℝ) := by
  have h := Real.rpow_pos_of_pos hκ (-(1 / 3))
  rw [fieldLength, rpow_neg_sq hκ, Real.sqrt_le_left (by positivity), add_sq,
    Real.sq_sqrt (by positivity)]
  linarith [mul_nonneg (Real.sqrt_nonneg (c p ^ 2 + 4 * ‖w p‖ ^ 2)) h.le]

theorem contDiffAt_fieldLength {n : WithTop ℕ∞} (hκ : 0 < κ) (hc : ContDiffAt ℝ n c p)
    (hw : ContDiffAt ℝ n w p) : ContDiffAt ℝ n (fieldLength κ c w) p :=
  (((hc.pow 2).add (contDiffAt_const.mul (hw.norm_sq ℝ))).add contDiffAt_const).sqrt
    (arg_pos hκ).ne'

/-- The Laplacian of the square of the length of a function with bounded derivatives. -/
private theorem flatLaplacian_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) (h : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n f p‖ ≤ D) :
    flatLaplacian (fun q => ‖f q‖ ^ 2) p ≤ 16 * D ^ 2 := by
  have h0 : ‖f p‖ ≤ D := by simpa using h 0 (by norm_num)
  have hD := (norm_nonneg _).trans h0
  have h1 (i : Fin 4) : ‖fderiv ℝ f p (axis i)‖ ≤ D := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_axis, mul_one, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ f),
      norm_iteratedFDeriv_fderiv]
    exact h 1 (by norm_num)
  have h2 (i : Fin 4) : ‖fderiv ℝ (fderiv ℝ f) p (axis i) (axis i)‖ ≤ D := by
    have h2 := (fderiv ℝ (fderiv ℝ f) p).le_opNorm₂ (axis i) (axis i)
    rw [norm_axis, mul_one, mul_one] at h2
    refine h2.trans ?_
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f)),
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact h 2 le_rfl
  have h3 : (fun q => ‖f q‖ ^ 2) = fun q => innerSL ℝ (f q) (f q) := by
    funext q
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have h4 : ‖flatLaplacian f p‖ ≤ 4 * D := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans ?_)
    simp
  rw [h3, flatLaplacian_bilin _ hf hf]
  change inner ℝ (f p) (flatLaplacian f p) + inner ℝ (flatLaplacian f p) (f p) +
    (2 : ℝ) • ∑ i, inner ℝ (fderiv ℝ f p (axis i)) (fderiv ℝ f p (axis i)) ≤ 16 * D ^ 2
  simp only [real_inner_self_eq_norm_sq, smul_eq_mul]
  have h5 : ∑ i, ‖fderiv ℝ f p (axis i)‖ ^ 2 ≤ 4 * D ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans ?_
    simp
  have h6 : inner ℝ (f p) (flatLaplacian f p) ≤ D * (4 * D) :=
    (real_inner_le_norm _ _).trans (mul_le_mul h0 h4 (norm_nonneg _) hD)
  rw [real_inner_comm (f p) (flatLaplacian f p)]
  linarith

/-- The Laplacian of a root. -/
private theorem flatLaplacian_sqrt_le {f : ℂ × ℂ → ℝ} (hf : ContDiffAt ℝ 2 f p) (h0 : 0 < f p) :
    flatLaplacian (fun q => √(f q)) p ≤ flatLaplacian f p / (2 * √(f p)) := by
  have h1 {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => √x) (2 * √x)⁻¹ x := by
    simpa using (hasDerivAt_id x).sqrt hx.ne'
  have h2 : deriv (fun x => √x) =ᶠ[𝓝 (f p)] fun x => (2 * √x)⁻¹ := by
    filter_upwards [lt_mem_nhds h0] with x hx using (h1 hx).deriv
  have h3 := ((h1 h0).const_mul 2).fun_inv (by positivity)
  rw [flatLaplacian_comp (φ := fun x => √x) (contDiffAt_id.sqrt h0.ne') hf, (h1 h0).deriv,
    h2.deriv_eq, h3.deriv, inv_mul_eq_div]
  have h4 : -(2 * (2 * √(f p))⁻¹) / (2 * √(f p)) ^ 2 ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.2 (by positivity)
  linarith [mul_nonpos_of_nonpos_of_nonneg h4
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (fderiv ℝ f p (axis i)))]

/-- **The Laplacian of the length** of the field. -/
theorem flatLaplacian_fieldLength_le (hκ : 0 < κ) (hc : ContDiffAt ℝ 2 c p)
    (hw : ContDiffAt ℝ 2 w p)
    (h : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n c p‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w p‖ ≤ D) :
    flatLaplacian (fieldLength κ c w) p ≤ 40 * D ^ 2 / fieldLength κ c w p := by
  have h1 := flatLaplacian_norm_sq_le hc fun n hn => (h n hn).1
  have h2 := flatLaplacian_norm_sq_le hw fun n hn => (h n hn).2
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have hw' : ContDiffAt ℝ 2 (fun q => 4 * ‖w q‖ ^ 2) p := contDiffAt_const.mul (hw.norm_sq ℝ)
  have h3 := flatLaplacian_sqrt_le (((hc.pow 2).add hw').add contDiffAt_const)
    (arg_pos (c := c) (w := w) hκ)
  refine h3.trans ?_
  rw [flatLaplacian_add ((hc.pow 2).add hw') contDiffAt_const, flatLaplacian_add (hc.pow 2) hw',
    flatLaplacian_const_mul (hw.norm_sq ℝ), flatLaplacian_const]
  have h4 := fieldLength_pos (c := c) (w := w) (p := p) hκ
  change _ / (2 * fieldLength κ c w p) ≤ _
  rw [div_le_div_iff₀ (by positivity) h4]
  nlinarith

end SeibergWitten.MovingField
