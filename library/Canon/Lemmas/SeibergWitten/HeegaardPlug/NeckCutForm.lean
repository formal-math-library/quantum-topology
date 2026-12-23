/-
The one-forms of guides in the neck, cut off.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFieldBounds

/-!
# One-forms of guides that are cut off

The one-form of a guide is cut off near the boundary of its strip. If the angle by which the lines
turn is small, then the field is still near the lines.

## Main definition

* `SeibergWitten.HeegaardPlug.neckFactor`: the factor that cuts the one-form off.

## Main result

* `SeibergWitten.HeegaardPlug.stripNorm_curlField_neckForm_le`: the field is near the lines.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The field of a one-form with a factor. -/
theorem curlField_smul {χ : ℝ × ℂ × ℝ → ℝ} {ψ : ℝ × ℂ × ℝ → ℝ × ℝ} {x : ℝ × ℂ × ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hψ : DifferentiableAt ℝ ψ x) :
    curlField (fun x => χ x • ψ x) x - (0, 1) = χ x • (curlField ψ x - (0, 1)) +
      (⟨fderiv ℝ χ x (0, I, 0) * (ψ x).2, fderiv ℝ χ x (0, 0, 1) * (ψ x).1 -
        fderiv ℝ χ x (0, 1, 0) * (ψ x).2⟩, -(fderiv ℝ χ x (0, I, 0) * (ψ x).1)) := by
  have h1 (v : ℝ × ℂ × ℝ) : fderiv ℝ (fun x => χ x • ψ x) x v =
      χ x • fderiv ℝ ψ x v + fderiv ℝ χ x v • ψ x := by
    rw [fderiv_fun_smul hχ hψ]
    rfl
  simp only [curlField, h1]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp
  · simp
    ring
  · simp
    ring

variable {w μ D b η : ℝ} {S : ℝ → ℝ} {β X Y : ℝ × ℝ → ℝ} {s t : ℝ} {z : ℂ}

/-- The factor that cuts the one-form of a guide off. -/
def neckFactor (η : ℝ) (h : ℝ → ℝ) (x : ℝ × ℂ × ℝ) : ℝ :=
  Real.smoothTransition (2 - (x.2.1.im / (η * h x.2.2 / 2)) ^ 2)

/-- The factor is smooth. -/
theorem contDiffAt_neckFactor (hμ : μ ≠ 0) (hη : η ≠ 0) (hS : ContDiff ℝ ∞ S)
    (hS0 : S ((D - t) / μ) ≠ 0) :
    ContDiffAt ℝ ∞ (neckFactor η (neckHeight S μ D)) (s, z, t) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => S ((D - x.2.2) / μ)) (s, z, t) :=
    hS.contDiffAt.comp (s, z, t) (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => x.2.1.im) (s, z, t) :=
    imCLM.contDiff.contDiffAt.comp (s, z, t) (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => η * neckHeight S μ D x.2.2 / 2) (s, z, t) :=
    (contDiffAt_const.mul (contDiffAt_const.mul (h1.pow 2))).div_const 2
  have h4 : η * neckHeight S μ D t / 2 ≠ 0 := by simp [neckHeight, hμ, hη, hS0]
  exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp (s, z, t)
    (contDiffAt_const.sub ((h2.div h3 h4).pow 2))

/-- The derivative of the factor. -/
theorem fderiv_neckFactor (hμ : μ ≠ 0) (hη : η ≠ 0) (hS : ContDiff ℝ ∞ S)
    (hS0 : S ((D - t) / μ) ≠ 0) (x : ℝ) (u : ℂ × ℝ) :
    let r := (D - t) / μ
    let ρ := η * (μ * S r) ^ 2 / 2
    fderiv ℝ (neckFactor η (neckHeight S μ D)) (s, z, t) (x, u) =
      deriv Real.smoothTransition (2 - (z.im / ρ) ^ 2) *
        -(2 * (z.im / ρ) * ((u.1.im + 2 * z.im * (deriv S r / (μ * S r)) * u.2) / ρ)) := by
  intro r ρ
  have h3 := (contDiffAt_neckFactor (s := s) (z := z) hμ hη hS hS0).differentiableAt (by simp)
  have h4 : HasDerivAt (fun ε : ℝ => (s, z, t) + ε • (x, u)) (x, u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x, u)).const_add (s, z, t)
  have h5 := h3.hasFDerivAt.comp_hasDerivAt_of_eq 0 h4 (by simp)
  have h6 : HasDerivAt (fun ε : ℝ => z.im + ε * u.1.im) u.1.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.1.im).const_add z.im
  have h7 : HasDerivAt (fun ε : ℝ => (D - (t + ε * u.2)) / μ) (-u.2 / μ) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_add t).const_sub D).div_const μ
  have h8 := (hS.differentiable (by simp) r).hasDerivAt.comp_of_eq 0 h7 (by simp [r])
  have h9 := h6.div ((((h8.pow 2).const_mul (μ ^ 2)).const_mul η).div_const 2)
    (by simp [hμ, hη, hS0])
  have h10 := (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)
    (2 - (z.im / ρ) ^ 2)).hasDerivAt.comp_of_eq 0 ((h9.pow 2).const_sub 2)
      (by simp [ρ, r, mul_pow])
  refine h5.unique ((h10.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)).congr_deriv ?_)
  · simp [neckFactor, neckHeight]
  · have h12 : S r ≠ 0 := hS0
    simp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply, zero_mul, add_zero, ρ]
    congr 1
    push_cast
    field_simp
    ring

/-- The length of a sum. -/
theorem stripNorm_add_le (h : ℝ) (u v : ℂ × ℝ) :
    stripNorm h (u + v) ≤ stripNorm h u + stripNorm h v := by
  have h1 := mul_le_mul_of_nonneg_left (abs_add_le u.1.re v.1.re) (Real.sqrt_nonneg h)
  have h2 := div_le_div_of_nonneg_right (abs_add_le u.1.im v.1.im) (Real.sqrt_nonneg h)
  have h3 := abs_add_le u.2 v.2
  simp only [stripNorm, Prod.fst_add, Prod.snd_add, add_re, add_im]
  rw [mul_add] at h1
  rw [add_div] at h2
  linarith

/-- The length of a multiple. -/
theorem stripNorm_smul (h c : ℝ) (u : ℂ × ℝ) : stripNorm h (c • u) = |c| * stripNorm h u := by
  simp only [stripNorm, Prod.smul_fst, Prod.smul_snd, real_smul, re_ofReal_mul, im_ofReal_mul,
    smul_eq_mul, abs_mul]
  ring

/-- The one-form of a guide in the neck, cut off. -/
theorem stripNorm_curlField_neckForm_le {B : ℝ} (hB : ∀ q, |deriv Real.smoothTransition q| ≤ B)
    (hw : w ≠ 0) (hμ : 0 < μ) (hη : η ∈ Ioc 0 1) (hS : ContDiff ℝ ∞ S)
    (hS0 : 0 < S ((D - t) / μ)) (hβ : JetLE b β (s, (D - t) / μ)) (hb : b ≤ 1)
    (hX : ContDiffAt ℝ ∞ X (s, (D - t) / μ)) (hY : ContDiffAt ℝ ∞ Y (s, (D - t) / μ))
    (hY1 : |Y (s, (D - t) / μ)| * (1 + |w|) ≤ η * (μ * S ((D - t) / μ)) ^ 2)
    (hz : |z.im| ≤ η * (μ * S ((D - t) / μ)) ^ 2) :
    stripNorm ((μ * S ((D - t) / μ)) ^ 2)
      (curlField (fun x => neckFactor η (neckHeight S μ D) x • neckForm w μ D S β X Y x)
        (s, z, t) - (0, 1)) ≤
      (2 + 16 * B) * (b + b ^ 2 * (S ((D - t) / μ) + |deriv S ((D - t) / μ)|)) := by
  have h0 := contDiffAt_neckFactor (s := s) (z := z) hμ.ne' hη.1.ne' hS hS0.ne'
  have h1 := fderiv_neckFactor (s := s) (z := z) hμ.ne' hη.1.ne' hS hS0.ne' 0
  have h2 := contDiffAt_neckForm (x := (s, z, t)) (w := w) hμ.ne' hS hS0.ne' hβ.1 hX hY
  rw [curlField_smul (h0.differentiableAt (by simp)) (h2.differentiableAt (by simp)),
    curlField_neckForm hw hμ.ne' hS hS0.ne' hβ.1 hX hY]
  simp only at h1
  set χ := neckFactor η (neckHeight S μ D)
  have hηm : η * (μ * S ((D - t) / μ)) ^ 2 ≤ (μ * S ((D - t) / μ)) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) hη.2
  have h3 : |Y (s, (D - t) / μ)| ≤ (μ * S ((D - t) / μ)) ^ 2 := by
    refine le_trans ?_ (hY1.trans hηm)
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg w])
  have h4 := stripNorm_neckField_sub_le (w := w) (X := X) hμ hS0 hβ hb h3 (hz.trans hηm)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hb0 := hβ.nonneg
  have h5 : |(neckForm w μ D S β X Y (s, z, t)).1| ≤ b ^ 2 * |z.im| := by
    rw [neckForm, shearForm]
    simp only
    rw [abs_mul]
    gcongr
    exact abs_one_sub_cos_le hβ.abs_le
  have h6 : |(neckForm w μ D S β X Y (s, z, t)).2| ≤ b / (μ * S ((D - t) / μ)) * |z.im| +
      b ^ 2 / μ * (|Y (s, (D - t) / μ)| * |w|) := by
    have h7 : |Real.sin (β (s, (D - t) / μ))| ≤ b := Real.abs_sin_le_abs.trans hβ.abs_le
    have h8 : |fderiv ℝ β (s, (D - t) / μ) (0, 1)| ≤ b * 1 :=
      hβ.abs_fderiv_le (by simp [Prod.norm_def])
    have h9 (a : ℝ) : |w / (2 * π) * Real.sin a| ≤ |w| := by
      rw [abs_mul, abs_div, abs_of_pos Real.two_pi_pos]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
      exact div_le_self (abs_nonneg w) (by linarith [Real.pi_gt_three])
    rw [neckForm, shearForm]
    simp only
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos hμ hS0)]
      gcongr
    · rw [mul_assoc (_ / μ), abs_mul, abs_div, abs_mul, abs_of_pos hμ, abs_mul, pow_two]
      rw [mul_one] at h8
      exact mul_le_mul (by gcongr) (mul_le_mul_of_nonneg_left (h9 _) (abs_nonneg _))
        (by positivity) (by positivity)
  have e1 := h1 (I, 0)
  have e2 := h1 (1, 0)
  have e3 := h1 (0, 1)
  clear h0 h1 h2 hX hY hβ h3 hηm
  generalize (D - t) / μ = r at *
  have hm : 0 < μ * S r := mul_pos hμ hS0
  have hSm : S r = μ * S r / μ := by field_simp
  generalize μ * S r = m at *
  have hρ : 0 < η * m ^ 2 / 2 := by have := hη.1; positivity
  have hρ' : η * m ^ 2 = 2 * (η * m ^ 2 / 2) := by ring
  rw [hρ'] at hz hY1
  have hρm : η * m ^ 2 / 2 ≤ m ^ 2 / 2 := by gcongr; exact mul_le_of_le_one_left (sq_nonneg m) hη.2
  generalize η * m ^ 2 / 2 = ρ at *
  have h7 : |Y (s, r)| * |w| ≤ 2 * ρ := by nlinarith [abs_nonneg (Y (s, r))]
  have hZ : |z.im| / ρ ≤ 2 := by rwa [div_le_iff₀ hρ]
  have hZ0 : 0 ≤ |z.im| / ρ := by positivity
  have hZρ : |z.im| = |z.im| / ρ * ρ := (div_mul_cancel₀ _ hρ.ne').symm
  have f1 : |fderiv ℝ χ (s, z, t) (0, I, 0)| ≤ B * (2 * (|z.im| / ρ) / ρ) := by
    rw [e1]
    simp only [I_im, mul_zero, add_zero]
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_div, abs_div, abs_one, abs_two, abs_of_pos hρ,
      mul_one_div]
    gcongr
    exact hB _
  have f2 : fderiv ℝ χ (s, z, t) (0, 1, 0) = 0 := by
    rw [e2]
    simp
  have f3 : |fderiv ℝ χ (s, z, t) (0, 0, 1)| ≤ B * (4 * (|z.im| / ρ) ^ 2 * |deriv S r| / m) := by
    rw [e3]
    simp only [zero_im, mul_one, zero_add]
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_mul, abs_div, abs_two,
      abs_of_pos hρ, abs_of_pos hm]
    calc _ ≤ B * (2 * (|z.im| / ρ) * (2 * |z.im| * (|deriv S r| / m) / ρ)) := by
          gcongr
          exact hB _
      _ = _ := by ring
  refine (stripNorm_add_le _ _ _).trans ?_
  rw [stripNorm_smul, f2]
  have g1 : |χ (s, z, t)| * stripNorm (m ^ 2) (neckField w μ D S β X Y (s, z, t) - (0, 1)) ≤
      2 * b + 2 * b ^ 2 * S r := by
    refine (mul_le_of_le_one_left ?_ ?_).trans h4
    · unfold stripNorm
      positivity
    · exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
        (Real.smoothTransition.le_one _)
  generalize fderiv ℝ χ (s, z, t) (0, I, 0) = c₁ at *
  generalize fderiv ℝ χ (s, z, t) (0, 0, 1) = c₃ at *
  generalize |z.im| / ρ = Z at *
  rw [hZρ] at h5 h6
  have g2 : m * |c₁ * (neckForm w μ D S β X Y (s, z, t)).2| ≤
      8 * B * b + 8 * B * b ^ 2 * S r := by
    rw [abs_mul]
    calc _ ≤ m * (B * (2 * Z / ρ) * (b / m * (Z * ρ) + b ^ 2 / μ * (2 * ρ))) := by
          gcongr
          exact h6.trans (by gcongr)
      _ = 2 * B * b * Z ^ 2 + 4 * B * b ^ 2 * (m / μ) * Z := by
          field_simp
          ring
      _ ≤ 2 * B * b * 2 ^ 2 + 4 * B * b ^ 2 * (m / μ) * 2 := by gcongr
      _ = _ := by
          rw [hSm]
          ring
  have g3 : |c₃ * (neckForm w μ D S β X Y (s, z, t)).1| / m ≤ 16 * B * b ^ 2 * |deriv S r| := by
    rw [abs_mul]
    calc _ ≤ B * (4 * Z ^ 2 * |deriv S r| / m) * (b ^ 2 * (Z * ρ)) / m := by gcongr
      _ ≤ B * (4 * 2 ^ 2 * |deriv S r| / m) * (b ^ 2 * (2 * (m ^ 2 / 2))) / m := by gcongr
      _ = _ := by
          field_simp
          ring
  have g4 : |c₁ * (neckForm w μ D S β X Y (s, z, t)).1| ≤ 8 * B * b := by
    rw [abs_mul]
    calc _ ≤ B * (2 * Z / ρ) * (b ^ 2 * (Z * ρ)) := by gcongr
      _ = 2 * B * b ^ 2 * Z ^ 2 := by field_simp
      _ ≤ 2 * B * (b * 1) * 2 ^ 2 := by
          rw [pow_two b]
          gcongr
      _ = _ := by ring
  refine (add_le_add_left g1 _).trans ?_
  simp only [stripNorm, Real.sqrt_sq hm.le, zero_mul, sub_zero, abs_neg]
  have g5 : 0 ≤ 8 * B * b ^ 2 * S r + 2 * b ^ 2 * |deriv S r| := by positivity
  linarith

end SeibergWitten.HeegaardPlug
