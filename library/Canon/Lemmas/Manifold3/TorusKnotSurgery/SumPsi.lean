/-
A diffeomorphism of the plane from a Möbius map to a similarity.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Norm

/-!
# A diffeomorphism of the plane with a prescribed germ

There is a diffeomorphism `ψ` of the plane with `ψ z = (1 + z) / (1 - z)` near `0` and `ψ z = 2 z`
for large `z`.  It is twice the composition of `z ↦ z + χ z² / (1 - z)`, for a cut-off `χ` of
small support, and `z ↦ z + χ / 2`, for a cut-off of large support.

## Main results

* `Manifold3.TorusKnotSum.exists_mobius_extension`: the diffeomorphism.
-/

open Set Filter Topology Function
open scoped ContDiff NNReal

noncomputable section

namespace Manifold3.TorusKnotSum

/-- Small members of a family vanishing at parameter `0` and outside a disc perturb the identity
to diffeomorphisms. -/
theorem exists_inverse_id_add {g : ℝ × ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, g (0, x) = 0)
    {R : ℝ} (hR : ∀ s x, R ≤ ‖x‖ → g (s, x) = 0) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∃ K : ℂ → ℂ, ContDiff ℝ ∞ K ∧
      LeftInverse K (fun x => x + g (s, x)) ∧ RightInverse K (fun x => x + g (s, x)) := by
  obtain ⟨δ, hδ, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg h0 hR
    (η := 1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun s hs => IsotopyExtension.exists_contDiff_inverse_id_add (by simp)
    (hg.comp (contDiff_const.prodMk contDiff_id)) ?_ (hsmall s (by rwa [sub_zero]))⟩
  rw [← NNReal.coe_lt_coe]
  norm_num

/-- The displacement towards the Möbius map, cut off at radius `2`, in the scale `δ`. -/
def germShift (χ : ContDiffBump (0 : ℂ)) (p : ℝ × ℂ) : ℂ :=
  (χ p.2 : ℂ) * (p.1 / (8 * (1 + p.1 ^ 2)) : ℝ) *
    (p.2 ^ 2 * (1 - ((p.1 / (8 * (1 + p.1 ^ 2)) : ℝ) : ℂ) * p.2)⁻¹)

/-- The function `s / (8 (1 + s²))` is at most `1 / 8` in absolute value. -/
theorem abs_scale_le (s : ℝ) : |s / (8 * (1 + s ^ 2))| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 * (1 + s ^ 2) by positivity),
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|s| - 1), sq_abs s]

/-- The displacement is smooth. -/
theorem contDiff_germShift {χ : ContDiffBump (0 : ℂ)} (hχ : χ.rOut = 2) :
    ContDiff ℝ ∞ (germShift χ) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge ‖p.2‖ 3 with hp | hp
  · have hq : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((q.1 / (8 * (1 + q.1 ^ 2)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.div
        (contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2))) fun q => by positivity)
    have hne : 1 - ((p.1 / (8 * (1 + p.1 ^ 2)) : ℝ) : ℂ) * p.2 ≠ 0 := fun h => by
      have h1 := congrArg (‖·‖) (sub_eq_zero.1 h)
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      nlinarith [abs_scale_le p.1, norm_nonneg p.2]
    exact (((Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_snd)).mul hq).contDiffAt).mul
      ((contDiff_snd.pow 2).contDiffAt.mul
        ((contDiff_const.sub (hq.mul contDiff_snd)).contDiffAt.inv hne))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds
      (show (2 : ℝ) < ‖p.2‖ by linarith)] with q hq
    rw [germShift, χ.zero_of_le_dist (by rw [hχ, dist_zero_right]; exact le_of_lt hq)]
    simp

/-- A cut-off equal to `1` on the unit disc and to `0` outside the disc of radius `2`. -/
def planeBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- **The diffeomorphism of the plane.** -/
theorem exists_mobius_extension : ∃ ψ ψ' : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ' ∧
    LeftInverse ψ' ψ ∧ RightInverse ψ' ψ ∧ (∀ᶠ z in 𝓝 0, ψ z = (1 + z) / (1 - z)) ∧
    ∃ R : ℝ, ∀ w : ℂ, R ≤ ‖w‖ → ψ' w = w / 2 := by
  set χ := planeBump
  have hχz : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by rwa [dist_zero_right])
  have hχ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → χ z = 1 := fun z hz =>
    χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_inverse_id_add
    (g := fun p : ℝ × ℂ => ((p.1 * χ p.2 : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (χ.contDiff.comp contDiff_snd)))
    (by simp) (R := 2) (fun s x hx => by simp [hχz x hx])
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_inverse_id_add (g := germShift χ) (contDiff_germShift rfl)
    (by simp [germShift]) (R := 2) (fun s x hx => by simp [germShift, hχz x hx])
  obtain ⟨K₁, hK₁, hl₁, hr₁⟩ := h₁ (δ₁ / 2) (by rw [abs_of_pos] <;> linarith)
  obtain ⟨K₂, hK₂, hl₂, hr₂⟩ := h₂ (δ₂ / 2) (by rw [abs_of_pos] <;> linarith)
  -- the two scales
  set c : ℂ := ((δ₁ : ℝ) : ℂ) with hc_def
  set δ : ℝ := δ₂ / 2 / (8 * (1 + (δ₂ / 2) ^ 2)) with hδ_def
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 hδ₁.ne'
  have hδ : 0 < δ := by positivity
  have hd : ((δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  set P₁ : ℂ → ℂ := fun z => c * z + ((δ₁ / 2 * χ (c * z) : ℝ) : ℂ)
  set P₂ : ℂ → ℂ := fun z => z / δ + germShift χ (δ₂ / 2, z / δ)
  refine ⟨fun z => 2 * (P₁ ((δ : ℂ) * P₂ z) / c),
    fun w => (δ : ℂ) * K₂ (K₁ (c * (w / 2)) / c / δ), ?_, ?_, fun z => ?_, fun w => ?_, ?_,
    2 * (2 / δ₁ + 2 * δ + 1), fun w hw => ?_⟩
  · have hP₂ : ContDiff ℝ ∞ P₂ := (contDiff_id.mul contDiff_const).add
      ((contDiff_germShift rfl).comp (contDiff_const.prodMk (contDiff_id.mul contDiff_const)))
    have hP₁ : ContDiff ℝ ∞ P₁ := (contDiff_const.mul contDiff_id).add
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (χ.contDiff.comp (contDiff_const.mul contDiff_id))))
    exact contDiff_const.mul ((hP₁.comp (contDiff_const.mul hP₂)).mul contDiff_const)
  · exact contDiff_const.mul (hK₂.comp (((hK₁.comp (contDiff_const.mul
      (contDiff_id.mul contDiff_const))).mul contDiff_const).mul contDiff_const))
  · have e₁ : K₁ (P₁ ((δ : ℂ) * P₂ z)) = c * ((δ : ℂ) * P₂ z) := hl₁ (c * ((δ : ℂ) * P₂ z))
    have e₂ : K₂ (P₂ z) = z / δ := hl₂ (z / δ)
    dsimp only
    rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℂ)), mul_div_cancel₀ _ hc, e₁,
      mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ hd, e₂, mul_div_cancel₀ _ hd]
  · have e₁ : P₂ ((δ : ℂ) * K₂ (K₁ (c * (w / 2)) / c / δ)) = K₁ (c * (w / 2)) / c / δ := by
      simp only [P₂, mul_div_cancel_left₀ _ hd]
      exact hr₂ _
    have e₂ : P₁ (K₁ (c * (w / 2)) / c) = c * (w / 2) := by
      simp only [P₁, mul_div_cancel₀ _ hc]
      exact hr₁ _
    dsimp only
    rw [e₁, mul_div_cancel₀ _ hd, e₂, mul_div_cancel_left₀ _ hc, mul_div_cancel₀ _ two_ne_zero]
  · have hP₂ : ∀ z : ℂ, ‖z / δ‖ ≤ 1 → (δ : ℂ) * P₂ z = z + z ^ 2 * (1 - z)⁻¹ := by
      intro z hz
      simp only [P₂, germShift, hχ1 _ hz, ← hδ_def, Complex.ofReal_one, one_mul,
        mul_div_cancel₀ _ hd]
      field_simp
    have hcont : ContinuousAt (fun z : ℂ => c * (z + z ^ 2 * (1 - z)⁻¹)) 0 :=
      continuousAt_const.mul (continuousAt_id.add ((continuousAt_id.pow 2).mul
        ((continuousAt_const.sub continuousAt_id).inv₀ (by simp))))
    have hcont₂ : ContinuousAt (fun z : ℂ => z / (δ : ℂ)) 0 := continuousAt_id.div_const _
    have h₀ : ∀ f : ℂ → ℂ, ContinuousAt f 0 → f 0 = 0 → ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ 1 :=
      fun f hf hf0 => hf.norm.preimage_mem_nhds (Iic_mem_nhds (by simp [hf0]))
    filter_upwards [h₀ _ hcont₂ (zero_div _), h₀ _ hcont (by simp),
      eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with z hz hz' hz1
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
    simp only [P₁]
    rw [hP₂ z hz, hχ1 _ hz', mul_one, hc_def]
    have hc' : (δ₁ : ℂ) ≠ 0 := hc
    push_cast
    field_simp
    ring
  · have hw2 : 2 / δ₁ + 2 * δ + 1 ≤ ‖w / 2‖ := by
      rw [norm_div, Complex.norm_two, le_div_iff₀ two_pos]
      linarith
    have h1 : 2 ≤ ‖c * (w / 2)‖ := by
      rw [norm_mul, hc_def, Complex.norm_real, Real.norm_of_nonneg hδ₁.le]
      have h := mul_le_mul_of_nonneg_left hw2 hδ₁.le
      have h' : δ₁ * (2 / δ₁) = 2 := mul_div_cancel₀ _ hδ₁.ne'
      nlinarith
    have h2 : 2 ≤ ‖w / 2 / (δ : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, le_div_iff₀ hδ]
      have : (0 : ℝ) < 2 / δ₁ := by positivity
      linarith
    have e₁ : K₁ (c * (w / 2)) = c * (w / 2) := by
      simpa [hχz _ h1] using hl₁ (c * (w / 2))
    have e₂ : K₂ (w / 2 / δ) = w / 2 / δ := by
      simpa [germShift, hχz _ h2] using hl₂ (w / 2 / δ)
    dsimp only
    rw [e₁, mul_div_cancel_left₀ _ hc, e₂, mul_div_cancel₀ _ hd]

end Manifold3.TorusKnotSum
