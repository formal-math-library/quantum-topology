/-
The radial vortex as a map from the plane to the disc.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDeficit
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexFactors

/-!
# The length of a radial vortex

The length `r exp (g r)` of a radial vortex of degree one is a strictly increasing function of the
radius. So the vortex `exp (g |q|) q` determines `q`, and small changes of it are small changes
of `q` where `q` is bounded.

## Main results

* `SeibergWitten.VortexSurface.one_add_sq_mul_slope_pos`: the length is strictly increasing.
* `SeibergWitten.VortexSurface.exists_norm_sub_le_of_radial`: the inverse of the vortex.
-/

open SeibergWitten.VortexLine Set
open scoped RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {κ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hκ : 0 < κ)
include hg

private theorem continuous_sq_mul_slope : Continuous fun r : ℝ => r ^ 2 * slope g r := by
  have h1 : (fun r : ℝ => r ^ 2 * slope g r) = fun r => r * deriv (fun s : ℝ => g s) r := by
    funext r
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · rw [slope]
      field_simp
  rw [h1]
  exact continuous_id.mul
    ((hg.contDiff.comp Complex.ofRealCLM.contDiff).continuous_deriv (by simp))

private theorem continuous_exp_profile : Continuous fun r : ℝ => Real.exp (g r) :=
  (hg.contDiff.continuous.comp Complex.continuous_ofReal).rexp

include hκ

/-- Where the length of a vortex is one, it is still increasing. -/
private theorem massFactor_add_pos {r : ℝ} (hr : 0 < r) :
    0 < massFactor g r + (1 + r ^ 2 * slope g r) := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  have hC0 := hC.nonneg
  set F : ℝ → ℝ := fun s => Real.exp ((κ * r + 2 * C) * s) *
    (massFactor g s + (1 + s ^ 2 * slope g s)) with hF
  have h1 (s : ℝ) (hs : 0 < s) : HasDerivAt F (Real.exp ((κ * r + 2 * C) * s) *
      ((κ * r + 2 * C) * (massFactor g s + (1 + s ^ 2 * slope g s)) -
        2 * s * Real.exp (g s) * moveFactor g s - κ * s * massFactor g s)) s := by
    have h2 := (hasDerivAt_sq_mul_slope hg hs).fun_neg
    simp only [neg_neg] at h2
    refine ((((hasDerivAt_id s).const_mul (κ * r + 2 * C)).exp).mul ((hasDerivAt_massFactor hg
      hs).add (h2.const_add 1))).congr_deriv ?_
    simp only [massFactor, id, Pi.add_apply]
    ring
  have h2 : MonotoneOn F (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
    · have h3 := continuous_sq_mul_slope hg
      have h4 := continuous_exp_profile hg
      simp only [hF, massFactor]
      fun_prop
    · rw [interior_Icc]
      exact fun s hs => (h1 s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(h1 s hs.1).deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have h3 := hC.one_sub_nonneg s hs.1.le
      have h4 := (sq_mul_slope_mem hg hκ hC hs.1.le).1
      have h5 : s * Real.exp (g s) ≤ 1 := (sq_le_one_iff₀ (mul_nonneg hs.1.le
        (Real.exp_pos _).le)).1 (sub_nonneg.1 h3)
      have h6 : s * Real.exp (g s) * moveFactor g s ≤ C * (1 + s ^ 2 * slope g s) := by
        rw [moveFactor, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact (mul_le_of_le_one_left (Real.exp_pos _).le h5).trans (hC.exp_le hs.1.le)
      have h7 : κ * s * massFactor g s ≤ κ * r * massFactor g s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le hκ.le) h3
      have h8 : 0 ≤ κ * r * (1 + s ^ 2 * slope g s) :=
        mul_nonneg (mul_pos hκ hr).le (by linarith)
      have h9 : 0 ≤ C * massFactor g s := mul_nonneg hC0 h3
      linarith
  have h3 := h2 ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hr.le
  simp only [hF, massFactor, mul_zero, Real.exp_zero, zero_mul, one_mul] at h3
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ h3) (Real.exp_pos _).le
  norm_num

/-- The length of a radial vortex is strictly increasing. -/
theorem one_add_sq_mul_slope_pos {r : ℝ} (hr : 0 ≤ r) : 0 < 1 + r ^ 2 * slope g r := by
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have h0 {s : ℝ} (hs : 0 ≤ s) := (sq_mul_slope_mem hg hκ hC hs).1
  refine (by linarith [h0 hr.le] : 0 ≤ 1 + r ^ 2 * slope g r).lt_of_ne fun h => ?_
  have h1 : IsLocalMax (fun s => -(s ^ 2 * slope g s)) r := by
    filter_upwards [lt_mem_nhds hr] with s hs
    linarith [h0 hs.le]
  have h2 := h1.hasDerivAt_eq_zero (hasDerivAt_sq_mul_slope hg hr)
  have h3 := massFactor_add_pos hg hκ hr
  rw [← h, add_zero, massFactor] at h3
  exact (mul_pos (mul_pos hκ hr) h3).ne' h2

/-- **The inverse of a radial vortex** is Lipschitz on bounded sets. -/
theorem exists_norm_sub_le_of_radial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ q q' : E, ‖q‖ ≤ R →
      ‖Real.exp (g ‖q‖) • q - Real.exp (g ‖q'‖) • q'‖ ≤ ε →
        ‖q - q'‖ ≤ C * ‖Real.exp (g ‖q‖) • q - Real.exp (g ‖q'‖) • q'‖ := by
  obtain ⟨D, δ, hD⟩ := hg.exists_radialBounds hκ
  have h1 : Continuous fun r : ℝ => Real.exp (g r) * (1 + r ^ 2 * slope g r) :=
    (continuous_exp_profile hg).mul ((continuous_sq_mul_slope hg).const_add 1)
  set s : ℝ → ℝ := fun r => r * Real.exp (g r) with hs
  have h2 (r : ℝ) (hr : 0 < r) : HasDerivAt s (Real.exp (g r) * (1 + r ^ 2 * slope g r)) r := by
    refine ((hasDerivAt_id r).mul (hasDerivAt_profile hg hr).exp).congr_deriv ?_
    simp only [id]
    ring
  have h3 : ContinuousOn s (Ici 0) := (continuous_id.mul (continuous_exp_profile hg)).continuousOn
  have hmono : MonotoneOn s (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h3 ?_ ?_
    · rw [interior_Ici]
      exact fun r hr => (h2 r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(h2 r hr).deriv]
      exact (mul_pos (Real.exp_pos _) (one_add_sq_mul_slope_pos hg hκ (le_of_lt hr))).le
  obtain ⟨r₀, hr₀, h4⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by positivity :
    (0 : ℝ) ≤ |R| + 1)) h1.continuousOn
  set c := Real.exp (g r₀) * (1 + r₀ ^ 2 * slope g r₀)
  have hc : 0 < c := mul_pos (Real.exp_pos _) (one_add_sq_mul_slope_pos hg hκ hr₀.1)
  have h5 (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ |R| + 1) : c * (b - a) ≤ s b - s a := by
    refine (convex_Icc 0 (|R| + 1)).mul_sub_le_image_sub_of_le_deriv
      (h3.mono Icc_subset_Ici_self) ?_ ?_ a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩ hab
    · rw [interior_Icc]
      exact fun r hr => (h2 r hr.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(h2 r hr.1).deriv]
      exact h4 (Ioo_subset_Icc_self hr)
  refine ⟨c⁻¹, c / 2, inv_pos.2 hc, half_pos hc, fun q q' hq h => ?_⟩
  have hR := hq.trans (le_abs_self R)
  have hsq (x : E) : ‖Real.exp (g ‖x‖) • x‖ = s ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have h6 := abs_norm_sub_norm_le (Real.exp (g ‖q‖) • q) (Real.exp (g ‖q'‖) • q')
  rw [hsq, hsq] at h6
  have hq' : ‖q'‖ ≤ |R| + 1 := by
    by_contra! h7
    have h8 := hmono (add_nonneg (abs_nonneg R) zero_le_one) (norm_nonneg q') h7.le
    have h9 := h5 ‖q‖ (|R| + 1) (norm_nonneg q) (by linarith) le_rfl
    nlinarith [neg_abs_le (s ‖q‖ - s ‖q'‖)]
  have h7 : c * |‖q‖ - ‖q'‖| ≤ |s ‖q‖ - s ‖q'‖| := by
    rcases le_total ‖q‖ ‖q'‖ with h8 | h8
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h8), abs_sub_comm]
      exact (h5 _ _ (norm_nonneg q) h8 hq').trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 h8)]
      exact (h5 _ _ (norm_nonneg q') h8 (by linarith)).trans (le_abs_self _)
  have h8 (x : E) (hx : ‖x‖ ≤ |R| + 1) : c ≤ Real.exp (g ‖x‖) :=
    (h4 ⟨norm_nonneg x, hx⟩).trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (by linarith [(sq_mul_slope_mem hg hκ hD (norm_nonneg x)).2]))
  have h9 := mul_le_mul (h8 q (by linarith)) (h8 q' hq') hc.le (Real.exp_pos _).le
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h10 := pow_le_pow_left₀ (by positivity) h7 2
  have h11 := mul_nonneg (sub_nonneg.2 h9) (sub_nonneg.2 (real_inner_le_norm q q'))
  rw [mul_pow, sq_abs, sq_abs] at h10
  rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, hsq, hsq, real_inner_smul_left,
    real_inner_smul_right]
  simp only [hs] at h10 ⊢
  linarith

end SeibergWitten.VortexSurface
