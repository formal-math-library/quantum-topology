/-
Bounds for the field near a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The field near a flat ray

The field near a flat ray is smooth with bounded derivatives, and its length is nearly the distance
from the ray.

## Main results

* `SeibergWitten.FlatRay.IsFlatProfile.norm_iteratedFDeriv_le`: the derivatives of the field.
* `SeibergWitten.FlatRay.IsFlatProfile.le_rayLength`,
  `SeibergWitten.FlatRay.IsFlatProfile.rayLength_le`: the length of the field.
-/

open Complex Metric
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {L : ℝ} {k : ℝ → ℝ} {p : ℂ × ℂ}

theorem contDiff_rayFst (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (rayFst k) :=
  hk.comp (imCLM.contDiff.comp contDiff_fst)

theorem contDiff_raySnd (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (raySnd k) := by
  have h1 : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk).2
  exact contDiff_const.mul ((conjCLE.contDiff.comp contDiff_snd).sub (ofRealCLM.contDiff.comp
    ((h1.comp (imCLM.contDiff.comp contDiff_fst)).mul (reCLM.contDiff.comp contDiff_snd))))

theorem continuous_rayLength (hk : ContDiff ℝ ∞ k) : Continuous (rayLength k) :=
  (((contDiff_rayFst hk).continuous.pow 2).add (continuous_const.mul
    ((contDiff_raySnd hk).continuous.norm.pow 2))).sqrt

/-- The derivatives of a linear function. -/
private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →L[ℝ] F) (hl : ‖l‖ ≤ 1) {x : E}
    (hx : ‖l x‖ ≤ 2) (n : ℕ) : ‖iteratedFDeriv ℝ n l x‖ ≤ 2 := by
  match n with
  | 0 => rwa [norm_iteratedFDeriv_zero]
  | 1 =>
    rw [norm_iteratedFDeriv_one, l.fderiv]
    linarith
  | n + 2 =>
    have h1 : fderiv ℝ l = fun _ => l := funext fun _ => l.fderiv
    rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_succ_const]
    simp

/-- The derivatives of a function of the coordinate along the ray. -/
private theorem norm_iteratedFDeriv_comp_im_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (p : ℂ × ℂ) :
    ‖iteratedFDeriv ℝ n (fun q : ℂ × ℂ => f q.1.im) p‖ ≤ |iteratedDeriv n f p.1.im| := by
  let l : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hl : ‖l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (abs_im_le_norm x.1).trans (norm_fst_le x)
  have h1 := l.iteratedFDeriv_comp_right hf p (i := n) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ n (f ∘ l) p‖ ≤ _
  rw [h1, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hl

namespace IsFlatProfile

variable (h : IsFlatProfile (1 / 100) L k) (h1 : ‖p.1‖ < L)
include h h1

/-- **The derivatives of the field** near a ray are bounded. -/
theorem norm_iteratedFDeriv_le (h2 : ‖p.2‖ < 2) {n : ℕ} (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (rayFst k) p‖ ≤ 10 ∧ ‖iteratedFDeriv ℝ n (raySnd k) p‖ ≤ 10 := by
  have h3 := (abs_im_le_norm p.1).trans_lt h1
  refine ⟨(norm_iteratedFDeriv_comp_im_le h.contDiff n p).trans
    ((h.abs_iteratedDeriv_le _ h3 n (by lia)).trans (by norm_num)), ?_⟩
  have hk : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 h.contDiff).2
  let l : ℂ × ℂ →L[ℝ] ℂ := -(I / 2) • (conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let l' : ℂ × ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let g (q : ℂ × ℂ) : ℝ := deriv k q.1.im * l' q
  have hg : ContDiff ℝ ∞ g := (hk.comp (imCLM.contDiff.comp contDiff_fst)).mul l'.contDiff
  have h4 : raySnd k = l + ((I / 2) • ofRealCLM) ∘ g := by
    funext q
    simp [raySnd, l, l', g]
    ring
  have hl' : ‖l'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (abs_re_le_norm x.2).trans (norm_snd_le x)
  have hl : ‖l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    have h5 : ‖l x‖ = 1 / 2 * ‖x.2‖ := by simp [l]
    rw [h5]
    linarith [norm_snd_le x, norm_nonneg x.2]
  have h5 : ‖iteratedFDeriv ℝ n l p‖ ≤ 2 := norm_iteratedFDeriv_clm_le l hl
    ((by simp [l] : ‖l p‖ = 1 / 2 * ‖p.2‖).trans_le (by linarith [norm_nonneg p.2])) n
  have h6 : ‖(I / 2) • ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => by
      have h6 : ‖((I / 2) • ofRealCLM) x‖ = 1 / 2 * ‖x‖ := by simp
      rw [h6]
      linarith [norm_nonneg x]
  have h7 : ‖iteratedFDeriv ℝ n g p‖ ≤ 8 := by
    refine (norm_iteratedFDeriv_mul_le (hk.comp (imCLM.contDiff.comp contDiff_fst)) l'.contDiff p
      (by exact_mod_cast le_top)).trans ?_
    have h8 (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q : ℂ × ℂ => deriv k q.1.im) p‖ *
          ‖iteratedFDeriv ℝ (n - i) l' p‖ ≤ n.choose i * (1 / 100 * 2) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul
        ((norm_iteratedFDeriv_comp_im_le hk i p).trans ?_) (norm_iteratedFDeriv_clm_le l' hl'
          ((abs_re_le_norm p.2).trans h2.le) _) (norm_nonneg _) (by norm_num)) (Nat.cast_nonneg _)
      rw [← iteratedDeriv_succ']
      exact h.abs_iteratedDeriv_le _ h3 _ (by have := Finset.mem_range.1 hi; lia)
    refine (Finset.sum_le_sum h8).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h9 : ((2 ^ n : ℕ) : ℝ) ≤ 2 ^ 3 := by exact_mod_cast Nat.pow_le_pow_right two_pos hn
    linarith
  rw [h4, iteratedFDeriv_add_apply l.contDiff.contDiffAt
    ((((I / 2) • ofRealCLM).contDiff.comp hg).of_le (by exact_mod_cast le_top)).contDiffAt]
  have h8 := ((I / 2) • ofRealCLM).norm_iteratedFDeriv_comp_left (n := n) (hg.contDiffAt (x := p))
    (by exact_mod_cast le_top)
  refine (norm_add_le_of_le h5 (h8.trans (mul_le_mul h6 h7 (norm_nonneg _) zero_le_one))).trans ?_
  norm_num

private theorem abs_deriv_mul_le : |deriv k p.1.im * p.2.re| ≤ 1 / 100 * ‖p.2‖ := by
  have h2 := h.abs_iteratedDeriv_le _ ((abs_im_le_norm p.1).trans_lt h1) 1 (by norm_num)
  rw [iteratedDeriv_one] at h2
  rw [abs_mul]
  exact mul_le_mul h2 (abs_re_le_norm p.2) (abs_nonneg _) (by norm_num)

/-- The component of the field across the first factor is nearly half the distance from the ray. -/
theorem norm_raySnd_bounds :
    99 / 200 * ‖p.2‖ ≤ ‖raySnd k p‖ ∧ ‖raySnd k p‖ ≤ 101 / 200 * ‖p.2‖ := by
  have h2 := h.abs_deriv_mul_le h1
  have h3 : ‖raySnd k p‖ = 1 / 2 * ‖conj p.2 - (deriv k p.1.im * p.2.re : ℝ)‖ := by
    rw [raySnd, norm_mul]
    simp
  have h4 := norm_sub_le (conj p.2) (deriv k p.1.im * p.2.re : ℝ)
  have h5 := norm_sub_norm_le (conj p.2) (deriv k p.1.im * p.2.re : ℝ)
  rw [norm_conj, norm_real, Real.norm_eq_abs] at h4 h5
  rw [h3]
  constructor <;> linarith

theorem le_rayLength : 99 / 100 * ‖p.2‖ ≤ rayLength k p := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [(h.norm_raySnd_bounds h1).1, norm_nonneg p.2, sq_nonneg (rayFst k p)]

theorem rayLength_le : rayLength k p ≤ 1 / 100 + 101 / 100 * ‖p.2‖ := by
  have h2 := (h.norm_raySnd_bounds h1).2
  have h3 := h.abs_iteratedDeriv_le _ ((abs_im_le_norm p.1).trans_lt h1) 0 (by norm_num)
  rw [iteratedDeriv_zero] at h3
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h4 : rayFst k p ^ 2 ≤ (1 / 100) ^ 2 := sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [norm_nonneg p.2]

end IsFlatProfile

end SeibergWitten.FlatRay
