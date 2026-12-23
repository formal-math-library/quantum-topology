import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The value of the quadratic Gauss sum

The sum of `exp (πi k² / 2a)` over `k` modulo `2a` is `√(2a) exp (πi/4)`. Two applications of
Poisson summation to the theta series near the point `2ai` give it, by comparing leading terms.
-/

noncomputable section

open Complex Filter Topology Finset

namespace Canon

/-- The family `exp (-π z n² + 2πi n x)` is summable for positive real part of `z`. -/
theorem summable_exp_neg_sq {z : ℂ} (hz : 0 < z.re) (x : ℝ) :
    Summable fun n : ℤ => cexp (-Real.pi * z * (n : ℂ) ^ 2 + 2 * Real.pi * (I * x) * n) := by
  refine Summable.of_norm_bounded (g := fun n : ℤ => Real.exp (-Real.pi * z.re * |(n : ℝ)|)) ?_
    fun n => ?_
  · have h : Summable fun n : ℕ => Real.exp (n * (-Real.pi * z.re)) :=
      Real.summable_exp_nat_mul_iff.2 (by nlinarith [Real.pi_pos])
    refine Summable.of_nat_of_neg ?_ ?_ <;>
      · refine h.congr fun n => congrArg Real.exp ?_
        simp
        ring
  · rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    simp only [add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, intCast_re, intCast_im,
      I_re, I_im, mul_im, sq, re_ofNat, im_ofNat]
    have h1 : |(n : ℝ)| ≤ (n : ℝ) * n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg Real.pi_pos.le hz.le)
    ring_nf
    ring_nf at this
    linarith

/-- As the real part of `z` grows the series `∑ exp (-π z n² + 2πi n x)` tends to its term
`n = 0`. -/
theorem tendsto_tsum_exp_neg_sq {α : Type*} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto (fun t => (z t).re) l atTop) (x : ℝ) :
    Tendsto (fun t => ∑' n : ℤ, cexp (-Real.pi * z t * (n : ℂ) ^ 2 + 2 * Real.pi * (I * x) * n))
      l (𝓝 1) := by
  have hnorm : ∀ (w : ℂ) (n : ℤ), ‖cexp (-Real.pi * w * (n : ℂ) ^ 2 + 2 * Real.pi * (I * x) * n)‖ =
      Real.exp (-Real.pi * w.re * (n : ℝ) ^ 2) := fun w n => by
    rw [Complex.norm_exp]
    simp [sq]
  rw [show (𝓝 (1 : ℂ)) = 𝓝 (∑' n : ℤ, if n = 0 then (1 : ℂ) else 0) by rw [tsum_ite_eq]]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℤ => ‖cexp (-Real.pi * 1 * (n : ℂ) ^ 2 + 2 * Real.pi * (I * x) * n)‖)
    (summable_exp_neg_sq (by simp) x).norm (fun n => ?_) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [tendsto_const_nhds]
    · rw [if_neg hn, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      refine Real.tendsto_exp_atBot.comp ?_
      have : 0 < Real.pi * (n : ℝ) ^ 2 := by positivity
      simp only [show ∀ t, -Real.pi * (z t).re * (n : ℝ) ^ 2 = (z t).re * -(Real.pi * (n : ℝ) ^ 2)
        from fun t => by ring]
      exact hz.atTop_mul_const_of_neg (by linarith)
  · filter_upwards [hz.eventually_ge_atTop 1] with t ht n
    rw [hnorm, hnorm]
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
    simp only [one_re, mul_one]
    nlinarith

/-- Poisson summation over one residue class: `∑_k exp (-π w (mk + c)²)` is `(m²w)^(-1/2)` times
`∑_k exp (-π k² / (m²w) + 2πi k c / m)`. -/
theorem tsum_exp_neg_sq_residue {w : ℂ} (hw : 0 < w.re) (m : ℕ) [NeZero m] (c : ℕ) :
    ∑' k : ℤ, cexp (-Real.pi * w * ((m : ℂ) * k + c) ^ 2) =
      1 / ((m : ℂ) ^ 2 * w) ^ (1 / 2 : ℂ) *
        ∑' k : ℤ, cexp (-Real.pi * ((m : ℂ) ^ 2 * w)⁻¹ * (k : ℂ) ^ 2 +
          2 * Real.pi * (I * ((c : ℝ) / m : ℝ)) * k) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hre : 0 < ((m : ℂ) ^ 2 * w).re := by
    rw [show ((m : ℂ) ^ 2) = (((m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have h := Complex.tsum_exp_neg_quadratic hre (-(w * m * c))
  rw [tsum_congr fun k : ℤ => show cexp (-Real.pi * w * ((m : ℂ) * k + c) ^ 2) =
      cexp (-Real.pi * w * (c : ℂ) ^ 2) *
        cexp (-Real.pi * ((m : ℂ) ^ 2 * w) * (k : ℂ) ^ 2 + 2 * Real.pi * -(w * m * c) * k) by
    rw [← Complex.exp_add]; congr 1; ring, tsum_mul_left, h, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp [I_sq]

/-- The classical value of the quadratic Gauss sum `∑ exp (πi k² / 2a)` over `k` modulo `2a`. -/
theorem sum_range_exp_sq_div (a : ℕ) (ha : 0 < a) :
    ∑ k ∈ range (2 * a), cexp (Real.pi * I * (k : ℂ) ^ 2 / (2 * a : ℕ)) =
      (Real.sqrt (2 * a) : ℂ) * cexp (Real.pi * I / 4) := by
  set m := 2 * a with hm
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  set G := ∑ k ∈ range m, cexp (Real.pi * I * (k : ℂ) ^ 2 / m) with hG
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm0
  -- the point near `m i` and the perturbation of its inverse
  let u : ℝ → ℂ := fun y => y + m * I
  let w : ℝ → ℂ := fun y => I * y / (m * u y)
  have hu : ∀ y, 0 < y → 0 < (u y).re := fun y hy => by simpa [u] using hy
  have hu0 : ∀ y, 0 < y → u y ≠ 0 := fun y hy h => by simpa [h] using hu y hy
  have hw : ∀ y, 0 < y → 0 < (w y).re := fun y hy => by
    rw [show w y = ((y / m : ℝ) : ℂ) * (I * (u y)⁻¹) by simp only [w]; push_cast; field_simp,
      re_ofReal_mul]
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, inv_im, neg_div, neg_neg]
    exact mul_pos (div_pos hy hmR) (div_pos (by simpa [u] using hmR) (normSq_pos.2 (hu0 y hy)))
  have hinv : ∀ y, 0 < y → (u y)⁻¹ = w y - I / m := fun y hy => by
    have := hu0 y hy
    simp only [w]
    field_simp
    simp [u]
    ring_nf
    simp [I_sq]
  let Φ : ℕ → ℝ → ℂ := fun c y => ∑' k : ℤ,
    cexp
      (-Real.pi * ((m : ℂ) ^ 2 * w y)⁻¹ * (k : ℂ) ^ 2 + 2 * Real.pi * (I * ((c : ℝ) / m : ℝ)) * k)
  -- Poisson summation at `u`, split by residue classes
  have key : ∀ y : ℝ, 0 < y → (∑' n : ℤ, cexp (-Real.pi * (y : ℂ)⁻¹ * (n : ℂ) ^ 2)) =
      1 / (u y) ^ (1 / 2 : ℂ) * (((y : ℂ) / ((m : ℂ) ^ 2 * w y)) ^ (1 / 2 : ℂ) *
        ∑ c ∈ range m, cexp (Real.pi * I * (c : ℂ) ^ 2 / m) * Φ c y) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    have h1 := Complex.tsum_exp_neg_mul_int_sq (a := (y : ℂ)) (by simpa using hy)
    have h2 := Complex.tsum_exp_neg_mul_int_sq (a := u y) (hu y hy)
    have heq : ∑' n : ℤ, cexp (-Real.pi * u y * (n : ℂ) ^ 2) =
        ∑' n : ℤ, cexp (-Real.pi * (y : ℂ) * (n : ℂ) ^ 2) := tsum_congr fun n => by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-(a : ℤ) * n ^ 2, by simp only [u, hm]; push_cast; ring⟩
    rw [heq, h1] at h2
    have hcls : ∑' n : ℤ, cexp (-Real.pi / u y * (n : ℂ) ^ 2) =
        ∑ c ∈ range m, cexp (Real.pi * I * (c : ℂ) ^ 2 / m) *
          (1 / ((m : ℂ) ^ 2 * w y) ^ (1 / 2 : ℂ) * Φ c y) := by
      have hterm : ∀ (c : ℕ) (k : ℤ),
          cexp (-Real.pi / u y * (((k * m + c : ℤ)) : ℂ) ^ 2) =
            cexp (Real.pi * I * (c : ℂ) ^ 2 / m) *
              cexp (-Real.pi * w y * ((m : ℂ) * k + c) ^ 2) := by
        intro c k
        rw [div_eq_mul_inv, hinv y hy, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨(a : ℤ) * k ^ 2 + k * c, ?_⟩
        have hma : (m : ℂ) = 2 * (a : ℂ) := by simp [hm]
        push_cast
        field_simp
        rw [hma]
        ring
      have hsum : Summable fun n : ℤ => cexp (-Real.pi / u y * (n : ℂ) ^ 2) := by
        have hre : 0 < ((u y)⁻¹).re := by
          rw [inv_re]; exact div_pos (hu y hy) (normSq_pos.2 (hu0 y hy))
        simpa [div_eq_mul_inv] using summable_exp_neg_sq hre 0
      rw [← (Int.divModEquiv m).symm.tsum_eq]
      have hs := (Int.divModEquiv m).symm.summable_iff.2 hsum
      rw [← (Equiv.prodComm (Fin m) ℤ).tsum_eq]
      refine (Summable.tsum_prod ((Equiv.prodComm (Fin m) ℤ).summable_iff.2 hs)).trans ?_
      rw [tsum_fintype, Finset.sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show Φ c y = _ from rfl, ← tsum_exp_neg_sq_residue (hw y hy) m c, ← tsum_mul_left]
      exact tsum_congr fun k => hterm c k
    have hsqrt : (y : ℂ) ^ (1 / 2 : ℂ) / ((m : ℂ) ^ 2 * w y) ^ (1 / 2 : ℂ) =
        ((y : ℂ) / ((m : ℂ) ^ 2 * w y)) ^ (1 / 2 : ℂ) := by
      have hz : 0 < ((m : ℂ) ^ 2 * w y).re := by
        rw [show ((m : ℂ) ^ 2) = (((m : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
        exact mul_pos (pow_pos hmR 2) (hw y hy)
      have hz0 : (m : ℂ) ^ 2 * w y ≠ 0 := fun h => by simp [h] at hz
      have harg : ((m : ℂ) ^ 2 * w y).arg ≠ Real.pi := by
        rw [ne_eq, arg_eq_pi_iff]; exact fun h => absurd h.1 (by linarith)
      rw [div_eq_mul_inv, ← inv_cpow _ _ harg, div_eq_mul_inv (y : ℂ),
        cpow_def_of_ne_zero (mul_ne_zero hy0 (inv_ne_zero hz0)),
        log_ofReal_mul hy (inv_ne_zero hz0), add_mul, Complex.exp_add,
        cpow_def_of_ne_zero hy0, cpow_def_of_ne_zero (inv_ne_zero hz0), ← ofReal_log hy.le]
    rw [hcls] at h2
    have hy2 : (y : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hy0]
    calc ∑' n : ℤ, cexp (-Real.pi * (y : ℂ)⁻¹ * (n : ℂ) ^ 2)
        = (y : ℂ) ^ (1 / 2 : ℂ) *
            (1 / (y : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, cexp (-Real.pi / (y : ℂ) * (n : ℂ) ^ 2)) := by
          rw [← mul_assoc, mul_one_div_cancel hy2, one_mul]
          exact tsum_congr fun n => by rw [div_eq_mul_inv]
      _ = _ := by
          rw [h2, ← hsqrt, mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
  -- the limit
  have hpos : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlhs : Tendsto (fun y : ℝ => ∑' n : ℤ, cexp (-Real.pi * (y : ℂ)⁻¹ * (n : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 1) := by
    have h : Tendsto (fun y : ℝ => ((y : ℂ)⁻¹).re) (𝓝[>] 0) atTop := by
      simpa [← ofReal_inv] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    simpa using tendsto_tsum_exp_neg_sq h 0
  have hcont : Continuous u := by fun_prop
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 ((m : ℂ) * I)) := by
    have : Tendsto u (𝓝 0) (𝓝 (u 0)) := hcont.tendsto 0
    simpa [u] using this.mono_left nhdsWithin_le_nhds
  have hq : ∀ y : ℝ, 0 < y → (y : ℂ) / ((m : ℂ) ^ 2 * w y) = u y / (m * I) := fun y hy => by
    have := hu0 y hy
    have : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    simp only [w]
    field_simp
  have hsqrt_lim : Tendsto (fun y : ℝ => ((y : ℂ) / ((m : ℂ) ^ 2 * w y)) ^ (1 / 2 : ℂ))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun y => u y / (m * I)) (𝓝[>] 0) (𝓝 1) := by
      simpa [mul_ne_zero hmC I_ne_zero] using hu_lim.div_const ((m : ℂ) * I)
    have h2 := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) one_mem_slitPlane).tendsto.comp h1
    rw [one_cpow] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [hq y hy]
  have hΦ : ∀ c, Tendsto (Φ c) (𝓝[>] 0) (𝓝 1) := fun c => by
    refine tendsto_tsum_exp_neg_sq ?_ _
    have hev : (fun y : ℝ => (((m : ℂ) ^ 2 * w y)⁻¹).re) =ᶠ[𝓝[>] 0] fun y => y⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
      have : ((m : ℂ) ^ 2 * w y)⁻¹ = ((y : ℂ) / ((m : ℂ) ^ 2 * w y)) * ((y⁻¹ : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [this, hq y hy, mul_comm, re_ofReal_mul, div_re]
      simp [u, normSq_apply]
      field_simp
    exact tendsto_inv_nhdsGT_zero.congr' hev.symm
  have hu_cpow : Tendsto (fun y => 1 / (u y) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / ((m : ℂ) * I) ^ (1 / 2 : ℂ))) := by
    refine tendsto_const_nhds.div ?_ (by simp [cpow_eq_zero_iff, hmC])
    refine (continuousAt_cpow_const (b := (1 / 2 : ℂ)) ?_).tendsto.comp hu_lim
    simp [mem_slitPlane_iff, hm0]
  have hrhs := hu_cpow.mul (hsqrt_lim.mul (tendsto_finsetSum (range m) fun c _ =>
    (hΦ c).const_mul (cexp (Real.pi * I * (c : ℂ) ^ 2 / m))))
  have hlim := tendsto_nhds_unique (hlhs.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y hy using key y hy)) hrhs
  simp only [one_mul, mul_one, ← hG] at hlim
  have hval : ((m : ℂ) * I) ^ (1 / 2 : ℂ) = (Real.sqrt m : ℂ) * cexp (Real.pi * I / 4) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero hmC I_ne_zero), show (m : ℂ) = ((m : ℝ) : ℂ) by simp,
      log_ofReal_mul hmR I_ne_zero, log_I, add_mul, Complex.exp_add,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hmR, ofReal_exp]
    push_cast
    ring_nf
  rw [show (2 * (a : ℝ)) = ((m : ℕ) : ℝ) by simp [hm], ← hval]
  have hne : ((m : ℂ) * I) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hmC]
  field_simp at hlim
  exact hlim.symm

end Canon

end
