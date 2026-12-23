import Canon.Lemmas.StateIntegral.BetaIntegrand

/-!
# Values on the real line and the product formula of Faddeev's quantum dilogarithm

On the real line Faddeev's function is continuous of absolute value one. The product of its
translates by `ib(2k + 1 - p)/(2p)`, `k < p`, is the function of parameter `b / √p` at `√p z`.

## Main results

* `StateIntegral.norm_faddeevPhi_real`
* `StateIntegral.prod_faddeevPhi_shift`
-/

open MeasureTheory Filter Topology Complex
open scoped Real ComplexConjugate

noncomputable section

namespace StateIntegral

/-- On the real line Faddeev's function has absolute value one. -/
theorem norm_faddeevPhi_real {b : ℝ} (hb : 0 < b) (x : ℝ) : ‖faddeevPhi b x‖ = 1 := by
  have hz : |(x : ℂ).im| < (b + b⁻¹) / 2 := by
    simpa [phiHalfWidth] using phiHalfWidth_pos hb
  rw [faddeevPhi_eq hb hz, norm_exp, Real.exp_eq_one_iff]
  set g : ℂ → ℂ := phiKernel b x with hg
  set c : ℝ := π * min b b⁻¹ / 2
  have key : ∀ w : ℂ, conj (g w) = -g (-conj w) := fun w => by
    simp only [hg, phiKernel, map_div₀, map_mul, ← exp_conj, ← sinh_conj, conj_ofReal, conj_I,
      map_neg, map_ofNat, mul_neg, neg_mul, sinh_neg, neg_neg, neg_div, div_neg]
  have hx : ∀ t : ℝ, -conj ((t : ℂ) + c * I) = ((-t : ℝ) : ℂ) + c * I := fun t => by
    simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_neg]; ring
  have hconj : conj (∫ t : ℝ, g (t + c * I)) = -∫ t : ℝ, g (t + c * I) := by
    rw [← integral_conj]
    simp_rw [key, hx]
    rw [integral_neg, integral_neg_eq_self (fun t : ℝ => g (t + c * I)) volume]
  have h := congrArg re hconj
  rw [conj_re, neg_re] at h
  linarith

/-- Faddeev's function is continuous on the real line. -/
theorem continuous_faddeevPhi_real {b : ℝ} (hb : 0 < b) :
    Continuous fun x : ℝ => faddeevPhi b x := by
  simpa using continuous_faddeevPhi_line (ε := 0) hb (by simpa [phiHalfWidth] using phiHalfWidth_pos hb)

/-- Inverting `b` does not change Faddeev's function inside the strip. -/
theorem faddeevPhi_inv_strip {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < phiHalfWidth b) :
    faddeevPhi b⁻¹ z = faddeevPhi b z := by
  rw [faddeevPhi_eq (inv_pos.2 hb) (by rw [inv_inv, add_comm b⁻¹]; exact hz), faddeevPhi_eq hb hz]
  exact congrArg Complex.exp (congrFun (phiLog_inv b) z)

/-- The geometric sum which divides `sinh u` by `sinh (u / p)`. -/
theorem sum_exp_mul_sinh (p : ℕ) (u : ℂ) :
    (∑ k ∈ Finset.range p, exp ((2 * k + 1 - p) * u)) * sinh u = sinh (p * u) := by
  have h : ∀ k : ℕ, exp ((2 * k + 1 - p) * u) * sinh u =
      exp ((2 * (k + 1 : ℕ) - p) * u) / 2 - exp ((2 * k - p) * u) / 2 := fun k => by
    rw [sinh, mul_div_assoc', mul_sub, ← exp_add, ← exp_add, sub_div]
    push_cast
    congr 3 <;> ring
  rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => h k,
    Finset.sum_range_sub (fun k : ℕ => exp ((2 * (k : ℂ) - p) * u) / 2), sinh]
  push_cast
  ring_nf

/-- **The product formula.** The product of the translates of Faddeev's function by
`ib(2k + 1 - p)/(2p)`, `k < p`, is the function of parameter `b / √p` at `√p z`. -/
theorem prod_faddeevPhi_shift {b : ℝ} (hb : 0 < b) {p : ℕ} (hp : 0 < p) {z : ℂ}
    (hz : |z.im| + b * (p - 1) / (2 * p) < phiHalfWidth b) :
    ∏ k ∈ Finset.range p, faddeevPhi b (z + (b * (2 * k + 1 - p) / (2 * p) : ℝ) * I) =
      faddeevPhi (b / Real.sqrt p) (Real.sqrt p * z) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  set r := Real.sqrt p with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hp'
  have hrr : r * r = p := Real.mul_self_sqrt hp'.le
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hp)
  set c := π * min b b⁻¹ / (2 * p) with hc
  have hm : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
  have hc0 : 0 < c := by positivity
  have hcb : c * b ≤ π / (2 * p) := by
    rw [hc, div_mul_eq_mul_div]
    gcongr
    rw [mul_assoc]
    exact mul_le_of_le_one_right Real.pi_pos.le
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le).trans_eq (inv_mul_cancel₀ hb.ne'))
  have hcb' : c / b ≤ π / (2 * p) := by
    rw [hc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc π * min b b⁻¹ * (2 * p) ≤ π * b * (2 * p) := by gcongr; exact min_le_left _ _
      _ = π * (2 * p * b) := by ring
  have hπp : π / (2 * p) < π := div_lt_self Real.pi_pos (by
    have : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
    linarith)
  have hh : IsPhiHeight b c := ⟨hc0.ne', by rw [abs_of_pos hc0]; linarith,
    by rw [abs_of_pos hc0]; linarith⟩
  set b' := b / r with hb'
  have hb'0 : 0 < b' := div_pos hb hr0
  have hh' : IsPhiHeight b' (c / r) := by
    refine ⟨(div_pos hc0 hr0).ne', ?_, ?_⟩
    · rw [abs_of_pos (div_pos hc0 hr0), hb', div_mul_div_comm, hrr]
      exact ((div_le_self (by positivity) (Nat.one_le_cast.2 hp)).trans hcb).trans_lt hπp
    · rw [abs_of_pos (div_pos hc0 hr0), hb', div_div_div_cancel_right₀ hr0.ne']
      linarith
  have him : ∀ k ∈ Finset.range p,
      |(z + (b * (2 * k + 1 - p) / (2 * p) : ℝ) * I).im| < phiHalfWidth b := fun k hk => by
    rw [add_im, mul_I_im, ofReal_re]
    refine ((abs_add_le _ _).trans (add_le_add le_rfl ?_)).trans_lt hz
    rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos (by positivity : (0 : ℝ) < 2 * p)]
    gcongr
    have hk' : ((k : ℝ) + 1) ≤ p := by exact_mod_cast Finset.mem_range.1 hk
    rw [abs_le]; constructor <;> linarith [k.cast_nonneg (α := ℝ)]
  have hz' : |((r : ℂ) * z).im| < (b' + b'⁻¹) / 2 := by
    rw [im_ofReal_mul, abs_mul, abs_of_pos hr0]
    have : r * (phiHalfWidth b - b * (p - 1) / (2 * p)) = (b' + b'⁻¹) / 2 := by
      rw [hb', phiHalfWidth, ← hrr]; field_simp; ring
    rw [← this]
    exact mul_lt_mul_of_pos_left (by linarith) hr0
  rw [Finset.prod_congr rfl fun k hk => faddeevPhi_eq_of_height hb hh hc0 (him k hk),
    faddeevPhi_eq_of_height hb'0 hh' (div_pos hc0 hr0) hz', ← exp_sum]
  congr 1
  rw [← integral_finsetSum _ fun k hk => integrable_phiKernel hb hh (him k hk)]
  have hsum : ∀ v : ℝ, ∑ k ∈ Finset.range p, phiKernel b (z + (b * (2 * k + 1 - p) / (2 * p) : ℝ) * I)
      (((r * v : ℝ) : ℂ) + c * I) = (r : ℂ)⁻¹ * phiKernel b' (r * z) (v + (c / r : ℝ) * I) := by
    intro v
    set u : ℂ := ((r * v : ℝ) : ℂ) + c * I with hu
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
    have hv : (v : ℂ) + ((c / r : ℝ) : ℂ) * I = u / r := by
      rw [hu]; push_cast; field_simp
    rw [hv]
    have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have hrrC : (r : ℂ) * r = p := by exact_mod_cast hrr
    have hu0 : u ≠ 0 := fun h0 => hc0.ne' (by simpa [hu] using congrArg Complex.im h0)
    have hui : |u.im| = c := by simp [hu, abs_of_pos hc0]
    have hs1 : sinh ((b : ℂ) * u / p) ≠ 0 := by
      refine sinh_ne_zero_of_abs_im_lt (by simp [hu0, hbC, hpC]) ?_
      rw [div_natCast_im, im_ofReal_mul, abs_div, abs_mul, abs_of_pos hb, abs_of_pos hp', hui,
        mul_comm b]
      exact ((div_le_self (by positivity) (Nat.one_le_cast.2 hp)).trans hcb).trans_lt hπp
    have key := sum_exp_mul_sinh p ((b : ℂ) * u / p)
    rw [mul_div_cancel₀ _ hpC] at key
    have e : ∀ k : ℕ, phiKernel b (z + (b * (2 * k + 1 - p) / (2 * p) : ℝ) * I) u =
        exp (-2 * I * z * u) / (4 * sinh (b * u) * sinh (u / b) * u) *
          exp ((2 * k + 1 - p) * ((b : ℂ) * u / p)) := fun k => by
      rw [phiKernel, div_mul_eq_mul_div, ← exp_add]
      congr 2
      push_cast; field_simp
      linear_combination (-((b : ℂ) * (2 * (k : ℂ) + 1 - p))) * I_sq
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, phiKernel,
      show -2 * I * ((r : ℂ) * z) * (u / r) = -2 * I * z * u by field_simp,
      show (b' : ℂ) * (u / r) = b * u / p by
        rw [hb', ofReal_div, div_mul_div_comm, hrrC],
      show u / (r : ℂ) / (b' : ℂ) = u / b by rw [hb', ofReal_div]; field_simp]
    have hsb : sinh ((b : ℂ) * u) ≠ 0 := by
      refine sinh_ne_zero_of_abs_im_lt (mul_ne_zero hbC hu0) ?_
      rw [im_ofReal_mul, abs_mul, abs_of_pos hb, hui, mul_comm]
      exact lt_of_le_of_lt hcb hπp
    generalize exp (-2 * I * z * u) = E
    generalize sinh ((b : ℂ) * u / p) = S₁ at key hs1 ⊢
    generalize sinh ((b : ℂ) * u) = S₂ at key hsb ⊢
    generalize ∑ k ∈ Finset.range p, exp ((2 * (k : ℂ) + 1 - p) * ((b : ℂ) * u / p)) = S₃ at key ⊢
    field_simp
    linear_combination (E * (sinh (u / b))⁻¹) * key
  have hch := Measure.integral_comp_mul_left (fun t : ℝ => ∑ k ∈ Finset.range p,
    phiKernel b (z + (b * (2 * k + 1 - p) / (2 * p) : ℝ) * I) ((t : ℂ) + c * I)) r
  rw [abs_inv, abs_of_pos hr0, real_smul] at hch
  simp only [hsum, ofReal_inv] at hch
  rw [integral_const_mul] at hch
  exact (mul_left_cancel₀ (inv_ne_zero (ofReal_ne_zero.2 hr0.ne')) hch).symm

end StateIntegral
