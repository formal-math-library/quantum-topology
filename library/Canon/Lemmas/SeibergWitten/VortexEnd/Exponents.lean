/-
The sizes of the sheets of a curve near an end.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic
import Mathlib.Analysis.Complex.Periodic

/-!
# The exponents of sheets

A sheet of a holomorphic curve near an end at an elliptic orbit is zero or of the size
`exp (-(μ s))` at the height `s`, with a positive exponent `μ`.

## Main results

* `SeibergWitten.VortexEnd.exists_tendsto_exp_mul`: the leading term of a sheet.
* `SeibergWitten.VortexEnd.IsSheets.exists_exponent`: the exponent of a sheet.
-/

open Complex Filter Function.Periodic Topology
open scoped Real

namespace SeibergWitten.VortexEnd

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The sheets after several periods. -/
theorem apply_add_nat {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i b, S < b.re → a i (b + τ * I) = exp (-(φ * I)) * a (σ i) b) (q : ℕ) (i : Fin m) :
    ∀ b : ℂ, S < b.re → a i (b + q * τ * I) = exp (-(q * φ * I)) * a ((σ ^ q) i) b := by
  induction q with
  | zero => simp
  | succ q ih =>
    intro b hb
    have h1 : (b + (q + 1 : ℕ) * τ * I : ℂ) = b + τ * I + q * τ * I := by
      push_cast
      ring
    rw [h1, ih _ (by simpa using hb), hσ _ _ hb, ← mul_assoc, ← exp_add, pow_succ',
      Equiv.Perm.mul_apply]
    congr 2
    push_cast
    ring

/-- Each sheet closes up after several periods. -/
theorem IsSheets.exists_apply_add_nat (ha : IsSheets τ φ S a) (i : Fin m) :
    ∃ q : ℕ, 0 < q ∧ ∀ b : ℂ, S < b.re → a i (b + q * τ * I) = exp (-(q * φ * I)) * a i b := by
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  refine ⟨orderOf σ, orderOf_pos σ, fun b hb => ?_⟩
  rw [apply_add_nat hσ _ _ _ hb, pow_orderOf_eq_one, Equiv.Perm.one_apply]

/-- **The leading term of a sheet** that closes up after `q` periods. -/
theorem exists_tendsto_exp_mul (hτ : 0 < τ) {q : ℕ} (hq : 0 < q) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {b | S < b.re})
    (hfq : ∀ b : ℂ, S < b.re → f (b + q * τ * I) = exp (-(q * φ * I)) * f b)
    (h0 : Tendsto f (comap re atTop) (𝓝 0)) :
    (∀ b : ℂ, S < b.re → f b = 0) ∨ ∃ (μ : ℝ) (p : ℤ) (c : ℂ), 0 < μ ∧ c ≠ 0 ∧
      q * (μ * τ - φ) = 2 * π * p ∧
        Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 c) := by
  have hh : 0 < q * τ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (φ / τ * (q * τ) / (2 * π))
  -- the sheet as a function of the coordinate at infinity
  set G : ℂ → ℂ := fun z => if S < z.im then
    exp (φ / τ * -(I * z)) * f (-(I * z)) * qParam (q * τ) z ^ k else 0 with hG
  have hfb (b : ℂ) (hb : S < b.re) :
      G (I * b) = exp (φ / τ * b) * f b * qParam (q * τ) (I * b) ^ k := by
    have h1 : -(I * (I * b)) = b := by rw [← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
    simp only [hG, h1]
    exact if_pos (by simpa using hb)
  have hper : Function.Periodic G (q * τ : ℝ) := by
    intro z
    have h1 : (z + (q * τ : ℝ)).im = z.im := by simp
    simp only [hG, h1]
    split_ifs with h2
    · have h3 := hfq (-(I * (z + (q * τ : ℝ)))) (by simpa using h2)
      have h4 : (-(I * (z + (q * τ : ℝ))) + q * τ * I : ℂ) = -(I * z) := by
        push_cast
        ring
      rw [h4] at h3
      have h5 : qParam (q * τ) (z + (q * τ : ℝ)) = qParam (q * τ) z := by
        rw [qParam, qParam, ← exp_periodic (2 * π * I * z / _)]
        congr 1
        have h5 : (q * τ : ℂ) ≠ 0 := mod_cast hh.ne'
        push_cast
        rw [mul_add, add_div, mul_div_cancel_right₀ _ h5]
      rw [h3, h5, ← mul_assoc, ← exp_add]
      congr 3
      have : (τ : ℂ) ≠ 0 := mod_cast hτ.ne'
      push_cast
      field_simp
      ring
    · rfl
  have hdiff : ∀ᶠ z in comap im atTop, DifferentiableAt ℂ G z := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop S)] with z hz
    have h1 : DifferentiableAt ℂ f (-(I * z)) :=
      hf.differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hz))
    have h2 : DifferentiableAt ℂ (fun z => f (-(I * z))) z :=
      h1.comp z (by fun_prop)
    have h3 : DifferentiableAt ℂ (fun z => exp (φ / τ * -(I * z)) * f (-(I * z)) *
        qParam (q * τ) z ^ k) z :=
      (DifferentiableAt.mul (by fun_prop) h2).mul ((differentiable_qParam z).pow k)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
    exact if_pos hw
  have hbound : BoundedAtFilter (comap im atTop) G := by
    have h1 : Tendsto (fun z : ℂ => -(I * z)) (comap im atTop) (comap re atTop) := by
      rw [tendsto_comap_iff]
      exact tendsto_comap.congr fun z => by simp
    have h2 : ∀ᶠ z in comap im atTop, ‖f (-(I * z))‖ ≤ 1 :=
      (h0.comp h1).norm.eventually_le_const (by simp)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [h2, preimage_mem_comap (Ioi_mem_atTop S),
      preimage_mem_comap (Ioi_mem_atTop 0)] with z h3 h4 h5
    have h6 : G z = _ := if_pos h4
    have h7 : (φ / τ * -(I * z) : ℂ).re = φ / τ * z.im := by
      rw [← ofReal_div, re_ofReal_mul]
      simp
    rw [h6, norm_mul, norm_mul, norm_pow, norm_qParam, norm_exp, h7, ← Real.exp_nat_mul,
      mul_right_comm, ← Real.exp_add]
    have h8 : φ / τ * z.im + k * (-2 * π * z.im / (q * τ)) ≤ 0 := by
      rw [div_le_iff₀ (by positivity)] at hk
      have h9 : φ / τ * z.im + k * (-2 * π * z.im / (q * τ)) =
        (φ / τ * (q * τ) - k * (2 * π)) * (z.im / (q * τ)) := by
        field_simp
        ring
      rw [h9]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (le_of_lt h5) hh.le)
    have h10 := Real.exp_le_one_iff.2 h8
    simpa using mul_le_one₀ h10 (norm_nonneg _) h3
  have hF : AnalyticAt ℂ (cuspFunction (q * τ) G) 0 := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have h1 := eventually_differentiableAt_cuspFunction_nhds_ne_zero hh hper hdiff
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with w hw
    rcases eq_or_ne w 0 with rfl | h2
    · exact differentiableAt_cuspFunction_zero hh hper hdiff hbound
    · exact hw h2
  have hlim : Tendsto (fun b : ℂ => qParam (q * τ) (I * b)) (comap re atTop) (𝓝 0) := by
    refine (tendsto_nhdsWithin_iff.1 (qParam_tendsto hh)).1.comp ?_
    rw [tendsto_comap_iff]
    exact tendsto_comap.congr fun b => by simp
  by_cases hz : ∀ᶠ w in 𝓝 0, cuspFunction (q * τ) G w = 0
  · left
    have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
    have h1 : ∀ᶠ b in comap re atTop, f b = 0 := by
      filter_upwards [hlim.eventually hz, preimage_mem_comap (Ioi_mem_atTop S)] with b h2 h3
      rw [eq_cuspFunction hh.ne' hper, hfb b h3] at h2
      simpa [qParam_ne_zero, exp_ne_zero] using h2
    obtain ⟨S', hS'⟩ := eventually_atTop.1 (eventually_comap.1 h1)
    have h1 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (hf.analyticOnNhd ho)
      (convex_halfSpace_re_gt S).isPreconnected (z₀ := (max S S' + 1 : ℝ))
      (show S < _ by simpa using (le_max_left S S').trans_lt (lt_add_one _)) (by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
          (show max S S' < ((max S S' + 1 : ℝ) : ℂ).re by simp)] with b hb
        exact hS' _ ((le_max_right _ _).trans hb.le) b rfl)
    exact fun b hb => h1 hb
  · right
    obtain ⟨n, g, hg, hg0, hgF⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.2 hz
    set μ : ℝ := φ / τ + 2 * π * (n - k) / (q * τ) with hμ
    have hlead : Tendsto (fun b => exp (μ * b) * f b) (comap re atTop) (𝓝 (g 0)) := by
      refine (hg.continuousAt.tendsto.comp hlim).congr' ?_
      filter_upwards [hlim.eventually hgF, preimage_mem_comap (Ioi_mem_atTop S)] with b h1 h2
      rw [eq_cuspFunction hh.ne' hper, hfb b h2, sub_zero, smul_eq_mul] at h1
      refine mul_left_cancel₀ (pow_ne_zero n (qParam_ne_zero _)) (h1.symm.trans ?_)
      rw [← mul_assoc, mul_right_comm]
      congr 1
      rw [qParam, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, hμ]
      congr 1
      have h3 : (q : ℂ) ≠ 0 := mod_cast hq.ne'
      have h4 : (τ : ℂ) ≠ 0 := mod_cast hτ.ne'
      push_cast
      field_simp
      linear_combination (2 * π * b * (k - n) : ℂ) * I_sq
    refine ⟨μ, n - k, g 0, ?_, hg0, ?_, hlead⟩
    · by_contra! h1
      have : (comap re atTop).NeBot := atTop_neBot.comap_of_surj fun x => ⟨x, ofReal_re x⟩
      refine hg0 (tendsto_nhds_unique hlead (squeeze_zero_norm' ?_ (by simpa using h0.norm)))
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop 0)] with b hb
      rw [norm_mul, norm_exp, re_ofReal_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt hb)))
    · rw [hμ]
      push_cast
      field_simp
      ring

/-- **The exponent of a sheet.** A sheet vanishes, or it is of the size `exp (-(μ s))` at the
height `s`. Since it closes up after `q` periods, the exponent is a multiple of `2π / (q τ)` up to
`φ / τ`. -/
theorem IsSheets.exists_exponent (ha : IsSheets τ φ S a) (hτ : 0 < τ) (i : Fin m) :
    (∀ b, S < b.re → a i b = 0) ∨ ∃ (μ K S' : ℝ) (p : ℤ) (q : ℕ), 0 < μ ∧ 0 < q ∧
      q * (μ * τ - φ) = 2 * π * p ∧ S ≤ S' ∧ ∀ b : ℂ, S' < b.re →
        Real.exp (-(μ * b.re)) ≤ K * ‖a i b‖ ∧ ‖a i b‖ ≤ K * Real.exp (-(μ * b.re)) := by
  obtain ⟨q, hq0, hq⟩ := ha.exists_apply_add_nat i
  refine (exists_tendsto_exp_mul hτ hq0 (ha.differentiableOn i) hq (ha.tendsto i)).imp_right ?_
  rintro ⟨μ, p, c, hμ, hc, hp, h⟩
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨S', hS'⟩ := eventually_atTop.1 (eventually_comap.1 (h.norm.eventually
    (Ioo_mem_nhds (half_lt_self hc0) (lt_two_mul_self hc0))))
  refine ⟨μ, max (2 * ‖c‖) (2 / ‖c‖), max S S', p, q, hμ, hq0, hp, le_max_left _ _,
    fun b hb => ?_⟩
  have h1 := hS' b.re ((le_max_right _ _).trans hb.le) b rfl
  have h2 := Real.exp_pos (-(μ * b.re))
  have h3 : ‖a i b‖ = Real.exp (-(μ * b.re)) * ‖exp (μ * b) * a i b‖ := by
    rw [norm_mul, norm_exp, re_ofReal_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  rw [h3]
  constructor
  · calc Real.exp (-(μ * b.re)) = 2 / ‖c‖ * (Real.exp (-(μ * b.re)) * (‖c‖ / 2)) := by field_simp
      _ ≤ _ := by
        gcongr
        · exact le_max_right _ _
        · exact h1.1.le
  · rw [mul_comm]
    gcongr
    exact h1.2.le.trans (le_max_left _ _)

end SeibergWitten.VortexEnd
