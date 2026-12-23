/-
The loop Cartan elements as series in the logarithms of the Cartan currents.
-/
import Canon.Lemmas.QuantumGroup.GTL.Expansion
import Canon.Lemmas.QuantumGroup.GTL.Loop
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogCommutator
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepWindow
import Canon.Lemmas.QuantumGroup.GTL.Tensor.XiLog

/-!
# The logarithm of the monodromy

Let `f z = exp (∑' k, z^(-k) ℓ k)` far out.  High up in the upper half plane the symmetric windows
of `f` tend to `exp (-πi ℓ 1 + ∑ n, exp (2πinu) periodCoeff ℓ n)`, so the coefficients of the
logarithm of the expansion of the monodromy are the `periodCoeff ℓ n`.  For `ξ_i(u)` this gives
`(q_i - q_i⁻¹) H_{i,n} = ∑ p, (2πi)^(p+1) n^p / p! * L (p+1)` for `n ≠ 0`, `L` the coefficients of
the logarithm of `ξ_i(u)` at infinity.

## Main results

* `QuantumGroup.GTL.tendsto_window_cexp_series`
* `QuantumGroup.GTL.logCoeff_eq_periodCoeff`
* `QuantumGroup.GTL.IsPoleBound.hasSum_loopH`
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

section Series

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {f : ℂ → R}
  {ℓ : ℕ → R} {r C ρ : ℝ}

/-- For each frequency the series of the Fourier coefficient converges. -/
theorem summable_periodTerm_smul (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) (h0 : ℓ 0 = 0)
    (n : ℕ) : Summable fun k : ℕ => periodTerm n k • ℓ k := by
  set q : ℂ := (Real.exp (-(2 * π * ρ) - 1) : ℂ)
  have hq : Real.exp (2 * π * ρ) * ‖q‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
      Real.exp_lt_one_iff]
    linarith
  have hq0 : q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  refine ((((summable_norm_fourier_series hℓ hρ h0 hq).prod_factor n).of_norm).const_smul
    (q ^ n)⁻¹).congr fun k => ?_
  rw [smul_smul, inv_mul_cancel_left₀ (pow_ne_zero n hq0)]

/-- A bound far out for the series with the linear term taken away. -/
theorem summable_inv_pow_smul {ℓ : ℕ → R} (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) {z : ℂ}
    (hz : ρ < ‖z‖) : Summable fun k : ℕ => (z ^ k)⁻¹ • ℓ k := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (div_nonneg hρ (norm_nonneg z))
    ((div_lt_one (hρ.trans_lt hz)).2 hz)).mul_left C) fun k => ?_
  rw [norm_smul, norm_inv, norm_pow, div_pow, ← mul_div_assoc, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hℓ k) (by positivity)

/-- **The windows of an exponential.**  High up the symmetric windows of `exp (∑' k, z^(-k) ℓ k)`
tend to `exp (-πi ℓ 1)` times the exponential of a Fourier series. -/
theorem tendsto_window_cexp_series (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) (h0 : ℓ 0 = 0)
    (hf : ∀ z : ℂ, r < ‖z‖ → f z = NormedSpace.exp (∑' k : ℕ, (z ^ k)⁻¹ • ℓ k)) {u : ℂ}
    (hu : 0 < u.im) (hr : r < u.im) (hρu : ρ < u.im) :
    Tendsto (fun N => window f N u) atTop
        (𝓝 (NormedSpace.exp (-((π * Complex.I) • ℓ 1)) *
          NormedSpace.exp (∑' n : ℕ, cycExp u ^ (n + 1) • periodCoeff ℓ (n + 1)))) ∧
      Summable fun n : ℕ => ‖cycExp u ^ (n + 1) • periodCoeff ℓ (n + 1)‖ := by
  classical
  set q := cycExp u with hqdef
  set ℓ' := Function.update ℓ 1 0
  have hℓ' : ∀ k, ‖ℓ' k‖ ≤ C * ρ ^ k := fun k => by
    rcases eq_or_ne k 1 with rfl | hk
    · simpa [ℓ'] using (norm_nonneg _).trans (hℓ 1)
    · simpa [ℓ', hk] using hℓ k
  have h0' : ℓ' 0 = 0 := by simp [ℓ', h0]
  have h1' : ℓ' 1 = 0 := by simp [ℓ']
  set L' : ℂ → R := fun z => ∑' k : ℕ, (z ^ k)⁻¹ • ℓ' k
  have hL' : ∀ z : ℂ, ρ < ‖z‖ → HasSum (fun k : ℕ => (z ^ k)⁻¹ • ℓ' k) (L' z) := fun z hz =>
    (summable_inv_pow_smul hℓ' hρ hz).hasSum
  have hsplit : ∀ z : ℂ, ρ < ‖z‖ → ∑' k : ℕ, (z ^ k)⁻¹ • ℓ k = z⁻¹ • ℓ 1 + L' z := fun z hz => by
    refine ((((hL' z hz).update 1 (z⁻¹ • ℓ 1)).congr_fun fun k => ?_).tsum_eq).trans ?_
    · rcases eq_or_ne k 1 with rfl | hk
      · simp
      · simp [ℓ', hk]
    · simp [h1']
  obtain ⟨hper, hsum'⟩ := hasSum_periodSum_single hℓ' hρ h0' h1' hL' hu hρu hρu
  rw [← hasSum_nat_add_iff' 1] at hper
  simp only [sum_range_one, periodCoeff_zero h0' h1', smul_zero, sub_zero] at hper
  have hq : ‖q‖ < 1 := by
    rw [hqdef, cycExp, norm_exp_two_pi, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hcoeff : ∀ n, periodCoeff ℓ n = periodTerm n 1 • ℓ 1 + periodCoeff ℓ' n := fun n => by
    rw [periodCoeff, periodCoeff, (summable_periodTerm_smul hℓ hρ h0 n).tsum_eq_add_tsum_ite 1]
    congr 1
    refine tsum_congr fun k => ?_
    by_cases hk : k = 1 <;> simp [ℓ', hk]
  have hterm : ∀ n : ℕ, periodTerm (n + 1) 1 = -2 * π * Complex.I := fun n => by simp [periodTerm]
  -- the exponent of the limit
  have hgeo : HasSum (fun n : ℕ => q ^ (n + 1)) (q * (1 - q)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hq).mul_left q
  have hE : HasSum (fun n : ℕ => q ^ (n + 1) • periodCoeff ℓ (n + 1))
      ((q * (1 - q)⁻¹ * (-2 * π * Complex.I)) • ℓ 1 + periodSum L' u) := by
    refine (((hgeo.mul_right (-2 * π * Complex.I)).smul_const (ℓ 1)).add hper).congr_fun fun n => ?_
    rw [hcoeff, hterm, smul_add, smul_smul]
    rfl
  have hN : Summable fun n : ℕ => ‖q ^ (n + 1) • periodCoeff ℓ (n + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (‖q‖ * (2 * π) * ‖ℓ 1‖)).add
        ((summable_nat_add_iff 1).2 hsum'))
    rw [hcoeff, hterm, smul_add]
    refine (norm_add_le _ _).trans_eq (congrArg (· + _) ?_)
    rw [norm_smul, norm_smul, norm_pow, pow_succ]
    simp [abs_of_pos Real.pi_pos]
    ring
  refine ⟨?_, hN⟩
  have hcot : π * Complex.cot (π * u) =
      -(π * Complex.I) + q * (1 - q)⁻¹ * (-2 * π * Complex.I) := by
    have hne : 1 - q ≠ 0 := sub_ne_zero.2 fun h => by simp [← h] at hq
    rw [pi_mul_cot_pi_q_exp ⟨u, hu⟩]
    change _ - 2 * π * Complex.I * ∑' n : ℕ, q ^ n = _
    rw [tsum_geometric_of_norm_lt_one hq]
    field_simp
    ring
  -- the windows
  have hG : Summable fun m : ℤ => L' (u + m) :=
    (summable_translate_series hℓ' hρ h0' h1' hu hρu).prod.congr fun m => rfl
  have hlim := ((tendsto_window_inv (mem_integerComplement_of_im_pos hu)).smul_const (ℓ 1)).add
    (tendsto_sum_window hG.hasSum)
  rw [← cexp_add, hE.tsum_eq, ← neg_smul, ← add_assoc, ← add_smul, ← hcot]
  refine ((continuous_cexp.tendsto _).comp hlim).congr fun N => ?_
  simp only [Function.comp_apply, window, sum_smul, ← sum_add_distrib]
  rw [cexp_sum]
  refine prod_congr rfl fun k _ => ?_
  have hz : ∀ x : ℝ, x < u.im → x < ‖u + ((k : ℂ) - N)‖ := fun x hx =>
    hx.trans_le (by simpa using Complex.im_le_norm (u + ((k : ℂ) - N)))
  rw [hf _ (hz r hr), hsplit _ (hz ρ hρu)]
  push_cast
  rfl

/-- **The logarithm of the expansion of the monodromy.** -/
theorem logCoeff_eq_periodCoeff (hℓ : ∀ k, ‖ℓ k‖ ≤ C * ρ ^ k) (hρ : 0 ≤ ρ) (h0 : ℓ 0 = 0)
    (hf : ∀ z : ℂ, r < ‖z‖ → f z = NormedSpace.exp (∑' k : ℕ, (z ^ k)⁻¹ • ℓ k)) {F : ℂ → R}
    {ψ : ℕ → R} {T : ℝ} (hF : ∀ u : ℂ, T < u.im → Tendsto (fun N => window f N u) atTop (𝓝 (F u)))
    (hψ : ∀ u : ℂ, T < u.im → HasSum (fun n => cycExp u ^ n • ψ n) (F u)) (n : ℕ) :
    logCoeff (fun m => NormedSpace.exp ((π * Complex.I) • ℓ 1) * ψ m) (n + 1) =
      periodCoeff ℓ (n + 1) := by
  -- a geometric bound of the Fourier coefficients
  obtain ⟨D, σ, hD, hσ, hb⟩ : ∃ D σ : ℝ, 0 ≤ D ∧ 0 ≤ σ ∧
      ∀ m, ‖periodCoeff ℓ m‖ ≤ D * σ ^ m := by
    set u₀ : ℂ := ((max (max r ρ) 0 + 1 : ℝ) : ℂ) * Complex.I
    have him : u₀.im = max (max r ρ) 0 + 1 := by simp [u₀]
    have hr₀ : max r ρ ≤ max (max r ρ) 0 := le_max_left _ _
    simp only [max_le_iff] at hr₀
    obtain ⟨B, hB⟩ := (tendsto_window_cexp_series hℓ hρ h0 hf (u := u₀)
      (by rw [him]; linarith [le_max_right (max r ρ) 0]) (by rw [him]; linarith [hr₀.1])
      (by rw [him]; linarith [hr₀.2])).2.tendsto_atTop_zero.bddAbove_range
    refine ⟨max B ‖periodCoeff ℓ 0‖, ‖cycExp u₀‖⁻¹, (norm_nonneg _).trans (le_max_right _ _),
      by positivity, fun m => ?_⟩
    rcases m with _ | m
    · simp
    · have h1 : ‖cycExp u₀ ^ (m + 1) • periodCoeff ℓ (m + 1)‖ ≤ B := hB ⟨m, rfl⟩
      rw [norm_smul, norm_pow] at h1
      rw [inv_pow, ← div_eq_mul_inv,
        le_div_iff₀' (pow_pos (norm_pos_iff.2 (cycExp_ne_zero _)) _)]
      exact h1.trans (le_max_left _ _)
  have e : ∀ m, NormedSpace.exp ((π * Complex.I) • ℓ 1) * ψ m -
      QuantumAffine.expCoeff (periodCoeff ℓ) m = 0 := by
    refine fun m => coeff_eq_zero_of_hasSum (c := fun m =>
      NormedSpace.exp ((π * Complex.I) • ℓ 1) * ψ m -
        QuantumAffine.expCoeff (periodCoeff ℓ) m) ?_ m
    have hsmall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), 2 * σ * ‖w‖ < 1 :=
      (((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).const_mul (2 * σ)).eventually_lt_const
        (by simp)).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_exists_cycExp_eq (max (max T r) (max ρ 0)), hsmall]
      with w ⟨u, huw, hu⟩ hw
    simp only [max_lt_iff] at hu
    obtain ⟨⟨hT, hr⟩, hρu, hu0⟩ := hu
    obtain ⟨hlim, -⟩ := tendsto_window_cexp_series hℓ hρ h0 hf hu0 hr hρu
    have h1 := (hψ u hT).mul_left (NormedSpace.exp ((π * Complex.I) • ℓ 1))
    rw [tendsto_nhds_unique (hF u hT) hlim, ← mul_assoc, ← cexp_add, add_neg_cancel,
      NormedSpace.exp_zero, one_mul] at h1
    have h2 := h1.sub (hasSum_exp hD hσ hb (x := cycExp u) (by rw [huw]; exact hw))
    rw [sub_self, huw] at h2
    refine h2.congr_fun fun n => ?_
    rw [mul_smul_comm, smul_sub]
  rw [show (fun m => NormedSpace.exp ((π * Complex.I) • ℓ 1) * ψ m) =
    QuantumAffine.expCoeff (periodCoeff ℓ) from funext fun m => sub_eq_zero.1 (e m)]
  exact logCoeff_expCoeff _ n

end Series

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

/-- Far out `ξ_i(u)` is the exponential of the series of all coefficients of the logarithm. -/
theorem IsPoleBound.exists_xiCartan_eq_cexp (h : IsPoleBound ρ P K) (i : I) :
    ∃ r B τ : ℝ, 0 ≤ τ ∧ (∀ k, ‖logCoeff (unitSeries ħ (xiElt ρ i)) k‖ ≤ B * τ ^ k) ∧
      ∀ z : ℂ, r < ‖z‖ → xiCartan ρ P K i z =
        NormedSpace.exp (∑' k : ℕ, (z ^ k)⁻¹ • logCoeff (unitSeries ħ (xiElt ρ i)) k) := by
  set L := logCoeff (unitSeries ħ (xiElt ρ i))
  obtain ⟨r, D, hr, hD, hval⟩ := h.exists_logVal i
  have h0 : L 0 = 0 := by simp [L, logCoeff]
  have hL : ∀ k, ‖L k‖ ≤ D / r * r ^ k := fun k => by
    rcases k with _ | k
    · simpa [h0] using div_nonneg (nonneg_of_norm_le_mul_pow hD) hr.le
    · rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ hr.ne']
      exact hD k
  refine ⟨r, D / r, r, hr.le, hL, fun z hz => ?_⟩
  rw [(hval z hz).2, (summable_inv_pow_smul hL hr.le hz).tsum_eq_zero_add, h0]
  simp [logVal, L]

variable {q : ℂˣ}

/-- **The loop Cartan elements by the logarithm of `ξ_i(u)`.** -/
theorem IsPoleBound.hasSum_loopH (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
    (hħ : ∀ r : ℚ, ħ ≠ r) {n : ℤ} (hn : n ≠ 0) :
    HasSum (fun p : ℕ => ((2 * π * Complex.I) ^ (p + 1) * (n : ℂ) ^ p / p.factorial) •
        logCoeff (unitSeries ħ (xiSeq ρ i)) (p + 1))
      (((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ)) •
        (loopH q ρ P K i n : A)) := by
  set L := logCoeff (unitSeries ħ (xiElt ρ i))
  suffices HasSum (fun p : ℕ => ((2 * π * Complex.I) ^ (p + 1) * (n : ℂ) ^ p / p.factorial) •
      L (p + 1)) (((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ)) •
        loopH q ρ P K i n) by
    have hmap : ∀ m, incl ρ (L m) = logCoeff (unitSeries ħ (xiSeq ρ i)) m := fun m => by
      change (cartan ρ).val (L m) = _
      rw [map_logCoeff]
      exact congrArg (logCoeff · m) (funext fun j => map_unitSeries _ _ _ j)
    simpa [Function.comp_def, hmap] using this.mapL (incl ρ)
  obtain ⟨r, B, τ, hτ, (hL : ∀ k, ‖L k‖ ≤ B * τ ^ k), (hf : ∀ z : ℂ, r < ‖z‖ →
    xiCartan ρ P K i z = NormedSpace.exp (∑' k : ℕ, (z ^ k)⁻¹ • L k))⟩ :=
    h.exists_xiCartan_eq_cexp i
  obtain ⟨T, hT⟩ := h.hasSum_loopPsi hP
  have hreg := h.isRegular_xiCartan i
  set T' := max T (∑ p ∈ P i, ‖p‖)
  have hper : ∀ u : ℂ, T' < |u.im| → u ∈ perSet (P i) := fun u hu p hp m e => by
    refine (hu.trans_le (b := |u.im|) le_rfl).not_ge ?_
    have e' := congrArg Complex.im e
    simp only [Complex.add_im, Complex.intCast_im, add_zero] at e'
    exact (e' ▸ (Complex.abs_im_le_norm p).trans
      (single_le_sum (f := fun p => ‖p‖) (fun _ _ => norm_nonneg _) hp)).trans (le_max_right _ _)
  have hL0 : L 0 = 0 := by simp [L, logCoeff]
  have hL1 : L 1 = xiResidue ρ i := by
    simp [L, logCoeff, xiResidue]
  -- high up and, by reflection, far down
  have hup : ∀ k : ℕ, logCoeff (fun m => loopPsi ρ P K true i 0 * loopPsi ρ P K false i m)
      (k + 1) = periodCoeff L (k + 1) := fun k => by
    rw [← logCoeff_eq_periodCoeff hL hτ hL0 hf (T := T')
      (fun u hu => hreg.tendsto_monodromy (hper u (hu.trans_le (le_abs_self _))))
      (fun u hu => (hT u).2 ((le_max_left _ _).trans_lt hu)) k]
    simp [hL1, loopPsi, sgn]
  set L' : ℕ → cartan ρ := fun k => (-1 : ℂ) ^ k • L k
  have hf' : ∀ z : ℂ, r < ‖z‖ → xiCartan ρ P K i (-z) =
      NormedSpace.exp (∑' k : ℕ, (z ^ k)⁻¹ • L' k) := fun z hz => by
    rw [hf (-z) (by simpa using hz)]
    refine congrArg _ (tsum_congr fun k => ?_)
    simp only [L', smul_smul]
    rw [neg_pow, mul_inv, ← inv_pow, inv_neg_one, mul_comm]
  have hF' : ∀ u : ℂ, T' < u.im → Tendsto (fun N => window (fun z => xiCartan ρ P K i (-z)) N u)
      atTop (𝓝 (sCartan ρ P K i (-u))) := fun u hu => by
    have hmem := hper (-u) (by simpa using hu.trans_le (le_abs_self _))
    refine (hreg.tendsto_monodromy hmem).congr fun N => ?_
    rw [window, window, ← prod_range_reflect]
    refine prod_congr rfl fun k hk => congrArg _ ?_
    rw [show 2 * N + 1 - 1 - k = 2 * N - k by omega,
      Nat.cast_sub (by rw [mem_range] at hk; omega)]
    push_cast
    ring
  have hψ' : ∀ u : ℂ, T' < u.im → HasSum (fun m => cycExp u ^ m • loopPsi ρ P K true i m)
      (sCartan ρ P K i (-u)) := fun u hu => by
    have := (le_max_left T _).trans_lt hu
    simpa [cycExp_neg] using (hT (-u)).1 (by simp; linarith)
  have hdown : ∀ k : ℕ, logCoeff (fun m => loopPsi ρ P K false i 0 * loopPsi ρ P K true i m)
      (k + 1) = periodCoeff L' (k + 1) := fun k => by
    rw [← logCoeff_eq_periodCoeff (ℓ := L') (fun k => by simpa [L', norm_smul] using hL k) hτ
      (by simp [L', hL0]) hf' hF' hψ' k]
    simp [L', hL1, loopPsi, sgn]
  -- the two signs of `n`
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hn)
  have hs : ∀ ℓ : ℕ → cartan ρ, (∀ j, ‖ℓ j‖ ≤ B * τ ^ j) → ℓ 0 = 0 →
      HasSum (fun p => periodTerm (k + 1) (p + 1) • ℓ (p + 1)) (periodCoeff ℓ (k + 1)) := by
    intro ℓ hb h0
    have h1 := (summable_periodTerm_smul hb hτ h0 (k + 1)).hasSum
    rw [← hasSum_nat_add_iff' 1] at h1
    simpa [h0, periodCoeff] using h1
  rcases hn.lt_or_gt with hneg | hpos
  · have hnk : (n : ℂ) = -((k : ℂ) + 1) := by
      have : n = -((k : ℤ) + 1) := by omega
      simp [this]
    rw [loopH, if_neg hneg.not_gt, show decide (0 < n) = false by simpa using hneg.le,
      Bool.not_false, hk, hup, smul_smul, neg_one_mul, mul_neg,
      mul_inv_cancel₀ (qPow_sub_inv_ne_zero hq hħ i), neg_one_smul]
    refine (hs L hL hL0).neg.congr_fun fun p => ?_
    rw [← neg_smul, periodTerm, Nat.add_sub_cancel, hnk]
    congr 1
    rw [neg_pow ((k : ℂ) + 1), show -2 * (π : ℂ) * Complex.I = -(2 * π * Complex.I) by ring,
      neg_pow (2 * (π : ℂ) * Complex.I)]
    push_cast
    ring
  · have hnk : (n : ℂ) = (k : ℂ) + 1 := by
      have : n = (k : ℤ) + 1 := by omega
      simp [this]
    rw [loopH, if_pos hpos, show decide (0 < n) = true by simpa using hpos, Bool.not_true, hk,
      hdown, smul_smul, one_mul, mul_inv_cancel₀ (qPow_sub_inv_ne_zero hq hħ i), one_smul]
    refine (hs L' (fun j => by simpa [L', norm_smul] using hL j) (by simp [L', hL0])).congr_fun
      fun p => ?_
    simp only [L', smul_smul, periodTerm, Nat.add_sub_cancel, hnk]
    congr 1
    rw [show -2 * (π : ℂ) * Complex.I = -(2 * π * Complex.I) by ring,
      neg_pow (2 * (π : ℂ) * Complex.I)]
    have h2 : ((-1 : ℂ) ^ (p + 1)) * (-1) ^ (p + 1) = 1 := by rw [← mul_pow]; simp
    push_cast
    linear_combination (-((2 * π * Complex.I) ^ (p + 1) * ((k : ℂ) + 1) ^ p / p.factorial)) * h2

end QuantumGroup.GTL
