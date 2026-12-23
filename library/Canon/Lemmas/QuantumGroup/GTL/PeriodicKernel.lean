/-
The periodic kernel with a simple pole at every integer.
-/
import Canon.Lemmas.QuantumGroup.GTL.Jet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Binomial

/-!
# The periodic kernel

`QuantumGroup.GTL.periodicKernel t = (exp (2πit) - 1)⁻¹` has a simple pole at every integer.  The
residues of `exp (2πimt)` times its powers are binomial coefficients, and so are the coefficients
of its powers in `exp (2πit)` and in `exp (-2πit)`.  Finite sums of polar parts at a point are
rewritten by powers of the kernel, and their residue depends only on the function.
-/

noncomputable section

open Filter Topology Finset Complex
open scoped Real

namespace QuantumGroup.GTL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficients of a translate. -/
theorem jet_comp_sub (f : ℂ → E) (p : ℂ) (l : ℕ) :
    jet (fun z => f (z - p)) p l = jet f 0 l := by
  induction l generalizing f with
  | zero => simp
  | succ l ih =>
    rw [jet_succ, jet_succ, ← ih (dslope f 0)]
    congr 1
    funext z
    rcases eq_or_ne z p with rfl | hne
    · simp [deriv_comp_sub_const]
    · rw [dslope_of_ne _ hne, dslope_of_ne _ (sub_ne_zero.2 hne)]
      simp [slope_def_module]

/-- The coefficients of the derivative. -/
theorem jet_deriv [CompleteSpace E] {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (l : ℕ) :
    jet (deriv f) p l = ((l : ℂ) + 1) • jet f p (l + 1) := by
  rw [jet_eq_iteratedDeriv hf, jet_eq_iteratedDeriv hf.deriv, iteratedDeriv_succ', smul_smul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_add_one_ne_zero l), one_mul]

/-- A power of `z - p` moves the coefficients up. -/
theorem jet_pow_smul {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) (n l : ℕ) :
    jet (fun z => (z - p) ^ n • f z) p (n + l) = jet f p l := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun z => (z - p) ^ n • f z) p :=
      ((analyticAt_id.sub analyticAt_const).fun_pow n).fun_smul hf
    rw [show n + 1 + l = n + l + 1 by omega, ← ih, ← jet_sub_smul_self ha]
    simp [pow_succ', smul_smul]

/-- A power of `z - p` kills the lower coefficients. -/
theorem jet_pow_smul_eq_zero {f : ℂ → E} {p : ℂ} (hf : AnalyticAt ℂ f p) {n l : ℕ} (hl : l < n) :
    jet (fun z => (z - p) ^ n • f z) p l = 0 := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun z => (z - p) ^ n • f z) p :=
      ((analyticAt_id.sub analyticAt_const).fun_pow n).fun_smul hf
    cases l with
    | zero => simp
    | succ l =>
      rw [← ih (l := l) (by omega), ← jet_sub_smul_self ha]
      simp [pow_succ', smul_smul]

/-- Polar parts that cancel up to an analytic function have no residue. -/
theorem sum_jet_eq_zero_of_polar {p : ℂ} {K : ℕ} {h₀ : ℂ → E} {h : ℕ → ℂ → E}
    (h₀a : AnalyticAt ℂ h₀ p) (ha : ∀ l < K, AnalyticAt ℂ (h l) p)
    (heq : ∀ᶠ u in 𝓝[≠] p, h₀ u + ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • h l u = 0) :
    ∑ l ∈ range K, jet (h l) p l = 0 := by
  rcases K with - | K
  · simp
  have hpow : ∀ n, AnalyticAt ℂ (fun u : ℂ => (u - p) ^ n) p :=
    fun n => (analyticAt_id.sub analyticAt_const).fun_pow n
  have hterm : ∀ l ∈ range (K + 1), AnalyticAt ℂ (fun u => (u - p) ^ (K - l) • h l u) p :=
    fun l hl => (hpow _).fun_smul (ha l (mem_range.1 hl))
  set H : ℂ → E := fun u => (u - p) ^ (K + 1) • h₀ u +
    ∑ l ∈ range (K + 1), (u - p) ^ (K - l) • h l u
  have h₀K : AnalyticAt ℂ (fun u => (u - p) ^ (K + 1) • h₀ u) p := (hpow _).fun_smul h₀a
  have hsum := Finset.analyticAt_fun_sum _ hterm
  have hHa : AnalyticAt ℂ H p := h₀K.fun_add hsum
  have hH : H =ᶠ[𝓝[≠] p] fun _ => 0 := by
    filter_upwards [heq, self_mem_nhdsWithin] with u hu hne
    have hu0 : u - p ≠ 0 := sub_ne_zero.2 hne
    have e : H u = (u - p) ^ (K + 1) •
        (h₀ u + ∑ l ∈ range (K + 1), ((u - p) ^ (l + 1))⁻¹ • h l u) := by
      simp only [H]
      rw [smul_add, Finset.smul_sum]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      rw [smul_smul, ← pow_sub₀ _ hu0 (mem_range.1 hl)]
      congr 2
      omega
    rw [e, hu, smul_zero]
  have h0 : jet H p K = 0 := by
    rw [jet_congr ((hHa.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).1 hH) K, jet_const]
    simp
  rw [jet_add h₀K hsum, jet_pow_smul_eq_zero h₀a (Nat.lt_succ_self K), zero_add,
    jet_sum _ hterm] at h0
  rw [← h0]
  refine sum_congr rfl fun l hl => ?_
  have h2 := jet_pow_smul (ha l (mem_range.1 hl)) (K - l) l
  rw [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hl))] at h2
  exact h2.symm

/-- The kernel `(exp (2πit) - 1)⁻¹`. -/
def periodicKernel (t : ℂ) : ℂ :=
  (exp (2 * π * I * t) - 1)⁻¹

/-- The difference quotient of `exp (2πit) - 1` at zero. -/
def expSlope : ℂ → ℂ :=
  dslope (fun t => exp (2 * π * I * t) - 1) 0

/-- The regular factor `t * periodicKernel t`. -/
def kernelFactor (t : ℂ) : ℂ :=
  (expSlope t)⁻¹

theorem periodicKernel_add_int (t : ℂ) (n : ℤ) :
    periodicKernel (t + n) = periodicKernel t := by
  rw [periodicKernel, periodicKernel, mul_add, exp_add,
    show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, mul_one]

theorem exp_sub_one_ne_zero {t : ℂ} (ht : ∀ n : ℤ, t ≠ n) : exp (2 * π * I * t) - 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ht n (mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _)))

theorem analyticAt_periodicKernel {t : ℂ} (ht : ∀ n : ℤ, t ≠ n) :
    AnalyticAt ℂ periodicKernel t :=
  ((analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).sub analyticAt_const).inv
    (exp_sub_one_ne_zero ht)

theorem analyticAt_expSlope_zero : AnalyticAt ℂ expSlope 0 :=
  analyticAt_dslope ((analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).sub
    analyticAt_const)

theorem expSlope_zero : expSlope 0 = 2 * π * I := by
  rw [expSlope, dslope_same]
  simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).cexp.sub_const 1).deriv

theorem mul_expSlope (t : ℂ) : t * expSlope t = exp (2 * π * I * t) - 1 := by
  simpa [expSlope] using sub_smul_dslope (fun t => exp (2 * π * I * t) - 1) 0 t

theorem expSlope_zero_ne : expSlope 0 ≠ 0 := by
  rw [expSlope_zero]
  exact two_pi_I_ne_zero

theorem analyticAt_kernelFactor_zero : AnalyticAt ℂ kernelFactor 0 :=
  analyticAt_expSlope_zero.inv expSlope_zero_ne

theorem periodicKernel_eq (t : ℂ) : periodicKernel t = t⁻¹ * kernelFactor t := by
  rw [periodicKernel, kernelFactor, ← mul_inv, mul_expSlope]

/-- The kernel factor solves `tψ' - ψ = -2πi exp (2πit) ψ²`. -/
theorem eventually_deriv_kernelFactor :
    ∀ᶠ t in 𝓝 (0 : ℂ), t * deriv kernelFactor t - kernelFactor t =
      -(2 * π * I) * exp (2 * π * I * t) * kernelFactor t ^ 2 := by
  filter_upwards [analyticAt_expSlope_zero.eventually_analyticAt,
    analyticAt_expSlope_zero.continuousAt.eventually_ne expSlope_zero_ne] with t hd hne
  have hD := hd.differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => s * expSlope s) (expSlope t + t * deriv expSlope t) t := by
    simpa using (hasDerivAt_id t).fun_mul hD
  have h2 : HasDerivAt (fun s => s * expSlope s)
      (2 * π * I * exp (2 * π * I * t)) t := by
    have := (((hasDerivAt_id t).const_mul (2 * π * I)).cexp.sub_const 1)
    simp only [id, mul_one] at this
    rw [show (fun s => s * expSlope s) = fun s => exp (2 * π * I * s) - 1 from funext mul_expSlope]
    exact this.congr_deriv (mul_comm _ _)
  have e := h1.unique h2
  rw [show deriv kernelFactor t = -deriv expSlope t / expSlope t ^ 2 from (hD.inv hne).deriv,
    kernelFactor]
  generalize exp (2 * π * I * t) = w at e ⊢
  field_simp
  linear_combination -e

/-- The residue at zero of `exp (2πimt) * periodicKernel t ^ (l + 1)`. -/
def kernelResidue (m : ℤ) (l : ℕ) : ℂ :=
  jet (fun t => exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1)) 0 l

theorem analyticAt_exp_mul (m : ℤ) (p : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => exp (2 * π * I * m * t)) p :=
  analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)

theorem two_pi_I_mul_kernelResidue (m : ℤ) (l : ℕ) :
    2 * π * I * kernelResidue m l = ((Ring.choose (m - 1) l : ℤ) : ℂ) := by
  induction l generalizing m with
  | zero =>
    rw [kernelResidue, jet_zero, zero_add, pow_one, kernelFactor, expSlope_zero, mul_zero,
      exp_zero, one_mul, mul_inv_cancel₀ two_pi_I_ne_zero, Ring.choose_zero_right, Int.cast_one]
  | succ l ih =>
    have hψ := analyticAt_kernelFactor_zero
    have step : ∀ m : ℤ, kernelResidue (m + 1) (l + 1) - kernelResidue m (l + 1) =
        kernelResidue m l := fun m => by
      unfold kernelResidue
      rw [← jet_sub (f := fun t => exp (2 * π * I * ↑(m + 1) * t) * kernelFactor t ^ (l + 1 + 1))
        (g := fun t => exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1 + 1))
        ((analyticAt_exp_mul _ 0).mul (hψ.pow _)) ((analyticAt_exp_mul m 0).mul (hψ.pow _)),
        ← jet_sub_smul_self (f := fun t => exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1))
          ((analyticAt_exp_mul m 0).mul (hψ.pow _))]
      refine jet_congr ?_ _
      filter_upwards [analyticAt_expSlope_zero.continuousAt.eventually_ne expSlope_zero_ne]
        with t hne
      have e : kernelFactor t * (exp (2 * π * I * t) - 1) = t := by
        rw [kernelFactor, ← mul_expSlope]
        field_simp
      rw [smul_eq_mul, sub_zero, Int.cast_add, Int.cast_one, mul_add, mul_one, add_mul, exp_add,
        pow_succ (kernelFactor t) (l + 1)]
      linear_combination exp (2 * π * I * m * t) * kernelFactor t ^ (l + 1) * e
    have base : kernelResidue 1 (l + 1) = 0 := by
      set G : ℂ → ℂ := fun t => kernelFactor t ^ (l + 1) with hG
      have hGa : AnalyticAt ℂ G 0 := hψ.pow _
      set e₁ : ℂ → ℂ := fun t => exp (2 * π * I * ((1 : ℤ) : ℂ) * t) * kernelFactor t ^ (l + 2)
      have he : AnalyticAt ℂ e₁ 0 := (analyticAt_exp_mul 1 0).mul (hψ.pow _)
      have key : (fun t => (t - 0) • deriv G t - ((l : ℂ) + 1) • G t) =ᶠ[𝓝 0]
          fun t => (-(2 * π * I) * ((l : ℂ) + 1)) • e₁ t := by
        filter_upwards [eventually_deriv_kernelFactor, hψ.eventually_analyticAt] with t h ha
        rw [hG, deriv_fun_pow ha.differentiableAt]
        simp only [e₁, smul_eq_mul, sub_zero, Nat.cast_add_one, Int.cast_one, mul_one,
          add_tsub_cancel_right]
        linear_combination ((l : ℂ) + 1) * kernelFactor t ^ l * h
      have h := jet_congr key (l + 1)
      rw [jet_sub (f := fun t => (t - 0) • deriv G t)
        ((analyticAt_id.sub analyticAt_const).fun_smul hGa.deriv) hGa.fun_const_smul,
        jet_sub_smul_self hGa.deriv, jet_deriv hGa, jet_smul hGa, sub_self, jet_smul he] at h
      exact (smul_eq_zero.1 h.symm).resolve_left
        (mul_ne_zero (neg_ne_zero.2 two_pi_I_ne_zero) (Nat.cast_add_one_ne_zero l))
    have hrec : ∀ m : ℤ, 2 * π * I * kernelResidue (m + 1) (l + 1) -
        ((Ring.choose m (l + 1) : ℤ) : ℂ) = 2 * π * I * kernelResidue m (l + 1) -
          ((Ring.choose (m - 1) (l + 1) : ℤ) : ℂ) := fun m => by
      have hc := Ring.choose_succ_succ (m - 1) l
      rw [sub_add_cancel] at hc
      rw [hc, Int.cast_add, ← ih m, ← step m]
      ring
    have hall : ∀ m : ℤ, 2 * π * I * kernelResidue m (l + 1) -
        ((Ring.choose (m - 1) (l + 1) : ℤ) : ℂ) = 0 := fun m => by
      induction m using Int.inductionOn' (b := 1) with
      | zero => simp [base]
      | succ k _ hk => rw [← hk, ← hrec k, add_sub_cancel_right]
      | pred k _ hk => rw [← hk, ← hrec (k - 1), sub_add_cancel]
    exact sub_eq_zero.1 (hall m)

/-- Polar parts at `p` are combinations of powers of the kernel, up to an analytic function. -/
theorem exists_kernel_combination {p : ℂ} {K : ℕ} {h₀ : ℂ → E} {h : ℕ → ℂ → E}
    (h₀a : AnalyticAt ℂ h₀ p) (ha : ∀ l, AnalyticAt ℂ (h l) p) :
    ∃ (C : ℕ → E) (g : ℂ → E), AnalyticAt ℂ g p ∧
      (fun u => h₀ u + ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • h l u) =ᶠ[𝓝[≠] p]
        fun u => g u + ∑ l ∈ range K, periodicKernel (u - p) ^ (l + 1) • C l := by
  induction K generalizing h₀ h with
  | zero => exact ⟨fun _ => 0, h₀, h₀a, by simp⟩
  | succ K ih =>
    set c : E := (2 * π * I) ^ (K + 1) • h K p
    set φ : ℂ → E := fun u => h K u - kernelFactor (u - p) ^ (K + 1) • c with hφ
    have hψ : AnalyticAt ℂ (fun u => kernelFactor (u - p)) p :=
      AnalyticAt.comp_of_eq (g := kernelFactor) analyticAt_kernelFactor_zero
        (analyticAt_id.sub analyticAt_const)
        (sub_self p)
    have hφa : AnalyticAt ℂ φ p := (ha K).sub ((hψ.pow _).fun_smul analyticAt_const)
    have hφp : φ p = 0 := by
      simp [φ, c, kernelFactor, expSlope_zero, smul_smul]
    set d : ℂ → E := dslope φ p
    have hda : AnalyticAt ℂ d p := analyticAt_dslope hφa
    have hsplit : ∀ u, u ≠ p → ((u - p) ^ (K + 1))⁻¹ • h K u =
        periodicKernel (u - p) ^ (K + 1) • c + ((u - p) ^ K)⁻¹ • d u := fun u hu => by
      have hu0 : u - p ≠ 0 := sub_ne_zero.2 hu
      have hd : (u - p) • d u = h K u - kernelFactor (u - p) ^ (K + 1) • c := by
        rw [sub_smul_dslope, hφp, sub_zero]
      rw [periodicKernel_eq, mul_pow, inv_pow,
        show ((u - p) ^ K)⁻¹ = ((u - p) ^ (K + 1))⁻¹ * (u - p) by field_simp; ring,
        mul_smul, mul_smul, hd, ← smul_add, add_sub_cancel]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      refine ⟨fun _ => c, fun u => h₀ u + d u, h₀a.fun_add hda, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 := hsplit u hu
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_one, pow_zero, inv_one,
        one_smul] at h1 ⊢
      rw [h1, add_assoc, add_comm (d u)]
    · obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      obtain ⟨C, g, hg, heq⟩ := ih (h₀ := h₀)
        (h := Function.update h K fun u => h K u + d u) h₀a fun l => by
          rcases eq_or_ne l K with rfl | hl
          · simpa using (ha l).fun_add hda
          · simpa [hl] using ha l
      refine ⟨Function.update C (K + 1) c, g, hg, ?_⟩
      filter_upwards [heq, self_mem_nhdsWithin] with u hu hne
      simp only [sum_range_succ _ K, Function.update_self] at hu
      have e₁ : ∑ l ∈ range K,
          ((u - p) ^ (l + 1))⁻¹ • Function.update h K (fun u => h K u + d u) l u =
            ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • h l u :=
        sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_range.1 hl).ne]
      have e₂ : ∑ l ∈ range (K + 1),
          periodicKernel (u - p) ^ (l + 1) • Function.update C (K + 1) c l =
            ∑ l ∈ range (K + 1), periodicKernel (u - p) ^ (l + 1) • C l :=
        sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_range.1 hl).ne]
      rw [e₁] at hu
      rw [sum_range_succ _ (K + 1), sum_range_succ _ (K + 1), e₂, Function.update_self,
        ← add_assoc (g u), sum_range_succ _ K, hsplit u hne, sum_range_succ _ K, ← hu, smul_add]
      abel

/-- Expansion of the powers of the kernel in `exp (2πit)`. -/
theorem hasSum_periodicKernel_top (l : ℕ) {t : ℂ} (ht : 0 < t.im) :
    HasSum (fun k : ℕ => -((Ring.choose (-(k : ℤ) - 1) l : ℤ) : ℂ) * exp (2 * π * I * t) ^ k)
      (periodicKernel t ^ (l + 1)) := by
  have hw : ‖exp (2 * π * I * t)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [Real.pi_pos]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one l hw).mul_left ((-1 : ℂ) ^ (l + 1))
  rw [show periodicKernel t ^ (l + 1) =
      (-1 : ℂ) ^ (l + 1) * (1 / (1 - exp (2 * π * I * t)) ^ (l + 1)) by
    simp only [periodicKernel]
    rw [← neg_sub 1 (exp _), inv_neg, neg_pow, one_div, inv_pow]]
  refine h.congr_fun fun k => ?_
  rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, Ring.choose_neg,
    show ((k + 1 : ℕ) : ℤ) + (l : ℤ) - 1 = ((k + l : ℕ) : ℤ) by push_cast; ring,
    Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- Expansion of the powers of the kernel in `exp (-2πit)`. -/
theorem hasSum_periodicKernel_bot (l : ℕ) {t : ℂ} (ht : t.im < 0) :
    HasSum (fun k : ℕ => (if k = 0 then 0 else ((Ring.choose ((k : ℤ) - 1) l : ℤ) : ℂ)) *
      (exp (2 * π * I * t))⁻¹ ^ k) (periodicKernel t ^ (l + 1)) := by
  set w := (exp (2 * π * I * t))⁻¹ with hwdef
  have hw : ‖w‖ < 1 := by
    rw [hwdef, ← exp_neg, norm_exp, Real.exp_lt_one_iff]
    simp only [neg_re, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [Real.pi_pos]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one l hw).mul_left (w ^ (l + 1))
  have hinj : Function.Injective (fun n : ℕ => n + (l + 1)) := add_left_injective _
  have hval : periodicKernel t ^ (l + 1) = w ^ (l + 1) * (1 / (1 - w) ^ (l + 1)) := by
    have hne : exp (2 * π * I * t) ≠ 0 := exp_ne_zero _
    rw [periodicKernel, mul_one_div, ← div_pow]
    congr 1
    rw [hwdef, div_eq_mul_inv, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hne]
  rw [hval, ← hinj.hasSum_iff]
  · refine h.congr_fun fun n => ?_
    simp only [Function.comp_apply, Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, if_false]
    rw [show ((n + (l + 1) : ℕ) : ℤ) - 1 = ((n + l : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast]
    push_cast
    ring
  · intro k hk
    have hk' : k < l + 1 := by
      by_contra hcon
      exact hk ⟨k - (l + 1), by simp only; omega⟩
    rcases k with - | k
    · simp
    · rw [if_neg k.succ_ne_zero, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
        Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp

end QuantumGroup.GTL

end
