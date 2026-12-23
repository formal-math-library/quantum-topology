/-
Power series with rational coefficients on the unit disc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series with rational coefficients on the unit disc

Functions on the unit disc that are sums of power series with rational coefficients: products,
geometric series and infinite sums whose terms vanish to growing order.
-/

open Filter Topology

noncomputable section

namespace StatementNotions.StateIntegral

/-- On the unit disc `F` is the sum of the power series `f`. -/
def HasSeries (f : PowerSeries ℚ) (F : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => ((PowerSeries.coeff n f : ℚ) : ℂ) * q ^ n) (F q)

variable {f g : PowerSeries ℚ} {F G : ℂ → ℂ}

theorem HasSeries.add (hf : HasSeries f F) (hg : HasSeries g G) :
    HasSeries (f + g) fun q => F q + G q := fun q hq => by
  simpa [add_mul] using (hf q hq).add (hg q hq)

theorem HasSeries.mul (hf : HasSeries f F) (hg : HasSeries g G) :
    HasSeries (f * g) fun q => F q * G q := fun q hq => by
  have h1 := (hf q hq).summable.norm
  have h2 := (hg q hq).summable.norm
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, (hf q hq).tsum_eq,
    (hg q hq).tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
  ring

theorem hasSeries_const (c : ℚ) : HasSeries (PowerSeries.C c) fun _ => (c : ℂ) := fun q _ => by
  have h := hasSum_ite_eq (0 : ℕ) (c : ℂ)
  refine h.congr_fun fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs with hn
  · simp [hn]
  · simp

/-- The geometric series of a power. -/
theorem hasSeries_geometric (k : ℕ) :
    HasSeries (PowerSeries.mk fun n => if k + 1 ∣ n then 1 else 0)
      fun q => (1 - q ^ (k + 1))⁻¹ := fun q hq => by
  have hq' : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
  have hinj : Function.Injective fun n : ℕ => (k + 1) * n := fun m n h =>
    Nat.eq_of_mul_eq_mul_left k.succ_pos h
  refine (hinj.hasSum_iff fun n hn => ?_).1 ((hasSum_geometric_of_norm_lt_one hq').congr_fun
    fun n => ?_)
  · rw [PowerSeries.coeff_mk, if_neg (fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩)]
    simp
  · simp [pow_mul]

/-- The value at a real argument of a series with non-negative coefficients. -/
theorem HasSeries.hasSum_norm (hf : HasSeries f F) (h0 : ∀ n, 0 ≤ PowerSeries.coeff n f) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n => ((PowerSeries.coeff n f : ℚ) : ℝ) * r ^ n) ‖F r‖ := by
  have h := hf r (by rwa [Complex.norm_real, Real.norm_of_nonneg hr])
  have h1 : ∀ n, ((PowerSeries.coeff n f : ℚ) : ℂ) * (r : ℂ) ^ n =
      ((((PowerSeries.coeff n f : ℚ) : ℝ) * r ^ n : ℝ) : ℂ) := fun n => by push_cast; ring
  simp only [h1] at h
  have hs := (Complex.hasSum_re h).summable
  simp only [Complex.ofReal_re] at hs
  have h2 := h.unique (Complex.hasSum_ofReal.2 hs.hasSum)
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n =>
    mul_nonneg (by exact_mod_cast h0 n) (pow_nonneg hr n))]
  exact hs.hasSum

/-- **Infinite sums** of series with non-negative coefficients, up to sign, of growing order. -/
theorem exists_hasSeries_tsum {A : ℕ → ℂ → ℂ} {a : ℕ → PowerSeries ℚ}
    (ha : ∀ k, HasSeries (a k) (A k)) (h0 : ∀ k n, 0 ≤ PowerSeries.coeff n (a k)) (s : ℕ → ℚ)
    {e : ℕ → ℕ} (he : ∀ N, {k | e k ≤ N}.Finite)
    (hs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun k => ‖(s k : ℂ) * (r : ℂ) ^ e k * A k r‖) :
    ∃ f : PowerSeries ℚ, HasSeries f fun q => ∑' k, (s k : ℂ) * q ^ e k * A k q := by
  refine ⟨PowerSeries.mk fun N => ∑ k ∈ (he N).toFinset, s k * PowerSeries.coeff (N - e k) (a k),
    fun q hq => ?_⟩
  set v : ℕ × ℕ → ℂ := fun p => if e p.1 ≤ p.2 then
    ((s p.1 * PowerSeries.coeff (p.2 - e p.1) (a p.1) : ℚ) : ℂ) * q ^ p.2 else 0 with hv
  have hinj : ∀ k, Function.Injective fun i : ℕ => i + e k := fun k => add_left_injective _
  have hrange : ∀ k N, N ∉ Set.range (fun i : ℕ => i + e k) → ¬ e k ≤ N := fun k N hN h =>
    hN ⟨N - e k, Nat.sub_add_cancel h⟩
  have h1 : ∀ k, HasSum (fun N => v (k, N)) ((s k : ℂ) * q ^ e k * A k q) := fun k => by
    refine ((hinj k).hasSum_iff fun N hN => if_neg (hrange k N hN)).1
      (((ha k q hq).mul_left ((s k : ℂ) * q ^ e k)).congr_fun fun i => ?_)
    simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
    push_cast
    ring
  have h2 : ∀ k, HasSum (fun N => ‖v (k, N)‖) ‖(s k : ℂ) * (‖q‖ : ℂ) ^ e k * A k ‖q‖‖ :=
      fun k => by
    have h := ((ha k).hasSum_norm (h0 k) (norm_nonneg q) hq).mul_left (‖(s k : ℂ)‖ * ‖q‖ ^ e k)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, norm_norm]
    refine ((hinj k).hasSum_iff fun N hN => ?_).1 (h.congr_fun fun i => ?_)
    · rw [show v (k, N) = 0 from if_neg (hrange k N hN), norm_zero]
    · simp only [hv, Function.comp_apply, le_add_iff_nonneg_left, zero_le, if_true,
        Nat.add_sub_cancel]
      have : ‖((PowerSeries.coeff i (a k) : ℚ) : ℂ)‖ = ((PowerSeries.coeff i (a k) : ℚ) : ℝ) := by
        rw [Complex.norm_ratCast, abs_of_nonneg (by exact_mod_cast h0 k i)]
      push_cast
      rw [norm_mul, norm_mul, norm_pow, this, pow_add]
      ring
  have hsum : Summable v := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).2
      ⟨fun k => (h2 k).summable, ?_⟩)
    simp only [(h2 _).tsum_eq]
    exact hs _ (norm_nonneg q) hq
  have h3 : HasSum v (∑' k, (s k : ℂ) * q ^ e k * A k q) := by
    have := hsum.hasSum
    rwa [← (this.prod_fiberwise h1).tsum_eq] at this
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h3).prod_fiberwise fun N => ?_
  have h4 : HasSum (fun k => v (k, N)) (∑ k ∈ (he N).toFinset, v (k, N)) :=
    hasSum_sum_of_ne_finset_zero fun k hk => if_neg fun h => hk (by simpa using h)
  have h5 : ∑ k ∈ (he N).toFinset, v (k, N) =
      ((PowerSeries.coeff N (PowerSeries.mk fun N =>
        ∑ k ∈ (he N).toFinset, s k * PowerSeries.coeff (N - e k) (a k)) : ℚ) : ℂ) * q ^ N := by
    rw [PowerSeries.coeff_mk, Rat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => if_pos (by simpa using hk)
  rwa [h5] at h4

/-- A power series times a power of `q`. -/
theorem HasSeries.hasSum_zpow (hf : HasSeries f F) (d : ℤ) {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n f : ℚ) : ℂ) * q ^ (n + d)) (q ^ d * F q) :=
  ((hf q hq').mul_left (q ^ d)).congr_fun fun n => by
    rw [zpow_add₀ hq, zpow_natCast]
    ring

end StatementNotions.StateIntegral

end
