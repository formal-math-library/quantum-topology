/-
Coefficients of convergent Laurent series.
-/
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Coefficients of convergent Laurent series

A Laurent series that converges on the punctured unit disc is determined by its sum.  So an
irrational multiple of a non-zero series with rational coefficients is no series of this kind.
-/

open Filter Topology

noncomputable section

namespace StatementNotions.StateIntegral

/-- A power series that vanishes off `0` is zero. -/
theorem eq_zero_of_hasSum_zero {a : ℕ → ℂ}
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n => a n * q ^ n) 0) : a = 0 := by
  have hp : HasFPowerSeriesAt (Function.update (0 : ℂ → ℂ) 0 (a 0))
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    refine hasFPowerSeriesAt_iff.2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
    rcases eq_or_ne q 0 with rfl | h0
    · rw [Function.update_self]
      exact (hasSum_ite_eq (0 : ℕ) (a 0)).congr_fun fun n => by
        rcases n with - | n <;> simp
    · rw [Function.update_of_ne h0]
      exact (h q h0 (by simpa using hq)).congr_fun fun n => mul_comm _ _
  have h0 : a 0 = 0 := by
    have h1 := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [Function.update_self] at h1
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq
    simpa using (Function.update_of_ne (f := (0 : ℂ → ℂ)) hq (a 0)).symm
  rw [h0, show Function.update (0 : ℂ → ℂ) 0 0 = 0 from Function.update_eq_self 0 _] at hp
  funext n
  have := congrArg (fun p => p.coeff n) (HasFPowerSeriesAt.eq_zero hp)
  exact (FormalMultilinearSeries.coeff_ofScalars ..).symm.trans this

/-- The coefficients of a convergent Laurent series are determined by its sum. -/
theorem eq_zero_of_hasSum_laurent_zero {c : ℤ → ℂ} {N : ℕ} (hN : ∀ n < -(N : ℤ), c n = 0)
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℤ => c n * q ^ n) 0) : c = 0 := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - N := fun a b h => by simpa using h
  have hrange : ∀ n : ℤ, n ∉ Set.range (fun k : ℕ => (k : ℤ) - N) → n < -N := fun n hn => by
    by_contra hlt
    exact hn ⟨(n + N).toNat, by simp only; omega⟩
  have h0 := eq_zero_of_hasSum_zero (a := fun k => c (k - N)) fun q hq hq' => by
    have h1 := ((hinj.hasSum_iff fun n hn => by rw [hN n (hrange n hn), zero_mul]).2
      (h q hq hq')).mul_right (q ^ N)
    rw [zero_mul] at h1
    refine h1.congr_fun fun k => ?_
    simp only [Function.comp_apply]
    rw [mul_assoc, ← zpow_natCast q N, ← zpow_add₀ hq, sub_add_cancel, zpow_natCast]
  funext n
  by_cases hn : n < -(N : ℤ)
  · exact hN n hn
  · have h1 := congrFun h0 (n + N).toNat
    simp only [Pi.zero_apply] at h1
    rwa [show ((n + N).toNat : ℤ) - N = n by omega] at h1

/-- A Laurent series written from its first term on. -/
theorem hasSum_laurent {f : ℕ → ℚ} {d : ℤ} {q x : ℂ}
    (h : HasSum (fun n : ℕ => (f n : ℂ) * q ^ (n + d)) x) :
    HasSum (fun n : ℤ => ((if d ≤ n then f (n - d).toNat else 0 : ℚ) : ℂ) * q ^ n) x := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) + d := fun a b h => by simpa using h
  refine (hinj.hasSum_iff fun n hn => ?_).1 (h.congr_fun fun n => by simp)
  rw [if_neg fun h => hn ⟨(n - d).toNat, by simp only; omega⟩, Rat.cast_zero, zero_mul]

/-- The sums of two Laurent series with rational coefficients are not proportional with an
irrational factor, unless they vanish. -/
theorem eq_zero_of_irrational {f g : ℕ → ℚ} {d e : ℤ} {r : ℝ} (hr : Irrational r) {F : ℂ → ℂ}
    (hf : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℕ => (f n : ℂ) * q ^ (n + d)) (F q))
    (hg : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n : ℕ => (g n : ℂ) * q ^ (n + e)) (r * F q))
    {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) : F q = 0 := by
  have h0 := eq_zero_of_hasSum_laurent_zero (N := (max (-d) (-e)).toNat)
    (c := fun n => ((if e ≤ n then g (n - e).toNat else 0 : ℚ) : ℂ) -
      r * (if d ≤ n then f (n - d).toNat else 0 : ℚ)) (fun n hn => by
      rw [if_neg (by omega), if_neg (by omega)]; simp) fun q hq hq' => by
      have h1 := (hasSum_laurent (hg q hq hq')).sub ((hasSum_laurent (hf q hq hq')).mul_left (r : ℂ))
      rw [sub_self] at h1
      exact h1.congr_fun fun n => by ring
  have h1 (n : ℕ) : f n = 0 := by
    by_contra hn
    have h2 := congrFun h0 (n + d)
    simp only [le_add_iff_nonneg_left, Int.natCast_nonneg, if_true, add_sub_cancel_right,
      Int.toNat_natCast, Pi.zero_apply] at h2
    generalize (if e ≤ n + d then g (n + d - e).toNat else 0 : ℚ) = x at h2
    have h3 : (x : ℝ) = r * f n := by exact_mod_cast sub_eq_zero.1 h2
    refine hr.ne_rat (x / f n) ?_
    push_cast
    rw [h3, mul_div_cancel_right₀ _ (Rat.cast_ne_zero.2 hn)]
  exact (hf q hq hq').unique (by simp [h1])

end StatementNotions.StateIntegral

end
