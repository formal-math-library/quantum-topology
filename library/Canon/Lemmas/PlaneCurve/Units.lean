/-
The units of the ring of convergent power series in two variables.
-/
import Canon.PlaneCurve.Germ
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Units of `ℂ{x, y}`

A convergent series in two variables with non-zero constant term is a unit of `ℂ{x, y}`: its
formal inverse converges.
-/

open MvPowerSeries Finset

namespace PlaneCurve

/-- The finite double geometric sums over pairs other than `(0, 0)` are at most
`1 / (1 - q)² - 1`. -/
theorem sum_pow_add_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (s : Finset (ℕ × ℕ)) (hs : (0, 0) ∉ s) :
    ∑ p ∈ s, q ^ (p.1 + p.2) ≤ (1 / (1 - q)) ^ 2 - 1 := by
  obtain ⟨N, hN⟩ : ∃ N, insert (0, 0) s ⊆ range N ×ˢ range N :=
    ⟨(insert (0, 0) s).sup (fun p => p.1 + p.2) + 1, fun p hp => by
      have := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp
      simp only [mem_product, mem_range]
      omega⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p => q ^ (p.1 + p.2)) hN
    (fun p _ _ => pow_nonneg h0 _)
  rw [sum_insert hs] at h
  have hgeom : ∑ i ∈ range N, q ^ i ≤ 1 / (1 - q) := by
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 _
  have hsq : ∑ p ∈ range N ×ˢ range N, q ^ (p.1 + p.2) ≤ (1 / (1 - q)) ^ 2 := by
    rw [sum_product, sq]
    simp only [pow_add]
    rw [← sum_mul_sum]
    exact mul_le_mul hgeom hgeom (sum_nonneg fun i _ => pow_nonneg h0 _) (by
      have : 0 < 1 - q := by linarith
      positivity)
  simp only [add_zero, pow_zero] at h
  linarith

/-- A series with constant term `1` has a convergent inverse. -/
theorem isUnit_of_constantCoeff_eq_one {f : convergentSeries}
    (hf : constantCoeff f.1 = 1) : IsUnit f := by
  classical
  obtain ⟨r₀, hr₀, C, hC⟩ := f.2
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr₀.le _)).trans (hC 0)
  set q : ℝ := 1 / (4 * (C + 1)) with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q ≤ 1 / 4 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsmall : C * ((1 / (1 - q)) ^ 2 - 1) ≤ 1 := by
    have hC1 : C * q ≤ 1 / 4 := by
      rw [hq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1q : 3 / 4 ≤ 1 - q := by linarith
    have hb : (1 / (1 - q)) ^ 2 - 1 ≤ 4 * q := by
      rw [div_pow, one_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hq0.le hq0.le, mul_nonneg (mul_nonneg hq0.le hq0.le) hq0.le]
    nlinarith
  let g : MvPowerSeries (Fin 2) ℂ := f.1⁻¹
  have hfg : f.1 * g = 1 := MvPowerSeries.mul_inv_cancel _ (by rw [hf]; exact one_ne_zero)
  have hbound : ∀ n, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = n →
      ‖coeff d g‖ * (r₀ * q) ^ (d 0 + d 1) ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      have hrec := congrArg (coeff d) hfg
      rw [coeff_mul, ← add_sum_erase _ _ (show ((0 : Fin 2 →₀ ℕ), d) ∈ antidiagonal d by simp),
        coeff_zero_eq_constantCoeff_apply, hf, one_mul, coeff_one] at hrec
      by_cases hd0 : d = 0
      · subst hd0
        rw [show (antidiagonal (0 : Fin 2 →₀ ℕ)).erase (0, 0) = ∅ by simp, sum_empty, add_zero,
          if_pos rfl] at hrec
        simp [hrec]
      rw [if_neg hd0, add_eq_zero_iff_eq_neg] at hrec
      rw [hrec, norm_neg]
      refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
      rw [sum_mul]
      refine le_trans (sum_le_sum (g := fun p => C * q ^ (p.1 0 + p.1 1)) fun p hp => ?_) ?_
      · rw [mem_erase, mem_antidiagonal] at hp
        have hlt : p.2 0 + p.2 1 < n := by
          have hne : p.1 ≠ 0 := fun h0 => hp.1 (Prod.ext h0 (by simpa [h0] using hp.2))
          have : 0 < p.1 0 + p.1 1 := Nat.pos_of_ne_zero fun h => hne
            (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega)
          rw [← hd, ← hp.2, Finsupp.add_apply, Finsupp.add_apply]
          omega
        rw [norm_mul, show d 0 + d 1 = (p.1 0 + p.1 1) + (p.2 0 + p.2 1) by
          rw [← hp.2, Finsupp.add_apply, Finsupp.add_apply]; omega, pow_add, mul_mul_mul_comm]
        refine le_trans (mul_le_mul_of_nonneg_left (ih _ hlt _ rfl) (by positivity)) ?_
        rw [mul_one, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
      · rw [← mul_sum]
        have hinj : Set.InjOn (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (p.1 0, p.1 1))
            ↑((antidiagonal d).erase (0, d)) := by
          intro p hp p' hp' h
          simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_antidiagonal] at hp hp'
          rw [Prod.mk.injEq] at h
          have h1 : p.1 = p'.1 := Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2]
          exact Prod.ext h1 (add_left_cancel (a := p.1) (hp.1.trans (by rw [h1, hp'.1])))
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hC0) hsmall
        rw [← sum_image (f := fun x : ℕ × ℕ => q ^ (x.1 + x.2)) hinj]
        refine sum_pow_add_le hq0.le (by linarith) _ ?_
        simp only [mem_image, mem_erase, mem_antidiagonal, not_exists, not_and]
        intro p hp h
        rw [Prod.mk.injEq] at h
        have h1 : p.1 = 0 := Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2]
        exact hp.1 (Prod.ext h1 (by simpa [h1] using hp.2))
  exact IsUnit.of_mul_eq_one ⟨g, r₀ * q, mul_pos hr₀ hq0, 1, fun d => hbound _ d rfl⟩
    (Subtype.ext hfg)

/-- A series with non-zero constant term is a unit of `ℂ{x, y}`. -/
theorem isUnit_of_constantCoeff_ne_zero {f : convergentSeries}
    (hf : constantCoeff f.1 ≠ 0) : IsUnit f := by
  set c := constantCoeff f.1 with hc
  have h1 : IsUnit (algebraMap ℂ convergentSeries c⁻¹ * f) := by
    refine isUnit_of_constantCoeff_eq_one ?_
    show constantCoeff (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c⁻¹ * f.1) = 1
    rw [map_mul, MvPowerSeries.algebraMap_apply, constantCoeff_C]
    simpa [← hc] using inv_mul_cancel₀ hf
  exact (IsUnit.mul_iff.1 h1).2

end PlaneCurve
