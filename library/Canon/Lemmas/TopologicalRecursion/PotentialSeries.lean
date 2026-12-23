/-
Power series of potentials.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Power series of potentials

A power series in several variables with the sum `0` near the origin has no terms.  If almost
everywhere on the cube a function is the sum of a power series, its potential has the series
integrated term by term.

## Main results

* `TopologicalRecursion.coeff_eq_zero_of_hasSum`: uniqueness of coefficients.
* `TopologicalRecursion.coeff_eq_zero_of_eq_zero_on_face`: a function vanishing for `η i = 0` has
  no monomials without `η i`.
* `TopologicalRecursion.hasSum_potential_of_hasSum`: term by term integration.
-/

noncomputable section

namespace TopologicalRecursion

open Filter MeasureTheory
open scoped Topology

/-- **Uniqueness of the coefficients**: a power series in several variables with sum `0` near the
origin is `0`. -/
theorem coeff_eq_zero_of_hasSum : ∀ {n : ℕ} {c : (Fin n → ℕ) → ℂ},
    (∀ᶠ η in 𝓝 (0 : Fin n → ℂ), HasSum (fun e => c e * ∏ i, η i ^ e i) 0) → c = 0
  | 0, c, h => funext fun e => by
    have h0 := (h.self_of_nhds).unique (hasSum_fintype _)
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one] at h0
    exact (congrArg c (Subsingleton.elim _ _)).trans h0.symm
  | n + 1, c, h => by
    have hkey : ∀ k : ℕ, (fun e : Fin n → ℕ => c (Fin.cons k e)) = 0 := by
      intro k
      refine coeff_eq_zero_of_hasSum ?_
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
      filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hε] with η hη
      rw [mem_ball_zero_iff] at hη
      have hrow : ∀ z : ℂ, ‖z‖ < ε →
          HasSum (fun p : ℕ × (Fin n → ℕ) => c (Fin.cons p.1 p.2) *
            (z ^ p.1 * ∏ i, η i ^ p.2 i)) 0 := fun z hz => by
        have hs := hb (y := Fin.cons z η) (by
          rw [dist_zero_right, pi_norm_lt_iff hε]
          exact Fin.cases hz fun i => (norm_le_pi_norm η i).trans_lt hη)
        refine ((Fin.consEquiv fun _ => ℕ).hasSum_iff.2 hs).congr_fun fun p => ?_
        simp [Fin.prod_univ_succ, Fin.consEquiv]
      have hz₁ : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      have hsum : ∀ j, Summable fun e : Fin n → ℕ => c (Fin.cons j e) * ∏ i, η i ^ e i :=
        fun j => by
        have h1 := ((hrow _ hz₁).summable.prod_factor j).mul_left ((((ε / 2 : ℝ) : ℂ) ^ j)⁻¹)
        refine h1.congr fun e => ?_
        have : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hε).ne'
        field_simp
      set a : ℕ → ℂ := fun j => ∑' e : Fin n → ℕ, c (Fin.cons j e) * ∏ i, η i ^ e i with ha
      have hz : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun j => a j * z ^ j) ((fun _ => (0 : ℂ)) z) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
        refine (hrow z (mem_ball_zero_iff.1 hz)).prod_fiberwise fun j => ?_
        exact ((hsum j).hasSum.mul_right (z ^ j)).congr_fun fun e => by ring
      have hmk := congrArg (PowerSeries.coeff k) (taylorSeries_eq_of_hasSum hz)
      rw [PowerSeries.coeff_mk] at hmk
      have hak : a k = 0 := hmk.symm.trans (by simp [taylorSeries])
      exact hak ▸ (hsum k).hasSum
    funext e
    simpa using congrFun (hkey (e 0)) (Fin.tail e)

/-- A function that vanishes for `η i = 0` has no monomials without `η i`. -/
theorem coeff_eq_zero_of_eq_zero_on_face {n : ℕ} {W : (Fin n → ℂ) → ℂ} {c : (Fin n → ℕ) → ℂ}
    (hc : ∀ᶠ η in 𝓝 0, HasSum (fun e => c e * ∏ i, η i ^ e i) (W η)) {i : Fin n}
    (hW : ∀ η : Fin n → ℂ, η i = 0 → W η = 0) {e : Fin n → ℕ} (he : e i = 0) : c e = 0 := by
  have hlim : Tendsto (fun η : Fin n → ℂ => Function.update η i 0) (𝓝 0) (𝓝 0) := by
    refine (continuous_id.update i continuous_const).tendsto' 0 0 ?_
    funext j
    simp [Function.update_apply]
  have h := coeff_eq_zero_of_hasSum (c := fun e => if e i = 0 then c e else 0) (by
    filter_upwards [hlim.eventually hc] with η hη
    rw [hW _ (Function.update_self i (0 : ℂ) η)] at hη
    refine hη.congr_fun fun f => ?_
    split_ifs with hf
    · exact congrArg _ (Finset.prod_congr rfl fun j _ => by
        rcases eq_or_ne j i with rfl | hj
        · simp [hf]
        · rw [Function.update_of_ne hj])
    · rw [zero_mul, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf]), mul_zero])
  simpa [he] using congrFun h e

/-- The potential of a monomial. -/
theorem prod_mul_setIntegral_monomial {n : ℕ} (e : Fin n → ℕ) (η : Fin n → ℂ) :
    (∏ i, η i) * ∫ t in Set.Icc (0 : Fin n → ℝ) 1, ∏ i, ((t i : ℂ) * η i) ^ e i =
      ∏ i, η i ^ (e i + 1) / ((e i + 1 : ℕ) : ℂ) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (x : ℝ) => ((x : ℂ) * η i) ^ e i),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, Pi.one_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [mul_pow, ← Complex.ofReal_pow]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_pow]
  push_cast
  ring

/-- **Term by term integration.**  If near the origin, for almost all `t` in the cube, `f` at
`(t i η i)` is the sum of a power series that converges near the origin, the potential of `f` has
the integrated series. -/
theorem hasSum_potential_of_hasSum {n : ℕ} {f : (Fin n → ℂ) → ℂ} {b : (Fin n → ℕ) → ℂ}
    (hb : ∀ᶠ η in 𝓝 (0 : Fin n → ℂ), Summable fun e => b e * ∏ i, η i ^ e i)
    (hf : ∀ᶠ η in 𝓝 (0 : Fin n → ℂ), (∀ i, η i ≠ 0) →
      ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1),
        HasSum (fun e => b e * ∏ i, ((t i : ℂ) * η i) ^ e i) (f fun i => (t i : ℂ) * η i)) :
    ∀ᶠ η in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun e : Fin n → ℕ =>
        (if ∀ i, e i ≠ 0 then b (fun i => e i - 1) / ∏ i, (e i : ℂ) else 0) * ∏ i, η i ^ e i)
        (potential f η) := by
  filter_upwards [hb, hf] with η hs hfη
  have hinj : Function.Injective fun (e : Fin n → ℕ) (i : Fin n) => e i + 1 :=
    fun e e' h => funext fun i => Nat.succ_injective (congrFun h i)
  refine (hinj.hasSum_iff fun e he => ?_).1 ?_
  · rw [if_neg fun h => he ⟨fun i => e i - 1, funext fun i => ?_⟩, zero_mul]
    have := h i
    show e i - 1 + 1 = e i
    omega
  by_cases hη : ∀ i, η i ≠ 0
  · have hsn : Summable fun e : Fin n → ℕ => ‖b e * ∏ i, η i ^ e i‖ := summable_norm_iff.2 hs
    have hbound : ∀ e : Fin n → ℕ, ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1),
        ‖b e * ∏ i, ((t i : ℂ) * η i) ^ e i‖ ≤ ‖b e * ∏ i, η i ^ e i‖ := fun e => by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
      simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      gcongr with i
      exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg (ht.1 i)).trans_le (ht.2 i))
    have hint : Integrable (fun _ : Fin n → ℝ => ∑' e : Fin n → ℕ, ‖b e * ∏ i, η i ^ e i‖)
        ((volume : Measure (Fin n → ℝ)).restrict (Set.Icc 0 1)) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine ((hasSum_integral_of_dominated_convergence (fun e _ => ‖b e * ∏ i, η i ^ e i‖)
      (fun e => (Continuous.aestronglyMeasurable (by fun_prop))) hbound
      (ae_of_all _ fun _ => hsn) hint (hfη hη)).mul_left (∏ i, η i)).congr_fun fun e => ?_
    have hne : ∀ i, e i + 1 ≠ 0 := fun i => Nat.succ_ne_zero _
    simp only [Function.comp_apply, if_pos hne, Nat.add_sub_cancel, integral_const_mul]
    rw [mul_left_comm, prod_mul_setIntegral_monomial, Finset.prod_div_distrib]
    ring
  · push Not at hη
    obtain ⟨i, hi⟩ := hη
    rw [potential, Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    refine hasSum_zero.congr_fun fun e => ?_
    simp only [Function.comp_apply]
    rw [Finset.prod_eq_zero (f := fun j => η j ^ (e j + 1)) (Finset.mem_univ i) (by simp [hi]),
      mul_zero]

end TopologicalRecursion
