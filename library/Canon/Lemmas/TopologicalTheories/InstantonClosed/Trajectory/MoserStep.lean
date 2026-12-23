/-
The measure-theoretic steps of Moser iteration with a coefficient in a subcritical space.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Moser iteration

An estimate `√(∫ F²) ≤ A + P ∫ F v` absorbs its last term when `∫ v⁴` is finite: where `v` is at
most a height `T` that term is linear in `∫ F`, and above the height it is at most `T⁻¹` times the
product of the norms of `F` and `v²`.  If the integrals of the powers `2 ^ (j + 2)` are bounded
geometrically by the squares of those of the powers `2 ^ (j + 1)`, the function is bounded almost
everywhere.

## Main results

* `FarTopology.InstantonClosed.sqrt_integral_sq_le_of_threshold`: the absorption.
* `FarTopology.InstantonClosed.ae_le_of_moser`: the bound.
-/

open MeasureTheory Filter Set

namespace FarTopology.InstantonClosed

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Above the height `T` the product `F v` is controlled by the square of `v`. -/
theorem integral_mul_le_of_threshold {F v : X → ℝ} {T : ℝ} (hT : 0 < T)
    (hF0 : 0 ≤ᵐ[μ] F) (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hv : AEStronglyMeasurable v μ) (hv4 : Integrable (fun x => v x ^ 4) μ) :
    ∫ x, F x * v x ∂μ ≤
      T * ∫ x, F x ∂μ + √(∫ x, F x ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ) / T := by
  have hFv2 : Integrable (fun x => F x * v x ^ 2) μ :=
    (hF2.add hv4).mono (hF.1.mul (hv.pow 2)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      have := le_abs_self (F x ^ 2 + v x ^ 4)
      constructor <;> nlinarith [sq_nonneg (F x + v x ^ 2), sq_nonneg (F x - v x ^ 2)])
  set P := √(∫ x, F x ^ 2 ∂μ)
  set Q := √(∫ x, v x ^ 4 ∂μ)
  have hF2' : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hv4' : 0 ≤ ∫ x, v x ^ 4 ∂μ := integral_nonneg fun x => by positivity
  have hCS : ∫ x, F x * v x ^ 2 ∂μ ≤ P * Q := by
    have hP : 0 ≤ P := Real.sqrt_nonneg _
    have hQ : 0 ≤ Q := Real.sqrt_nonneg _
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨s, hs, hPs, hQs⟩ : ∃ s > 0, P ^ 2 * s ≤ P * Q + η ∧ Q ^ 2 / s ≤ P * Q + η := by
      rcases hP.eq_or_lt with h0 | hP0
      · refine ⟨Q ^ 2 / η + 1, by positivity, by rw [← h0]; simpa using hη.le, ?_⟩
        rw [← h0, div_le_iff₀ (by positivity), zero_mul, zero_add, mul_add, mul_one,
          mul_div_cancel₀ _ hη.ne']
        linarith
      · refine ⟨(Q + η / P) / P, by positivity, ?_, ?_⟩
        · rw [pow_two, mul_assoc, mul_div_cancel₀ _ hP0.ne', mul_add,
            mul_div_cancel₀ _ hP0.ne']
        · rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith [mul_nonneg hQ hη.le]
    calc ∫ x, F x * v x ^ 2 ∂μ ≤ ∫ x, (F x ^ 2 * s + v x ^ 4 / s) / 2 ∂μ := by
          refine integral_mono hFv2 (((hF2.mul_const s).add (hv4.div_const s)).div_const 2)
            fun x => ?_
          have : 0 ≤ (F x * s - v x ^ 2) ^ 2 / s := by positivity
          have e : (F x * s - v x ^ 2) ^ 2 / s =
              F x ^ 2 * s + v x ^ 4 / s - 2 * (F x * v x ^ 2) := by
            field_simp
            ring
          linarith
      _ = (P ^ 2 * s + Q ^ 2 / s) / 2 := by
          rw [integral_div, integral_add (hF2.mul_const s) (hv4.div_const s), integral_mul_const,
            integral_div, Real.sq_sqrt hF2', Real.sq_sqrt hv4']
      _ ≤ P * Q + η := by linarith
  have hFv : Integrable (fun x => F x * v x) μ := by
    refine (hF.norm.add hFv2.norm).mono (hF.1.mul hv) (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, norm_mul, norm_pow, Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (F x)) (by positivity))]
    nlinarith [mul_nonneg (abs_nonneg (F x)) (sq_nonneg (|v x| - 1 / 2)), abs_nonneg (v x),
      mul_nonneg (abs_nonneg (F x)) (abs_nonneg (v x))]
  calc ∫ x, F x * v x ∂μ ≤ ∫ x, T * F x + F x * v x ^ 2 / T ∂μ := by
        refine integral_mono_ae hFv ((hF.const_mul T).add (hFv2.div_const T)) ?_
        filter_upwards [hF0] with x hx
        have h2 : F x * v x * T ≤ (T * F x + F x * v x ^ 2 / T) * T := by
          rw [add_mul, div_mul_cancel₀ _ hT.ne']
          nlinarith [mul_nonneg hx (sq_nonneg (v x - T)),
            mul_nonneg hx (add_nonneg (sq_nonneg (v x)) (sq_nonneg T))]
        exact le_of_mul_le_mul_right h2 hT
    _ = T * ∫ x, F x ∂μ + (∫ x, F x * v x ^ 2 ∂μ) / T := by
        rw [integral_add (hF.const_mul T) (hFv2.div_const T), integral_const_mul, integral_div]
    _ ≤ _ := by gcongr

/-- **The absorption of a coefficient with finite fourth power.** -/
theorem sqrt_integral_sq_le_of_threshold {F v : X → ℝ} {A P B : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hF0 : 0 ≤ᵐ[μ] F) (hF : Integrable F μ)
    (hF2 : Integrable (fun x => F x ^ 2) μ) (hv : AEStronglyMeasurable v μ)
    (hv4 : Integrable (fun x => v x ^ 4) μ) (hvB : ∫ x, v x ^ 4 ∂μ ≤ B ^ 2)
    (h : √(∫ x, F x ^ 2 ∂μ) ≤ A + P * ∫ x, F x * v x ∂μ) :
    √(∫ x, F x ^ 2 ∂μ) ≤ 2 * A + 4 * P ^ 2 * B * ∫ x, F x ∂μ := by
  set R := √(∫ x, F x ^ 2 ∂μ)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hI : 0 ≤ ∫ x, F x ∂μ := integral_nonneg_of_ae hF0
  have hPBI : 0 ≤ P ^ 2 * B * ∫ x, F x ∂μ := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  set T := 2 * P * B + η / (2 * P * (∫ x, F x ∂μ) + 1) with hTdef
  have hT : 0 < T := by positivity
  have h1 : P * (∫ x, F x * v x ∂μ) ≤ P * (T * (∫ x, F x ∂μ) + R * B / T) := by
    refine mul_le_mul_of_nonneg_left
      ((integral_mul_le_of_threshold hT hF0 hF hF2 hv hv4).trans ?_) hP
    gcongr
    calc √(∫ x, v x ^ 4 ∂μ) ≤ √(B ^ 2) := Real.sqrt_le_sqrt hvB
      _ = B := Real.sqrt_sq hB
  have h2 : P * (R * B / T) ≤ R / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hT, hTdef]
    have : 0 ≤ R * (η / (2 * P * (∫ x, F x ∂μ) + 1)) := by positivity
    nlinarith
  have h3 : 2 * P * (η / (2 * P * (∫ x, F x ∂μ) + 1) * ∫ x, F x ∂μ) ≤ η := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : P * (T * ∫ x, F x ∂μ) = 2 * P ^ 2 * B * (∫ x, F x ∂μ) +
      P * (η / (2 * P * (∫ x, F x ∂μ) + 1) * ∫ x, F x ∂μ) := by
    rw [hTdef]
    ring
  linarith

/-- A recursion by squares with geometric factors. -/
theorem le_pow_of_sq_recursion {b : ℕ → ℝ} {K D : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hb : ∀ j, 0 ≤ b j) (h : ∀ j, b (j + 1) ≤ K * D ^ j * b j ^ 2) (j : ℕ) :
    b j ≤ (K * D * b 0) ^ 2 ^ j := by
  have key : ∀ i, b i * (K * D ^ (i + 1)) ≤ (K * D * b 0) ^ 2 ^ i := fun i => by
    induction i with
    | zero => simp [mul_comm]
    | succ i ih =>
      calc b (i + 1) * (K * D ^ (i + 1 + 1))
          ≤ K * D ^ i * b i ^ 2 * (K * D ^ (i + 1 + 1)) :=
            mul_le_mul_of_nonneg_right (h i) (by positivity)
        _ = (b i * (K * D ^ (i + 1))) ^ 2 := by ring
        _ ≤ ((K * D * b 0) ^ 2 ^ i) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (hb i) (by positivity)) ih 2
        _ = _ := by rw [← pow_mul, pow_succ]
  exact (le_mul_of_one_le_right (hb j)
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hD))).trans (key j)

/-- **The bound of Moser iteration.**  If on decreasing sets the integrals of the powers
`2 ^ (j + 2)` are at most `K Dʲ` times the squares of those of the powers `2 ^ (j + 1)`, then on
their intersection the function is at most `√(K D ∫ u²)`. -/
theorem ae_le_of_moser {u : X → ℝ} {V : ℕ → Set X} {U : Set X} {K D : ℝ} (hK : 1 ≤ K)
    (hD : 1 ≤ D) (hu : ∀ x, 0 ≤ u x) (hU : ∀ j, U ⊆ V j)
    (hint : ∀ j, IntegrableOn (fun x => u x ^ 2 ^ (j + 1)) (V j) μ)
    (h : ∀ j, ∫ x in V (j + 1), u x ^ 2 ^ (j + 2) ∂μ ≤
      K * D ^ j * (∫ x in V j, u x ^ 2 ^ (j + 1) ∂μ) ^ 2) :
    ∀ᵐ x ∂μ.restrict U, u x ≤ √(K * D * ∫ x in V 0, u x ^ 2 ∂μ) := by
  set B := K * D * ∫ x in V 0, u x ^ 2 ∂μ with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∫ x in V 0, u x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    positivity
  have hj : ∀ j, ∫ x in U, u x ^ 2 ^ (j + 1) ∂μ ≤ B ^ 2 ^ j := fun j => by
    refine (setIntegral_mono_set (hint j) (ae_of_all _ fun x => pow_nonneg (hu x) _)
      (LE.le.eventuallyLE (hU j))).trans ?_
    simpa [hB] using le_pow_of_sq_recursion (b := fun i => ∫ x in V i, u x ^ 2 ^ (i + 1) ∂μ)
      hK hD (fun i => integral_nonneg fun x => pow_nonneg (hu x) _) h j
  have hm : ∀ n : ℕ, μ.restrict U {x | √B + 1 / (n + 1) ≤ u x} = 0 := by
    intro n
    set s := √B + 1 / ((n : ℝ) + 1) with hs
    have hs0 : 0 < s := by positivity
    have hBs : B < s ^ 2 := by
      nlinarith [Real.sq_sqrt hB0, Real.sqrt_nonneg B,
        show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    set m := μ.restrict U {x | s ≤ u x}
    have hle : ∀ j, m ≤ ENNReal.ofReal ((B / s ^ 2) ^ 2 ^ j) := fun j => by
      have hpow : {x | s ≤ u x} ⊆ {x | s ^ 2 ^ (j + 1) ≤ u x ^ 2 ^ (j + 1)} :=
        fun x hx => pow_le_pow_left₀ hs0.le hx _
      have hI : Integrable (fun x => u x ^ 2 ^ (j + 1)) (μ.restrict U) :=
        ((hint j).mono_set (hU j))
      have hfin := hI.measure_norm_ge_lt_top (pow_pos hs0 (2 ^ (j + 1)))
      have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => pow_nonneg (hu x) _)
        hI (s ^ 2 ^ (j + 1))).trans (hj j)
      have hset : {x | s ^ 2 ^ (j + 1) ≤ ‖u x ^ 2 ^ (j + 1)‖} =
          {x | s ^ 2 ^ (j + 1) ≤ u x ^ 2 ^ (j + 1)} := by
        simp [abs_of_nonneg (hu _)]
      rw [hset] at hfin
      refine (measure_mono hpow).trans ?_
      rw [← ENNReal.ofReal_toReal hfin.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_pow, ← pow_mul, ← pow_succ', le_div_iff₀ (by positivity)]
      rw [Measure.real] at hmk
      linarith [mul_comm (s ^ 2 ^ (j + 1))
        (μ.restrict U {x | s ^ 2 ^ (j + 1) ≤ u x ^ 2 ^ (j + 1)}).toReal]
    have hlim : Tendsto (fun j => ENNReal.ofReal ((B / s ^ 2) ^ 2 ^ j)) atTop
        (nhds (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (by positivity)).2 hBs)).comp
          (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_two)))
    rw [ENNReal.ofReal_zero] at hlim
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (Eventually.of_forall hle))
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hm)
  simp only [Set.mem_ofPred_eq, not_le] at hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
  exact Set.mem_iUnion.2 ⟨n, by simp only [Set.mem_ofPred_eq]; linarith⟩

end FarTopology.InstantonClosed
