/-
Fast subsequences of sequences that are Cauchy in a weighted `L^p` sense.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A subsequence that converges almost everywhere with an integrable majorant

* `Riemannian.Width.exists_subseq_ae_tendsto_dominated`: if the weighted integrals
  `∫ w ‖f j - f k‖ ^ p` are small for large `j`, `k`, a subsequence converges almost everywhere, in
  this weighted sense, and is dominated by an integrable function.
-/

open MeasureTheory Filter
open scoped Topology

namespace Riemannian.Width

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Type*} [NormedAddCommGroup F]
  [CompleteSpace F]

/-- A series of non-negative functions whose integrals are summable converges almost everywhere,
and its sum is integrable. -/
theorem integrable_tsum_of_nonneg {d : ℕ → X → ℝ} (hd : ∀ i, Integrable (d i) μ)
    (h0 : ∀ i x, 0 ≤ d i x) (hs : Summable fun i => ∫ x, d i x ∂μ) :
    Integrable (fun x => ∑' i, d i x) μ ∧ ∀ᵐ x ∂μ, Summable fun i => d i x := by
  have hm : ∀ i, AEMeasurable (fun x => ENNReal.ofReal (d i x)) μ := fun i =>
    (hd i).aemeasurable.ennreal_ofReal
  have hfin : ∫⁻ x, ∑' i, ENNReal.ofReal (d i x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [← fun i => ofReal_integral_eq_lintegral_ofReal (hd i) (Eventually.of_forall (h0 i))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (h0 i)) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ x ∂μ, Summable fun i => d i x := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
    have h1 := ENNReal.summable_toReal hx.ne
    simpa [ENNReal.toReal_ofReal (h0 _ x)] using h1
  have heq : ∀ᵐ x ∂μ, ∑' i, d i x = (∑' i, ENNReal.ofReal (d i x)).toReal := by
    filter_upwards [hae] with x hx
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => h0 i x) hx,
      ENNReal.toReal_ofReal (tsum_nonneg fun i => h0 i x)]
  exact ⟨(integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hfin).congr
    (heq.mono fun x h => h.symm), hae⟩

/-- A sequence whose weighted `L^p` distances tend to zero has a subsequence that converges almost
everywhere with an integrable majorant of the weighted powers. -/
theorem exists_subseq_ae_tendsto_dominated {f : ℕ → X → F} {w : X → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hw : ∀ x, 0 < w x) (hwm : AEStronglyMeasurable w μ)
    (hfm : ∀ k, AEStronglyMeasurable (f k) μ)
    (hint : ∀ k, Integrable (fun x => w x * ‖f k x‖ ^ p) μ)
    (hC : ∀ δ > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∫ x, w x * ‖f j x - f k x‖ ^ p ∂μ ≤ δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : X → F, AEStronglyMeasurable P μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (P x))) ∧
      (∃ g : X → ℝ, Integrable g μ ∧ (∀ x, 0 ≤ g x) ∧
        (∀ k, ∀ᵐ x ∂μ, w x * ‖f (φ k) x‖ ^ p ≤ g x) ∧ ∀ᵐ x ∂μ, w x * ‖P x‖ ^ p ≤ g x) ∧
      Tendsto (fun k => ∫ x, w x * ‖f (φ k) x - P x‖ ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  set q : ℝ := (2 : ℝ) ^ p
  have hq : 0 < q := Real.rpow_pos_of_pos two_pos _
  choose N hN using fun i : ℕ => hC ((1 / (2 * q)) ^ i) (by positivity)
  set φ : ℕ → ℕ := fun i => Nat.recOn i (N 0) fun j r => max (r + 1) (N (j + 1))
  have hφN : ∀ i, N i ≤ φ i := fun i => by
    cases i with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_of_succ_le (le_max_left _ _)
  have hpow : ∀ x : ℝ, 0 ≤ x → ∀ y, 0 ≤ y → (x + y) ^ p ≤ q * (x ^ p + y ^ p) := by
    intro x hx y hy
    calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by positivity)
          (by linarith [le_max_left x y, le_max_right x y]) hp0.le
      _ = q * max x y ^ p := Real.mul_rpow two_pos.le (le_max_of_le_left hx)
      _ ≤ q * (x ^ p + y ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ hq.le
          rcases max_cases x y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
          · exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)
          · exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  have hsub : ∀ i k, Integrable (fun x => w x * ‖f i x - f k x‖ ^ p) μ := fun i k => by
    refine (((hint i).add (hint k)).const_mul q).mono'
      (hwm.mul (((hfm i).sub (hfm k)).norm.aemeasurable.pow_const p).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    have h0 := (hw x).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc w x * ‖f i x - f k x‖ ^ p ≤ w x * (q * (‖f i x‖ ^ p + ‖f k x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _)
            hp0.le).trans (hpow _ (norm_nonneg _) _ (norm_nonneg _))) h0
      _ = _ := by simp only [Pi.add_apply]; ring
  set d : ℕ → X → ℝ := fun i x => w x * ‖f (φ (i + 1)) x - f (φ i) x‖ ^ p
  have hd0 : ∀ i x, 0 ≤ d i x := fun i x => mul_nonneg (hw x).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : Summable fun i => ∫ x, q ^ i * d i x ∂μ := by
    refine Summable.of_nonneg_of_le
      (fun i => integral_nonneg fun x => mul_nonneg (pow_nonneg hq.le i) (hd0 i x)) (fun i => ?_)
      summable_geometric_two
    rw [integral_const_mul]
    calc q ^ i * ∫ x, d i x ∂μ ≤ q ^ i * (1 / (2 * q)) ^ i := mul_le_mul_of_nonneg_left
          (hN i _ ((hφN i).trans (hφ (Nat.lt_succ_self i)).le) _ (hφN i)) (pow_nonneg hq.le i)
      _ = (1 / 2) ^ i := by rw [← mul_pow]; congr 1; field_simp
  set H : X → ℝ := fun x => ∑' i, q ^ i * d i x
  have hH0 : ∀ x, 0 ≤ H x := fun x => tsum_nonneg fun i => mul_nonneg (pow_nonneg hq.le i) (hd0 i x)
  obtain ⟨hHi, hHae⟩ := integrable_tsum_of_nonneg (fun i => (hsub _ _).const_mul (q ^ i))
    (fun i x => mul_nonneg (pow_nonneg hq.le i) (hd0 i x)) hsum
  -- pointwise geometric bound of the steps
  have hstep : ∀ᵐ x ∂μ, ∀ i, dist (f (φ i) x) (f (φ (i + 1)) x) ≤
      (H x / w x) ^ (1 / p) * (1 / 2) ^ i := by
    filter_upwards [hHae] with x hx i
    have h1 : q ^ i * d i x ≤ H x :=
      hx.le_tsum i fun j _ => mul_nonneg (pow_nonneg hq.le j) (hd0 j x)
    rw [dist_comm, dist_eq_norm]
    set s := ‖f (φ (i + 1)) x - f (φ i) x‖
    have hs : 0 ≤ s := norm_nonneg _
    have h2 : ((2 : ℝ) ^ i * s) ^ p ≤ H x / w x := by
      rw [le_div_iff₀ (hw x), Real.mul_rpow (by positivity) hs, ← Real.rpow_natCast 2 i,
        ← Real.rpow_mul two_pos.le, mul_comm (i : ℝ) p, Real.rpow_mul two_pos.le,
        Real.rpow_natCast]
      calc _ = q ^ i * d i x := by simp only [d, q, s]; ring
        _ ≤ _ := h1
    have h3 : (2 : ℝ) ^ i * s ≤ (H x / w x) ^ (1 / p) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) p) h2
        (show (0 : ℝ) ≤ 1 / p by positivity)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at this
    calc s = (2 : ℝ) ^ i * s * (1 / 2) ^ i := by
          rw [one_div, inv_pow, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hcau : ∀ᵐ x ∂μ, ∃ y, Tendsto (fun k => f (φ k) x) atTop (𝓝 y) := by
    filter_upwards [hstep] with x hx
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) _ one_half_lt_one hx)
  obtain ⟨P, hPm, hP⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (fun k => hfm (φ k)) hcau
  set g : X → ℝ := fun x => q ^ 2 * (q * (w x * ‖f (φ 0) x‖ ^ p + H x))
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := hH0 x
    have := (hw x).le
    positivity
  have hgi : Integrable g μ := (((hint _).add hHi).const_mul q).const_mul (q ^ 2)
  have hbd : ∀ᵐ x ∂μ, (∀ k, w x * ‖f (φ k) x‖ ^ p ≤ g x) ∧ w x * ‖P x‖ ^ p ≤ g x := by
    filter_upwards [hstep, hP] with x hx hPx
    set A := (H x / w x) ^ (1 / p)
    have hA : 0 ≤ A := Real.rpow_nonneg (div_nonneg (hH0 x) (hw x).le) _
    have h0 : ∀ k, ‖f (φ k) x‖ ≤ ‖f (φ 0) x‖ + 2 * A := fun k => by
      have h1 : dist (f (φ 0) x) (f (φ k) x) ≤ ∑ i ∈ Finset.range k, A * (1 / 2 : ℝ) ^ i :=
        dist_le_range_sum_of_dist_le (f := fun k => f (φ k) x) k fun {i} _ => hx i
      have h2 : ∑ i ∈ Finset.range k, A * (1 / 2 : ℝ) ^ i ≤ 2 * A := by
        rw [← Finset.mul_sum, mul_comm 2 A]
        exact mul_le_mul_of_nonneg_left (sum_geometric_two_le k) hA
      rw [dist_comm, dist_eq_norm] at h1
      linarith [norm_sub_norm_le (f (φ k) x) (f (φ 0) x)]
    have hT : ∀ y : F, ‖y‖ ≤ ‖f (φ 0) x‖ + 2 * A → w x * ‖y‖ ^ p ≤ g x := by
      intro y hy
      have h1 := (Real.rpow_le_rpow (norm_nonneg y) hy hp0.le).trans
        (hpow _ (norm_nonneg _) _ (by positivity))
      rw [Real.mul_rpow two_pos.le hA, ← Real.rpow_mul (div_nonneg (hH0 x) (hw x).le),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at h1
      have hq1 : 1 ≤ q := Real.one_le_rpow one_le_two hp0.le
      calc w x * ‖y‖ ^ p ≤ w x * (q * (‖f (φ 0) x‖ ^ p + q * (H x / w x))) :=
            mul_le_mul_of_nonneg_left h1 (hw x).le
        _ = q * (w x * ‖f (φ 0) x‖ ^ p) + q ^ 2 * H x := by field_simp [(hw x).ne']
        _ ≤ g x := by
            have h2 : 0 ≤ w x * ‖f (φ 0) x‖ ^ p :=
              mul_nonneg (hw x).le (Real.rpow_nonneg (norm_nonneg _) _)
            have h3 : q ≤ q ^ 2 * q := le_mul_of_one_le_left hq.le (one_le_pow₀ hq1)
            have h4 : q ^ 2 ≤ q ^ 2 * q := le_mul_of_one_le_right (sq_nonneg q) hq1
            simp only [g]
            nlinarith [mul_le_mul_of_nonneg_right h3 h2, mul_le_mul_of_nonneg_right h4 (hH0 x)]
    exact ⟨fun k => hT _ (h0 k), hT _ (le_of_tendsto' hPx.norm h0)⟩
  refine ⟨φ, hφ, P, hPm.aestronglyMeasurable, hP,
    ⟨g, hgi, hg0, fun k => hbd.mono fun x h => h.1 k, hbd.mono fun x h => h.2⟩, ?_⟩
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun x => 2 * q * g x)
    (fun k => hwm.mul (((hfm _).sub hPm.aestronglyMeasurable).norm.aemeasurable.pow_const
      p).aestronglyMeasurable) (hgi.const_mul _) (fun k => ?_) ?_
  · filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hw x).le (Real.rpow_nonneg (norm_nonneg _) _))]
    calc w x * ‖f (φ k) x - P x‖ ^ p ≤ w x * (q * (‖f (φ k) x‖ ^ p + ‖P x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _)
            hp0.le).trans (hpow _ (norm_nonneg _) _ (norm_nonneg _))) (hw x).le
      _ = q * (w x * ‖f (φ k) x‖ ^ p + w x * ‖P x‖ ^ p) := by ring
      _ ≤ q * (g x + g x) := mul_le_mul_of_nonneg_left (add_le_add (hx.1 k) hx.2) hq.le
      _ = _ := by ring
  · filter_upwards [hP] with x hx
    have h1 : Tendsto (fun k => ‖f (φ k) x - P x‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hx
    simpa [Real.zero_rpow hp0.ne'] using (h1.rpow_const (Or.inr hp0.le)).const_mul (w x)

end Riemannian.Width
