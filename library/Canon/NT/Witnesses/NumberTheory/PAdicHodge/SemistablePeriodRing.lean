import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Sanity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

open Filter Topology

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.SemistablePeriodRing

section Valuation

variable (p : ℕ) [hp : Fact p.Prime]

open scoped Classical in
/-- The `p`-adic valuation of `ℚ_p` with values in `ℚ ∪ {∞}`. -/
def padicValQ (x : ℚ_[p]) : WithTop ℚ := if x = 0 then ⊤ else ((x.valuation : ℚ) : WithTop ℚ)

/-- The `p`-adic valuation `v_p : ℚ_p → ℚ ∪ {∞}` as an additive valuation. -/
def padicAddValuationQ : AddValuation ℚ_[p] (WithTop ℚ) :=
  AddValuation.of (padicValQ p) (by simp [padicValQ]) (by simp [padicValQ])
    (fun x y ↦ by
      simp only [padicValQ]
      by_cases hxy : x + y = 0
      · rw [if_pos hxy]; exact le_top
      by_cases hx : x = 0
      · subst hx; rw [zero_add, if_pos rfl]; exact min_le_right _ _
      by_cases hy : y = 0
      · subst hy; rw [add_zero, if_pos rfl]; exact min_le_left _ _
      rw [if_neg hx, if_neg hy, if_neg hxy, ← WithTop.coe_min, WithTop.coe_le_coe]
      have h := Padic.le_valuation_add hxy
      rcases min_choice x.valuation y.valuation with hm | hm <;> rw [hm] at h
      · exact min_le_of_left_le (by exact_mod_cast h)
      · exact min_le_of_right_le (by exact_mod_cast h))
    (fun x y ↦ by
      simp only [padicValQ]
      by_cases hx : x = 0
      · subst hx; simp
      by_cases hy : y = 0
      · subst hy; simp
      rw [if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), Padic.valuation_mul hx hy]
      push_cast
      rfl)

/-- The `p`-adic valuation on `K̄ = ℚ_p` (`v(p) = 1`, valuation ring `ℤ_p`) as a `KbarValuation`.
-/
def padicKbarValuation : PAdicHodge.KbarValuation p ℚ_[p] where
  toAddValuation := padicAddValuationQ p
  nonneg_iff x := by
    by_cases hx : x = 0
    · subst hx; simp [padicAddValuationQ]
    simp only [padicAddValuationQ, AddValuation.of_apply, padicValQ, if_neg hx]
    rw [Padic.norm_le_one_iff_val_nonneg, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact_mod_cast Iff.rfl

end Valuation

section Series

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `k`-th term `(-1)^k z^(k+1)/(k+1)` of `log(1+z)`. -/
def logTerm (z : ℚ_[p]) (k : ℕ) : ℚ_[p] := (-1) ^ k * z ^ (k + 1) / ((k : ℚ_[p]) + 1)

/-- The series `log(1+z) = Σ (-1)^k z^(k+1)/(k+1)`. -/
def logSeries (z : ℚ_[p]) : ℚ_[p] := ∑' k, logTerm z k

theorem norm_natCast_inv_le (m : ℕ) (hm : 0 < m) : ‖(m : ℚ_[p])‖⁻¹ ≤ m := by
  have hne : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast, ← zpow_neg, neg_neg,
    zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hm pow_padicValNat_dvd

theorem norm_le_inv_of_lt_one {z : ℚ_[p]} (hz : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one z (-1)).mpr (by simpa using hz)
  simpa using this

theorem sq_le_two_mul_two_pow (m : ℕ) : m ^ 2 ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases (show m ≤ 2 ∨ 3 ≤ m by omega) with h | h
    · interval_cases m <;> norm_num
    · calc (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        _ ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * (2 * 2 ^ m) := by omega
        _ = 2 * 2 ^ (m + 1) := by ring

theorem sq_le_two_mul_pow (m : ℕ) : ((m : ℝ)) ^ 2 ≤ 2 * (p : ℝ) ^ m := by
  have h1 : ((m : ℝ)) ^ 2 ≤ 2 * 2 ^ m := by exact_mod_cast sq_le_two_mul_two_pow m
  have h2 : (2 : ℝ) ^ m ≤ (p : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.out.two_le) m
  linarith

theorem norm_logTerm_le {z : ℚ_[p]} (hz : ‖z‖ < 1) (k : ℕ) :
    ‖logTerm z k‖ ≤ (k + 1) / (p : ℝ) ^ (k + 1) := by
  have hk : ((k : ℚ_[p]) + 1) = ((k + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
  rw [logTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hk,
    div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine mul_le_mul (by exact_mod_cast norm_natCast_inv_le (k + 1) k.succ_pos) ?_
    (by positivity) (by positivity)
  rw [← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_inv_of_lt_one hz) _

theorem norm_logTerm_le' {z : ℚ_[p]} (hz : ‖z‖ < 1) (k : ℕ) :
    ‖logTerm z k‖ ≤ 2 / (k + 1) := by
  refine (norm_logTerm_le hz k).trans ?_
  have hp0 : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have := sq_le_two_mul_pow (p := p) (k + 1)
  push_cast at this
  rw [div_le_div_iff₀ hp0 (by positivity)]
  nlinarith

theorem summable_logTerm {z : ℚ_[p]} (hz : ‖z‖ < 1) : Summable (logTerm z) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (norm_logTerm_le' hz) ?_
  have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun k => ?_
  simp

theorem logSeries_zero : logSeries (0 : ℚ_[p]) = 0 := by
  simp [logSeries, logTerm]

end Series

section Limit

variable {p : ℕ} [hp : Fact p.Prime]

theorem choose_succ_mul (N k : ℕ) : (N.choose (k + 2) : ℚ_[p]) * ((k : ℚ_[p]) + 2) =
    N.choose (k + 1) * ((N : ℚ_[p]) - (k + 1)) := by
  rcases le_or_gt (k + 1) N with h | h
  · have := Nat.choose_succ_right_eq N (k + 1)
    have h' : ((N - (k + 1) : ℕ) : ℚ_[p]) = (N : ℚ_[p]) - (k + 1) := by push_cast [h]; ring
    rw [← h']
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- `C(N, k+1) = N/(k+1) · (-1)^k ∏_{j<k} (1 - N/(j+1))`. -/
theorem choose_eq_prod (N k : ℕ) : (N.choose (k + 1) : ℚ_[p]) =
    N / ((k : ℚ_[p]) + 1) * ((-1) ^ k * ∏ j ∈ Finset.range k, (1 - (N : ℚ_[p]) / (j + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : ((k : ℚ_[p]) + 2) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
    have h1 : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have := choose_succ_mul (p := p) N k
    rw [ih] at this
    rw [eq_div_of_mul_eq h2 this, Finset.prod_range_succ]
    generalize ∏ j ∈ Finset.range k, (1 - (N : ℚ_[p]) / (j + 1)) = P
    push_cast
    rw [show ((k : ℚ_[p]) + 1 + 1) = k + 2 by ring]
    field_simp
    ring

/-- `((1+z)^N - 1)/N`. -/
def powQuot (N : ℕ) (z : ℚ_[p]) : ℚ_[p] := ((1 + z) ^ N - 1) / N

theorem hasSum_powQuot (N : ℕ) (z : ℚ_[p]) :
    HasSum (fun k => (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1)) (powQuot N z) := by
  have hfin : ∀ k ∉ Finset.range N, (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h : HasSum (fun k => (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1))
      (∑ k ∈ Finset.range N, (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1)) :=
    hasSum_sum_of_ne_finset_zero hfin
  convert h using 1
  rw [powQuot, add_comm, add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem choose_div_mul_pow (N : ℕ) (hN : N ≠ 0) (z : ℚ_[p]) (k : ℕ) :
    (N.choose (k + 1) : ℚ_[p]) / N * z ^ (k + 1) =
      logTerm z k * ∏ j ∈ Finset.range k, (1 - (N : ℚ_[p]) / (j + 1)) := by
  have hN' : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hk : ((k : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [choose_eq_prod, logTerm]
  field_simp

theorem norm_prod_one_sub_sub_one_le (k : ℕ) (a : ℕ → ℚ_[p]) {C : ℝ} (hC0 : 0 ≤ C)
    (hC1 : C ≤ 1) (ha : ∀ j < k, ‖a j‖ ≤ C) :
    ‖∏ j ∈ Finset.range k, (1 - a j) - 1‖ ≤ C := by
  induction k with
  | zero => simpa using hC0
  | succ k ih =>
    have ih' := ih fun j hj => ha j (by omega)
    have hX : ‖∏ j ∈ Finset.range k, (1 - a j)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (∏ j ∈ Finset.range k, (1 - a j) - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (ih'.trans hC1) le_rfl)
    rw [Finset.prod_range_succ, show ∀ X : ℚ_[p], X * (1 - a k) - 1 = (X - 1) + -(X * a k) from
      fun X => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih' ?_)
    rw [norm_neg, norm_mul]
    calc _ ≤ 1 * C := mul_le_mul hX (ha k (by omega)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C

theorem norm_powQuot_sub_logSeries_le {z : ℚ_[p]} (hz : ‖z‖ < 1) (n : ℕ) :
    ‖powQuot (p ^ n) z - logSeries z‖ ≤ 2 / (p : ℝ) ^ n := by
  have hN : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hNpos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hsum := (hasSum_powQuot (p ^ n) z).sub (summable_logTerm hz).hasSum
  rw [logSeries, ← hsum.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rw [choose_div_mul_pow _ hN z k, ← mul_sub_one, norm_mul]
  have hNnorm : ‖((p ^ n : ℕ) : ℚ_[p])‖ = ((p : ℝ) ^ n)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  have hsq := sq_le_two_mul_pow (p := p) (k + 1)
  push_cast at hsq
  have hPk : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by positivity
  rcases lt_or_ge k (p ^ n) with hk | hk
  · have hC : ‖∏ j ∈ Finset.range k, (1 - ((p ^ n : ℕ) : ℚ_[p]) / (j + 1)) - 1‖ ≤
        k / (p : ℝ) ^ n := by
      refine norm_prod_one_sub_sub_one_le k _ (by positivity) ?_ fun j hj => ?_
      · rw [div_le_one hNpos]
        exact_mod_cast hk.le
      · have hj1 : ((j : ℚ_[p]) + 1) = ((j + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
        rw [norm_div, hNnorm, hj1, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ((norm_natCast_inv_le _ j.succ_pos).trans
          (by exact_mod_cast Nat.succ_le_of_lt hj)) hNpos.le
    calc _ ≤ (k + 1) / (p : ℝ) ^ (k + 1) * (k / (p : ℝ) ^ n) :=
          mul_le_mul (norm_logTerm_le hz k) hC (norm_nonneg _) (by positivity)
      _ = ((k + 1) * k / (p : ℝ) ^ (k + 1)) * (1 / (p : ℝ) ^ n) := by ring
      _ ≤ 2 * (1 / (p : ℝ) ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hPk]
          nlinarith
      _ = 2 / (p : ℝ) ^ n := by ring
  · have h0 : ∏ j ∈ Finset.range k, (1 - ((p ^ n : ℕ) : ℚ_[p]) / (j + 1)) = 0 := by
      refine Finset.prod_eq_zero (i := p ^ n - 1) (Finset.mem_range.mpr (by omega)) ?_
      have hc : (((p ^ n - 1 : ℕ) : ℚ_[p]) + 1) = ((p ^ n : ℕ) : ℚ_[p]) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)]
      rw [hc, div_self (Nat.cast_ne_zero.mpr hN), sub_self]
    rw [h0, zero_sub, norm_neg, norm_one, mul_one]
    refine (norm_logTerm_le' hz k).trans ?_
    have : ((p ^ n : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at this
    exact div_le_div_of_nonneg_left (by norm_num) hNpos (by linarith)

theorem tendsto_powQuot {z : ℚ_[p]} (hz : ‖z‖ < 1) :
    Tendsto (fun n => powQuot (p ^ n) z) atTop (𝓝 (logSeries z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_powQuot_sub_logSeries_le hz n) ?_
  have : Tendsto (fun n : ℕ => ((p : ℝ) ^ n)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.out.one_lt)
  exact tendsto_const_nhds.div_atTop this

/-- `log((1+a)(1+b)) = log(1+a) + log(1+b)` on the open unit disc. -/
theorem logSeries_add_add_mul {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    logSeries (a + b + a * b) = logSeries a + logSeries b := by
  have hab : ‖a + b + a * b‖ < 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)) ?_)
    rw [norm_mul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hp0 : Tendsto (fun n : ℕ => ((p ^ n : ℕ) : ℚ_[p])) atTop (𝓝 0) := by
    simp only [Nat.cast_pow]
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have key : ∀ n, powQuot (p ^ n) (a + b + a * b) = powQuot (p ^ n) a + powQuot (p ^ n) b +
      ((p ^ n : ℕ) : ℚ_[p]) * (powQuot (p ^ n) a * powQuot (p ^ n) b) := by
    intro n
    have hN : ((p ^ n : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)
    simp only [powQuot]
    rw [show 1 + (a + b + a * b) = (1 + a) * (1 + b) by ring, mul_pow]
    field_simp
    ring
  have hlim := ((tendsto_powQuot ha).add (tendsto_powQuot hb)).add
    (hp0.mul ((tendsto_powQuot ha).mul (tendsto_powQuot hb)))
  rw [zero_mul, add_zero] at hlim
  exact tendsto_nhds_unique (tendsto_powQuot hab) (hlim.congr fun n => (key n).symm)

end Limit

section Two

/-- The unit part `x 2^(-v(x))` of `x ∈ ℚ₂`. -/
def unitPart (x : ℚ_[2]) : ℚ_[2] := x * (2 : ℚ_[2]) ^ (-x.valuation)

theorem norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 2)

theorem norm_unitPart {x : ℚ_[2]} (hx : x ≠ 0) : ‖unitPart x‖ = 1 := by
  rw [unitPart, norm_mul, norm_zpow, Padic.norm_eq_zpow_neg_valuation hx, norm_two, inv_zpow',
    neg_neg, Nat.cast_ofNat, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]

/-- A unit of `ℤ₂` is `≡ 1 mod 2`. -/
theorem norm_sub_one_lt_one {u : ℚ_[2]} (hu : ‖u‖ = 1) : ‖u - 1‖ < 1 := by
  let v : ℤ_[2] := ⟨u, hu.le⟩
  have hvu : (v : ℚ_[2]) = u := rfl
  obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range v
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem
  interval_cases n
  · have : ‖v - ((0 : ℕ) : ℤ_[2])‖ = 1 := by
      rw [Nat.cast_zero, sub_zero, PadicInt.norm_def, hvu]
      exact hu
    linarith
  · have : ‖u - 1‖ = ‖v - ((1 : ℕ) : ℤ_[2])‖ := by
      rw [Nat.cast_one, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, hvu]
    rw [this]
    exact hmem

theorem unitPart_mul {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitPart (x * y) = unitPart x * unitPart y := by
  rw [unitPart, unitPart, unitPart, Padic.valuation_mul hx hy, neg_add,
    zpow_add₀ (by norm_num)]
  ring

theorem unitPart_of_norm_eq_one {x : ℚ_[2]} (hx : ‖x‖ = 1) : unitPart x = x := by
  have h1 := (Padic.norm_le_one_iff_val_nonneg x).mp hx.le
  have h2 := (Padic.norm_le_one_iff_val_nonneg x⁻¹).mp (by rw [norm_inv, hx, inv_one])
  rw [Padic.valuation_inv] at h2
  rw [unitPart, show x.valuation = 0 by omega, neg_zero, zpow_zero, mul_one]

/-- The `2`-adic logarithm `log x = log(1 + (x 2^(-v(x)) - 1))` (so `log 2 = 0`). -/
def log2 (x : ℚ_[2]) : ℚ_[2] := logSeries (unitPart x - 1)

theorem log2_mul {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y := by
  have hu := norm_sub_one_lt_one (norm_unitPart hx)
  have hv := norm_sub_one_lt_one (norm_unitPart hy)
  rw [log2, log2, log2, ← logSeries_add_add_mul hu hv, unitPart_mul hx hy]
  congr 1
  ring

theorem log2_one : log2 1 = 0 := by
  rw [log2, unitPart_of_norm_eq_one norm_one, sub_self, logSeries_zero]

/-- The `2`-adic logarithm (`log 2 = 0`) as a `GaloisLogarithm` for `Aut(ℚ₂/ℚ₂)`. -/
def galoisLog : PAdicHodge.GaloisLogarithm 2 ℚ_[2] (ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]) where
  toFun := log2
  map_mul _ _ hx hy := log2_mul hx hy
  map_smul g x := by
    have h : ∀ y : ℚ_[2], g • y = y := fun y => by
      rw [AlgEquiv.smul_def]
      simpa using g.commutes y
    rw [h, h]
  hasSum x hx := by
    have hx1 : ‖x‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
        (by rw [norm_one]; exact hx.ne)
      rwa [sub_add_cancel, norm_one, max_eq_right hx.le] at this
    show HasSum _ (logSeries (unitPart x - 1))
    rw [unitPart_of_norm_eq_one hx1]
    exact (summable_logTerm hx).hasSum

end Two

section Concrete

open ComplementaryLemmas.PeriodExample

attribute [local instance] SemistablePeriodRingSanity.affTopology
  SemistablePeriodRingSanity.affTrivAction

/-- The `2`-adic valuation `v_2` on `K̄ = ℚ₂` (`v(2) = 1`, valuation ring `ℤ₂ = {‖x‖ ≤ 1}`) as a
`KbarValuation`, at the concrete prime `p = 2`. -/
def padicKbarValuationTwo : PAdicHodge.KbarValuation 2 ℚ_[2] := padicKbarValuation 2

/-- The toy period data at the concrete prime `p = 2`: `G` the group of the signs and the affine
maps `x ↦ a x + c` of `ℤ₂`, `B_cris = ℚ₂((t))`, `B_dR = ℚ₂(s)((t))`, with `t ↦ a t` and
`s t ↦ s t + c t` for the affine map `x ↦ a x + c`. -/
def toyDataTwo : PAdicHodge.PeriodData 2 ℚ_[2] ℚ_[2] ℚ_[2] (SemistablePeriodRingSanity.Aff 2)
    (Cris 2) (DR 2) :=
  SemistablePeriodRingSanity.toyData 2

/-- The cocycle of period data is non-zero: otherwise `ℓ ∈ B_dR^G = K`, and `v_dR(ℓ) ≥ 1` gives
`ℓ = 0`, which is not transcendental over `B_cris`. -/
theorem exists_cocycle_ne_zero {p : ℕ} [Fact p.Prime] {K₀ K Kbar : Type*} {G : Type}
    {Bcris BdR : Type*} [Field K₀] [Field K] [NormedField Kbar] [Group G]
    [MulSemiringAction G Kbar] [CommRing Bcris] [Field BdR] [Algebra K₀ Bcris]
    [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
    (P : PAdicHodge.PeriodData p K₀ K Kbar G Bcris BdR) : ∃ g, P.cocycle g ≠ 0 := by
  by_contra h
  have hz : ∀ g, P.cocycle g = 0 := fun g ↦ by_contra fun hg ↦ h ⟨g, hg⟩
  obtain ⟨a, ha⟩ := (P.mem_range_iff_forall_actDR P.logQuot).2 fun g ↦ by
    rw [P.actDR_logQuot g, hz g, map_zero, add_zero]
  have ha0 : a = 0 := by
    by_contra h0
    have h3 := P.ord.map_mul (algebraMap K BdR a) (algebraMap K BdR a⁻¹)
    rw [← map_mul (algebraMap K BdR), mul_inv_cancel₀ h0, map_one (algebraMap K BdR),
      AddValuation.map_one, ha] at h3
    have h4 : (1 : WithTop ℤ) ≤ 0 :=
      (P.one_le_ord_logQuot.trans
        (le_add_of_nonneg_right (P.ord_algebraMap_nonneg a⁻¹))).trans_eq h3.symm
    have h5 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := h4
    exact absurd (WithTop.coe_le_coe.1 h5) (by norm_num)
  rw [ha0, map_zero] at ha
  haveI : Nontrivial Bcris := (algebraMap Bcris BdR).domain_nontrivial
  exact P.transcendental_logQuot
    ⟨Polynomial.X, Polynomial.X_ne_zero, (Polynomial.aeval_X _).trans ha.symm⟩

/-- The toy cocycle is non-zero. -/
theorem toyDataTwo_cocycle_ne_zero : ∃ g, toyDataTwo.cocycle g ≠ 0 :=
  exists_cocycle_ne_zero toyDataTwo

end Concrete

end NT.Witnesses.NumberTheory.PAdicHodge.SemistablePeriodRing
