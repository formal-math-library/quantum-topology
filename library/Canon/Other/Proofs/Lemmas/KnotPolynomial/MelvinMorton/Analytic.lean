import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Expansion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The cut state sums at `A = exp (θ / 4N)`

For small `θ` the cut state sum in colour `N` at `A = exp (θ / 4N)` tends to a unit times the
inverse of `det (1 - M)`, `M` the matrix of the crossings at `Z = exp (θ / 4)` with a zero column
at the cut. The weights decrease geometrically in the labels, uniformly in `N`, and the sum of
their limits is the master sum, evaluated through a series in an auxiliary variable that counts
the steps down of the lower strands.
-/

noncomputable section

open Finset Filter Topology

namespace Canon.MelvinMorton

open Canon.FiniteType.WKnot (masterTerm)

section Master

variable {C : Type*} [Fintype C] [DecidableEq C] {σ : Equiv.Perm (C × Bool)} {v₀ : C × Bool}
  (p q r : C → ℂ)

/-- If the master terms of the crossing matrix are summable, their sum is inverse to the
determinant. -/
theorem det_mul_tsum_masterTerm (hcyc : ∀ v, ∃ k, σ^[k] v₀ = v)
    (hsum : Summable fun l => ‖masterTerm ((crossingMatrix σ p q r).updateCol v₀ 0) l‖) :
    (1 - (crossingMatrix σ p q r).updateCol v₀ 0).det *
      ∑' l, masterTerm ((crossingMatrix σ p q r).updateCol v₀ 0) l = 1 := by
  set M := (crossingMatrix σ p q r).updateCol v₀ 0
  set Mp : Matrix (C × Bool) (C × Bool) (Polynomial ℂ) :=
    (crossingMatrix σ (Polynomial.C ∘ p) (Polynomial.C ∘ q)
      (fun c => Polynomial.C (r c) * Polynomial.X)).updateCol v₀ 0 with hMp
  set coe := Polynomial.coeToPowerSeries.ringHom (R := ℂ)
  set Ms := Mp.map coe with hMs
  let steps : (C × Bool → ℕ) → ℕ := fun l => ∑ c, (l (σ (c, true)) - l (c, true))
  have hMs' : Ms = (crossingMatrix σ (PowerSeries.C ∘ p) (PowerSeries.C ∘ q)
      (fun c => PowerSeries.C (r c) * PowerSeries.X)).updateCol v₀ 0 := by
    rw [hMs, hMp, map_crossingMatrix_updateCol]
    congr 1
    congr 1 <;> funext c <;> simp [coe]
  have hterm : ∀ l, masterTerm Ms l = PowerSeries.C (masterTerm M l) *
      PowerSeries.X ^ steps l := fun l => by
    rw [hMs', masterTerm_updateCol_zero, masterTerm_updateCol_zero, masterTerm_crossingMatrix,
      masterTerm_crossingMatrix]
    by_cases h0 : l v₀ = 0
    · rw [if_pos h0, if_pos h0, map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun c _ => ?_
      split_ifs
      · simp only [Function.comp_apply, map_mul, map_pow, map_natCast, mul_pow]
        ring
      · simp
    · simp [h0]
  obtain ⟨rank, hrank, hM⟩ := exists_rank_crossingMatrix (σ := σ) (v₀ := v₀)
    (p := PowerSeries.C ∘ p) (q := PowerSeries.C ∘ q)
    (r := fun c => PowerSeries.C (r c) * PowerSeries.X) hcyc (fun c => by simp)
  rw [← hMs'] at hM
  set P := (1 - Ms).det
  have hP : PowerSeries.constantCoeff P = ((1 : ℂˣ) : ℂ) := by
    rw [constantCoeff_det_one_sub hM]; rfl
  set F := P.invOfUnit 1
  have hPF : P * F = 1 := PowerSeries.mul_invOfUnit _ _ hP
  set V := Fintype.card (C × Bool)
  classical
  have hfib : ∀ d, ∑' b : steps ⁻¹' {d}, masterTerm M b = PowerSeries.coeff d F := fun d => by
    rw [tsum_subtype (steps ⁻¹' {d}), ← sum_coeff_masterTerm hrank hM (d := d)
      (K := (V + 1) * d + 1) (Nat.lt_succ_self _) hPF,
      tsum_eq_sum (s := Fintype.piFinset fun _ : C × Bool => range ((V + 1) * d + 1))]
    · refine sum_congr rfl fun l _ => ?_
      rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Set.indicator_apply]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_comm (a := d)]
      split_ifs <;> simp
    · intro l hl
      rw [Set.indicator_apply_eq_zero]
      intro hd
      simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hl
      obtain ⟨v, hv⟩ := hl
      have h := coeff_masterTerm_eq_zero hrank hM (d := d) (m := l)
        (Nat.lt_of_lt_of_le hv (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)))
      rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at h
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hd
      simpa [hd] using h
  have hS := (hsum.of_norm.hasSum).tsum_fiberwise steps
  have hSn : Summable fun d => ‖PowerSeries.coeff d F‖ := by
    refine Summable.of_nonneg_of_le (fun d => norm_nonneg _) (fun d => ?_)
      (hsum.hasSum.tsum_fiberwise steps).summable
    rw [← hfib]
    exact norm_tsum_le_tsum_norm (hsum.subtype _)
  have hPc : ∀ d, PowerSeries.coeff d P = (1 - Mp).det.coeff d := fun d => by
    rw [show P = coe (1 - Mp).det by rw [RingHom.map_det, map_sub, map_one]; rfl]
    exact Polynomial.coeff_coe _ _
  have hPsupp : ∀ d ∉ (1 - Mp).det.support, PowerSeries.coeff d P = 0 := fun d hd => by
    rwa [hPc, ← Polynomial.notMem_support_iff]
  have hPn : Summable fun d => ‖PowerSeries.coeff d P‖ :=
    summable_of_ne_finset_zero fun d hd => by rw [hPsupp d hd, norm_zero]
  have heval : (1 - M).det = ∑' d, PowerSeries.coeff d P := by
    have h := RingHom.map_det (Polynomial.evalRingHom (1 : ℂ)) (1 - Mp)
    rw [map_sub, map_one, RingHom.mapMatrix_apply, hMp, map_crossingMatrix_updateCol] at h
    have hM1 : (crossingMatrix σ (Polynomial.evalRingHom (1 : ℂ) ∘ Polynomial.C ∘ p)
        (Polynomial.evalRingHom (1 : ℂ) ∘ Polynomial.C ∘ q)
        (Polynomial.evalRingHom (1 : ℂ) ∘ fun c => Polynomial.C (r c) * Polynomial.X)).updateCol
          v₀ 0 = M := by
      simp only [M]
      congr 1
      congr 1 <;> funext c <;> simp
    rw [hM1] at h
    rw [← h, tsum_eq_sum hPsupp, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum,
      Polynomial.sum_def]
    exact sum_congr rfl fun d _ => by rw [one_pow, mul_one, hPc, hMp]
  rw [heval, ← hS.tsum_eq, tsum_congr hfib,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hPn hSn]
  simp only [← PowerSeries.coeff_mul, hPF, PowerSeries.coeff_one, tsum_ite_eq]

end Master

/-- The unit `exp t` of the complex numbers. -/
def expC (t : ℂ) : ℂˣ := Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t)

@[simp] theorem val_expC (t : ℂ) : (expC t : ℂ) = Complex.exp t := rfl

/-- The unit `exp (θ / 4N)`, the variable `A` of colour `N`. -/
abbrev colourRoot (θ : ℂ) (N : ℕ) : ℂˣ := expC (θ / (4 * N))

/-- The units `exp a` multiply by adding exponents. -/
theorem expC_mul (a b : ℂ) : expC a * expC b = expC (a + b) :=
  Units.ext (Complex.exp_add a b).symm

/-- An integral power of `exp a` is the exponential of the multiple. -/
theorem expC_zpow (a : ℂ) (n : ℤ) : expC a ^ n = expC (n * a) :=
  Units.ext (by simp [Complex.exp_int_mul])

/-- The unit `exp 0` is one. -/
theorem expC_zero : expC 0 = 1 := Units.ext Complex.exp_zero

section Bound

variable {N : ℕ} {θ : ℂ} (hN : N ≠ 0) (hθ : ‖θ‖ ≤ 1)

include hN in
/-- The exponent of a monomial in `A` and `Z`. -/
theorem norm_zpow_exponent_le {e m : ℤ} {c : ℕ} (h : |e * N + m| ≤ c * N) :
    ‖(e * N + m : ℂ) * (θ / (4 * (N : ℂ)))‖ ≤ c * ‖θ‖ / 4 := by
  have h' : ‖(e * N + m : ℂ)‖ ≤ c * N := by
    rw [show (e * N + m : ℂ) = ((e * N + m : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast]
    exact_mod_cast h
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
  calc _ ≤ (c * N : ℝ) * (‖θ‖ / (‖(4 : ℂ)‖ * N)) := by gcongr
    _ = _ := by
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      rw [Complex.norm_ofNat]
      field_simp

/-- A monomial in `Z = A ^ N` and `A` at `A = exp (θ / 4N)` is one exponential. -/
theorem val_zpow_mul_zpow (e m : ℤ) :
    (((colourRoot θ N ^ (N : ℤ)) ^ e * colourRoot θ N ^ m : ℂˣ) : ℂ) =
      Complex.exp ((e * N + m : ℂ) * (θ / (4 * (N : ℂ)))) := by
  rw [← zpow_mul, expC_zpow, expC_zpow, expC_mul, val_expC]
  congr 1
  push_cast
  ring

include hN hθ in
/-- A monomial in `Z` and `A` whose exponent is at most `c N` is bounded by `exp c`. -/
theorem norm_zpow_mul_zpow_le {e m : ℤ} {c : ℕ} (h : |e * N + m| ≤ c * N) :
    ‖(((colourRoot θ N ^ (N : ℤ)) ^ e * colourRoot θ N ^ m : ℂˣ) : ℂ)‖ ≤ Real.exp c := by
  rw [val_zpow_mul_zpow]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  refine (norm_zpow_exponent_le hN h).trans ?_
  have : (0 : ℝ) ≤ c := c.cast_nonneg
  nlinarith [norm_nonneg θ]

include hN hθ in
/-- The Gaussian binomials in `A²` of order at most `N` grow at most geometrically. -/
theorem norm_qBinom_le : ∀ n k : ℕ, n ≤ N →
    ‖qBinom (colourRoot θ N ^ 2) n k‖ ≤ (2 * Real.exp 2) ^ n
  | n, 0, _ => by
    have h : (1 : ℝ) ≤ 2 * Real.exp 2 := by
      nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)]
    simpa [qBinom] using one_le_pow₀ h (n := n)
  | 0, _ + 1, _ => by simp [qBinom]
  | n + 1, k + 1, hn => by
    rcases lt_or_ge n k with hlt | hle
    · rw [qBinom_eq_zero_of_lt _ (Nat.succ_lt_succ hlt), norm_zero]
      positivity
    · have h1 := norm_qBinom_le n (k + 1) (by omega)
      have h2 := norm_qBinom_le n k (by omega)
      have hb : ∀ e : ℤ, |e| ≤ N →
          ‖(((colourRoot θ N ^ 2) ^ e : ℂˣ) : ℂ)‖ ≤ Real.exp 2 := fun e he => by
        have := norm_zpow_mul_zpow_le (θ := θ) hN hθ (e := 0) (m := 2 * e) (c := 2)
          (by rw [zero_mul, zero_add, abs_mul]; norm_num; omega)
        rw [zpow_zero, one_mul, zpow_mul] at this
        exact_mod_cast this
      rw [qBinom, pow_succ (2 * Real.exp 2)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ Real.exp 2 * (2 * Real.exp 2) ^ n + Real.exp 2 * (2 * Real.exp 2) ^ n := by
            gcongr
            · exact hb _ (abs_le.2 ⟨by omega, by omega⟩)
            · exact hb _ (abs_le.2 ⟨by omega, by omega⟩)
        _ = _ := by ring

include hN hθ in
/-- A lowering factor is at most `2 ‖θ‖`. -/
theorem norm_loweringFactor_le (pos : Bool) {a i : ℕ} (hi : i ≤ a) (ha : a ≤ N) :
    ‖loweringFactor (colourRoot θ N) (colourRoot θ N ^ (N : ℤ)) pos a i‖ ≤ 2 * ‖θ‖ := by
  have hw : ∀ e m : ℤ, |e * N + m| ≤ (2 : ℕ) * N →
      ‖(((colourRoot θ N ^ (N : ℤ)) ^ e * colourRoot θ N ^ m : ℂˣ) : ℂ) - 1‖ ≤ ‖θ‖ :=
      fun e m h => by
    have hle := norm_zpow_exponent_le (θ := θ) hN h
    rw [val_zpow_mul_zpow]
    refine (Complex.norm_exp_sub_one_le ?_).trans ?_
    · push_cast at hle; linarith
    · push_cast at hle; linarith
  rw [loweringFactor, norm_mul, show ‖(if pos then (1 : ℂ) else -1)‖ = 1 by
    cases pos <;> simp, one_mul, ← sub_sub_sub_cancel_right _ _ (1 : ℂ)]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hw 2 (2 * ((i : ℤ) - a)) (abs_le.2 ⟨by omega, by omega⟩)
  have h2 := hw (-2) (-(2 * ((i : ℤ) - a))) (abs_le.2 ⟨by omega, by omega⟩)
  linarith

include hN hθ in
/-- An entry of a crossing is bounded geometrically in its labels, with a factor `2 ‖θ‖` for each
step down. -/
theorem norm_colourEntry_le (pos : Bool) {a b k : ℕ} (ha : a < N) (hb : b + k < N) (hk : k ≤ a) :
    ‖colourEntry (colourRoot θ N) (colourRoot θ N ^ (N : ℤ)) pos a b k‖ ≤
        (2 * Real.exp 11) ^ (a + b + 1) * (2 * ‖θ‖) ^ k := by
  rw [colourEntry, leadingUnit, ← zpow_mul, norm_mul, norm_mul, norm_prod]
  have h1 := norm_zpow_mul_zpow_le (θ := θ) hN hθ
    (e := (if pos then -2 else 2 : ℤ) * ((a : ℤ) + b + 1)) (m := entryShift pos a b k)
    (c := 9 * (a + b + 1)) (by
      have e1 : (a : ℤ) * b ≤ a * N := by
        exact_mod_cast Nat.mul_le_mul_left a (show b ≤ N by omega)
      have e2 : (k : ℤ) * (k - 1) ≤ a * N := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp; positivity
        · exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have e3 : ((a : ℤ) - k) * (b + k) ≤ a * N :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have e4 : ((a : ℤ) + b + 1) ≤ (a + b + 1) * N :=
        le_mul_of_one_le_right (by omega) (by omega)
      have e5 : 0 ≤ (k : ℤ) * (k - 1) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · exact mul_nonneg (by omega) (by omega)
      have e6 : 0 ≤ ((a : ℤ) - k) * (b + k) := mul_nonneg (by omega) (by omega)
      cases pos <;> simp only [entryShift, abs_le, Bool.false_eq_true, if_false, if_true] <;>
        push_cast <;> constructor <;> nlinarith)
  have h2 : ∏ i ∈ range k, ‖loweringFactor (colourRoot θ N)
      (colourRoot θ N ^ (N : ℤ)) pos a i‖ ≤ (2 * ‖θ‖) ^ k :=
    (prod_le_prod (fun i _ => norm_nonneg _) fun i hi =>
      norm_loweringFactor_le hN hθ pos ((Finset.mem_range.1 hi).le.trans hk) ha.le).trans_eq
        (by simp)
  have h3 := norm_qBinom_le (θ := θ) hN hθ a k ha.le
  calc _ ≤ Real.exp ((9 * (a + b + 1) : ℕ) : ℝ) * (2 * Real.exp 2) ^ a * (2 * ‖θ‖) ^ k := by
        gcongr
    _ ≤ _ := by
      gcongr
      rw [show ((9 * (a + b + 1) : ℕ) : ℝ) = ((a + b + 1 : ℕ) : ℝ) * 9 by push_cast; ring,
        Real.exp_nat_mul]
      calc Real.exp 9 ^ (a + b + 1) * (2 * Real.exp 2) ^ a
          ≤ Real.exp 9 ^ (a + b + 1) * (2 * Real.exp 2) ^ (a + b + 1) := by
            gcongr
            · nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)]
            · omega
        _ = _ := by
          rw [← mul_pow, show (11 : ℝ) = 9 + 2 by norm_num, Real.exp_add]
          ring

include hN hθ in
/-- The weight of an edge is bounded by a constant that depends on its turning alone. -/
theorem norm_edgeWeight_le (s : ℤ) {a : ℕ} (ha : a < N) :
    ‖edgeWeight (colourRoot θ N) (colourRoot θ N ^ (N : ℤ)) s a‖ ≤ Real.exp
        ((6 * s.natAbs : ℕ) : ℝ) := by
  refine norm_zpow_mul_zpow_le hN hθ ?_
  rw [show -(2 * s) * (N : ℤ) + 2 * s * (2 * a + 1) = 2 * s * (2 * a + 1 - N) by ring, abs_mul,
    abs_mul]
  have : |(2 * a + 1 - N : ℤ)| ≤ 3 * N := abs_le.2 ⟨by omega, by omega⟩
  calc |(2 : ℤ)| * |s| * |(2 * a + 1 - N : ℤ)| ≤ 2 * |s| * (3 * N) := by
        rw [abs_two]; gcongr
    _ = _ := by push_cast; rw [Int.abs_eq_natAbs]; ring

end Bound

section Limit

variable (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool)

/-- A monomial in `exp z` and `exp t` is continuous in the pair `(t, z)`. -/
theorem continuous_val_zpow_mul (e m : ℤ) :
    Continuous fun p : ℂ × ℂ => ((expC p.2 ^ e * expC p.1 ^ m : ℂˣ) : ℂ) := by
  simp only [expC_zpow, expC_mul, val_expC]
  fun_prop

/-- A Gaussian binomial in `exp (2 t)` is continuous. -/
theorem continuous_qBinom : ∀ n k : ℕ, Continuous fun p : ℂ × ℂ => qBinom (expC p.1 ^ 2) n k
  | _, 0 => by simpa [qBinom] using continuous_const
  | 0, _ + 1 => by simpa [qBinom] using continuous_const
  | n + 1, k + 1 => by
    have h := fun e : ℤ => continuous_val_zpow_mul 0 (2 * e)
    simp only [zpow_zero, one_mul, zpow_mul, zpow_two] at h
    simp only [qBinom, ← sq] at h ⊢
    exact ((h _).mul (continuous_qBinom n (k + 1))).add ((h _).mul (continuous_qBinom n k))

/-- A weight at `A = exp t` and `Z = exp z` is continuous in the pair `(t, z)`. -/
theorem continuous_colourStateWeight (l : (Fin D.numCrossings × Bool) → ℕ) :
    Continuous fun p : ℂ × ℂ => colourStateWeight D (expC p.1) (expC p.2) s v₀ l := by
  simp only [colourStateWeight, LinkDiagram.stateWeight]
  refine (continuous_finsetProd _ fun c _ => ?_).mul (continuous_finsetProd _ fun v _ => ?_)
  · unfold colourWeight
    split_ifs
    · unfold colourEntry leadingUnit loweringFactor
      refine ((?_ : Continuous _).mul (continuous_qBinom _ _)).mul
        (continuous_finsetProd _ fun i _ => ?_)
      · simp only [← zpow_mul]
        exact continuous_val_zpow_mul _ _
      · exact continuous_const.mul
          ((continuous_val_zpow_mul _ _).sub (continuous_val_zpow_mul _ _))
    · exact continuous_const
  · rcases eq_or_ne v v₀ with rfl | h
    · simpa using continuous_const
    · simp only [Function.update_of_ne h, edgeWeight]
      exact continuous_val_zpow_mul _ _

/-- The weights of the labellings in colour `N`, zero outside the box. -/
def boxWeight (θ : ℂ) (N : ℕ) (l : (Fin D.numCrossings × Bool) → ℕ) : ℂ :=
  if l ∈ cutBox D v₀ N then
    colourStateWeight D (expC (θ / (4 * N))) (expC (θ / (4 * N)) ^ (N : ℤ)) s v₀ l
  else 0

/-- The weight of a labelling in colour `N` at `θ` tends to its limit at `θ₀` as `N → ∞` and
`θ → θ₀` jointly. -/
theorem tendsto_boxWeight (θ₀ : ℂ) (l : (Fin D.numCrossings × Bool) → ℕ) :
    Tendsto (fun p : ℕ × ℂ => boxWeight D s v₀ p.2 p.1 l) (atTop ×ˢ 𝓝 θ₀)
      (𝓝 ((cutFactor D s v₀ (expC (θ₀ / 4)) : ℂ) *
        masterTerm ((leadingMatrix D (expC (θ₀ / 4))).updateCol v₀ 0) l)) := by
  rw [masterTerm_updateCol_zero]
  by_cases h0 : l v₀ = 0
  · rw [if_pos h0, ← colourStateWeight_one]
    have ht : Tendsto (fun p : ℕ × ℂ => p.2 / (4 * (p.1 : ℂ))) (atTop ×ˢ 𝓝 θ₀) (𝓝 0) := by
      have h := ((tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 θ₀)).div_const (4 : ℂ)).mul
        ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp tendsto_fst)
      simpa [div_mul_eq_div_div, div_eq_mul_inv, mul_comm, mul_left_comm] using h
    have h := ((continuous_colourStateWeight D s v₀ l).tendsto (0, θ₀ / 4)).comp
      (ht.prodMk_nhds (tendsto_snd.div_const (4 : ℂ)))
    rw [expC_zero] at h
    refine h.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (∑ v, l v))] with p hN
    rw [boxWeight, if_pos (mem_cutBox.2 ⟨fun v =>
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans_lt hN, h0⟩)]
    have : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Function.comp_apply, expC_zpow]
    congr 2
    push_cast
    field_simp
  · rw [if_neg h0, mul_zero]
    refine tendsto_const_nhds.congr fun p => ?_
    rw [boxWeight, if_neg fun h => h0 (mem_cutBox.1 h).2]

variable {D s v₀} (hcyc : ∀ v, ∃ k, (⇑D.nextVisit)^[k] v₀ = v)
include hcyc

/-- For small `θ` the weights decrease geometrically in the labels, uniformly in the colour. -/
theorem exists_norm_boxWeight_le : ∃ (ε K : ℝ), 0 < ε ∧ ∀ θ : ℂ, ‖θ‖ < ε → ∀ (N : ℕ)
    (l : (Fin D.numCrossings × Bool) → ℕ), ‖boxWeight D s v₀ θ N l‖ ≤ K * ∏ v, (1 / 2 : ℝ) ^ l v
        := by
  set R : ℝ := 2 * Real.exp 11
  set K := R ^ D.numCrossings * ∏ v : (Fin D.numCrossings × Bool), Real.exp
      ((6 * (s v).natAbs : ℕ) : ℝ) with hK
  have hR : 1 ≤ R := by nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 11 by norm_num)]
  set c : ℝ := R ^ (2 * D.numCrossings) * 2
  have hc : 0 < c := by positivity
  refine ⟨min 1 ((1 / 2) ^ (2 * D.numCrossings) / c), K, lt_min one_pos (by positivity),
    fun θ hθ N l => ?_⟩
  have hθ1 : ‖θ‖ ≤ 1 := (hθ.trans_le (min_le_left _ _)).le
  have hη : c * ‖θ‖ ≤ (1 / 2) ^ (2 * D.numCrossings) := by
    rw [← le_div_iff₀' hc]
    exact (hθ.trans_le (min_le_right _ _)).le
  rw [boxWeight]
  by_cases hbox : l ∈ cutBox D v₀ N
  swap
  · rw [if_neg hbox, norm_zero]; positivity
  rw [if_pos hbox]
  obtain ⟨hlt, h0⟩ := mem_cutBox.1 hbox
  have hN : N ≠ 0 := by have := hlt v₀; omega
  by_cases hl : IsFlow D l
  swap
  · rw [colourStateWeight_eq_zero _ _ s hl, norm_zero]; positivity
  set k : Fin D.numCrossings → ℕ := fun c => l (c, false) - l (D.nextVisit (c, false))
  set S := ∑ c, k c
  have hS : ∀ v, l v ≤ S := hl.le_sum hcyc h0
  rw [colourStateWeight, LinkDiagram.stateWeight, norm_mul, norm_prod, norm_prod]
  calc _ ≤ (∏ c, R ^ (2 * S + 1) * (2 * ‖θ‖) ^ k c) *
        ∏ v : (Fin D.numCrossings × Bool), Real.exp ((6 * (s v).natAbs : ℕ) : ℝ) := by
        gcongr with c _ v _
        · rw [colourWeight, if_pos (hl c)]
          have := hlt (D.nextVisit (c, true))
          have := hl c
          refine (norm_colourEntry_le hN hθ1 _ (hlt _) (by omega) (Nat.sub_le _ _)).trans ?_
          gcongr
          have := hS (c, false)
          have := hS (c, true)
          omega
        · rcases eq_or_ne v v₀ with rfl | hv
          · simp
          · rw [Function.update_of_ne hv]
            exact norm_edgeWeight_le hN hθ1 _ (hlt v)
    _ = K * (c * ‖θ‖) ^ S := by
        rw [prod_mul_distrib, prod_const, card_fin, prod_pow_eq_pow_sum, ← pow_mul, hK]
        simp only [c, mul_pow, ← pow_mul]
        ring
    _ ≤ K * ((1 / 2 : ℝ) ^ (2 * D.numCrossings)) ^ S := by gcongr
    _ ≤ _ := by
        rw [← pow_mul, prod_pow_eq_pow_sum]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
          (by positivity)
        calc ∑ v, l v ≤ ∑ _v : (Fin D.numCrossings × Bool), S := sum_le_sum fun v _ => hS v
          _ = _ := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
              smul_eq_mul]
            ring

omit hcyc in
/-- The products of a geometric weight over finitely many labels are summable. -/
theorem summable_prod_geometric {V : Type*} [Fintype V] :
    Summable fun l : V → ℕ => ∏ v, (1 / 2 : ℝ) ^ l v := by
  refine Fintype.induction_empty_option
    (P := fun V _ => Summable fun l : V → ℕ => ∏ v, (1 / 2 : ℝ) ^ l v) ?_ ?_ ?_ V
  · intro α β _ e ih
    let := Fintype.ofEquiv β e.symm
    refine ((Equiv.arrowCongr e (Equiv.refl ℕ)).summable_iff).1 ?_
    refine ih.congr fun l => ?_
    exact Fintype.prod_equiv e _ _ fun v => by simp
  · exact .of_finite
  · intro α _ ih
    refine ((Equiv.piOptionEquivProd (β := fun _ => ℕ)).symm.summable_iff).1 ?_
    refine (summable_geometric_two.mul_of_nonneg ih (fun _ => by positivity)
      fun _ => by positivity).congr fun l => ?_
    simp [Fintype.prod_option, Equiv.piOptionEquivProd, mul_comm]

/-- For small `θ₀` the cut state sums at `A = exp (θ / 4N)` tend, as `N → ∞` and `θ → θ₀` jointly,
to a unit times the inverse of the determinant of the crossings at `Z = exp (θ₀ / 4)`. -/
theorem exists_tendsto_cutSum : ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℂ, ‖θ‖ < ε →
    (1 - (leadingMatrix D (expC (θ / 4))).updateCol v₀ 0).det ≠ 0 ∧
    Tendsto (fun p : ℕ × ℂ => ∑ l ∈ cutBox D v₀ p.1,
        colourStateWeight D (expC (p.2 / (4 * p.1))) (expC (p.2 / (4 * p.1)) ^ (p.1 : ℤ)) s v₀ l)
      (atTop ×ˢ 𝓝 θ)
      (𝓝 ((cutFactor D s v₀ (expC (θ / 4)) : ℂ) *
        (1 - (leadingMatrix D (expC (θ / 4))).updateCol v₀ 0).det⁻¹)) := by
  obtain ⟨ε, K, hε, hb⟩ := exists_norm_boxWeight_le (s := s) hcyc
  refine ⟨ε, hε, fun θ hθ => ?_⟩
  set M := (leadingMatrix D (expC (θ / 4))).updateCol v₀ 0 with hM
  set u : ℂˣ := cutFactor D s v₀ (expC (θ / 4))
  have hev : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 θ, ∀ l,
      ‖boxWeight D s v₀ p.2 p.1 l‖ ≤ K * ∏ v, (1 / 2 : ℝ) ^ l v :=
    (tendsto_snd.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hθ)).mono
      fun p hp l => hb p.2 hp p.1 l
  have hbound : ∀ l, ‖(u : ℂ) * masterTerm M l‖ ≤ K * ∏ v, (1 / 2 : ℝ) ^ l v := fun l =>
    le_of_tendsto (tendsto_boxWeight D s v₀ θ l).norm (hev.mono fun p hp => hp l)
  have hsum : Summable fun l => ‖masterTerm M l‖ := by
    refine (((summable_prod_geometric.mul_left K).of_nonneg_of_le (fun l => norm_nonneg _)
      hbound).div_const ‖(u : ℂ)‖).congr fun l => ?_
    rw [norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 u.ne_zero)]
  have hone := det_mul_tsum_masterTerm _ _ _ (σ := D.nextVisit) (v₀ := v₀) hcyc hsum
  refine ⟨fun h => zero_ne_one (by rw [← hone, ← leadingMatrix, ← hM, h, zero_mul]), ?_⟩
  rw [hM, leadingMatrix, inv_eq_of_mul_eq_one_right hone, ← tsum_mul_left]
  refine (tendsto_tsum_of_dominated_convergence (summable_prod_geometric.mul_left K)
    (tendsto_boxWeight D s v₀ θ) hev).congr fun p => ?_
  exact (tsum_eq_sum (s := cutBox D v₀ p.1) fun l hl => if_neg hl).trans
    (sum_congr rfl fun l hl => if_pos hl)

end Limit

end Canon.MelvinMorton

end
