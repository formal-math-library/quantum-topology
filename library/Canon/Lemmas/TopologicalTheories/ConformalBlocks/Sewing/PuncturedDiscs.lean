/-
Laurent expansions on punctured discs and annuli, and series of them in a parameter.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Residues
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Series on punctured discs and annuli

An expansion at zero of a function holomorphic on a punctured disc converges on all of it.  So a
series in a parameter `z` of such functions, with coefficients growing geometrically in both
indices, sums to a function whose expansion has the sums as coefficients.  A double series in `w`
and `z / w` with such coefficients is holomorphic on an annulus.

## Main results

* `FarTopology.ConformalBlocks.hasSum_expansion_of_differentiableAt`.
* `FarTopology.ConformalBlocks.hasSum_tsum_expansion`: the series in the parameter.
* `FarTopology.ConformalBlocks.differentiableOn_annulusSeries`: the double series.
-/

noncomputable section

open Filter Metric Set TopologicalRecursion
open scoped Topology

namespace FarTopology.ConformalBlocks

variable {c : LaurentSeries ℂ} {F : ℂ → ℂ} {ρ : ℝ}

/-- The expansion of a function holomorphic on a punctured disc converges on all of it. -/
theorem hasSum_expansion_of_differentiableAt (h : c.IsExpansionAtZero F)
    (hF : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → DifferentiableAt ℂ F z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ)
    (hw0 : w ≠ 0) : HasSum (fun j : ℤ => c.coeff j * w ^ j) (F w) := by
  set N : ℤ := c.order
  obtain ⟨A, hA, hFA, hco⟩ := h.exists_eq_zpow_mul (N := N)
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  classical
  set G : ℂ → ℂ := Function.update (fun z => z ^ (-N) * F z) 0 (A 0) with hGdef
  have hGA : G =ᶠ[𝓝 0] A := by
    rw [eventuallyEq_iff_exists_mem]
    rw [eventually_nhdsWithin_iff] at hFA
    refine ⟨_, hFA, fun z hz => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hGdef]
    · rw [hGdef, Function.update_of_ne hz0, hz hz0, ← mul_assoc, ← zpow_add₀ hz0, neg_add_cancel,
        zpow_zero, one_mul]
  have hdiff : DifferentiableOn ℂ G (ball 0 ρ) := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact (hA.differentiableAt.congr_of_eventuallyEq hGA).differentiableWithinAt
    · refine (((differentiableAt_zpow (m := -N).2 (Or.inl hz0)).mul
        (hF z hz hz0)).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with v hv
      exact Function.update_of_ne hv _ _
  have hG := (Complex.hasSum_taylorSeries_on_ball hdiff hw).congr_fun
    (g := fun m : ℕ => c.coeff (N + m) * w ^ m) fun m => by
      rw [← hco m, taylorSeries, PowerSeries.coeff_mk, hGA.iteratedDeriv_eq]
      simp [div_eq_inv_mul]
      ring
  rw [hGdef, Function.update_of_ne hw0] at hG
  have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
  refine (hinj.hasSum_iff fun n hn => ?_).1 ?_
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge fun hle => hn ⟨(n - N).toNat, by
      show N + ((n - N).toNat : ℤ) = n
      omega⟩), zero_mul]
  · have h2 := hG.mul_left (w ^ N)
    rw [← mul_assoc, ← zpow_add₀ hw0, add_neg_cancel, zpow_zero, one_mul] at h2
    refine h2.congr_fun fun m => ?_
    rw [Function.comp_apply, zpow_add₀ hw0, zpow_natCast]
    ring

/-- A power series with geometrically bounded coefficients is analytic on its disc, with them as
Taylor coefficients. -/
theorem analyticOnNhd_tsum_pow {a : ℕ → ℂ} {A S : ℝ} (hS : 0 ≤ S) (ha : ∀ k, ‖a k‖ ≤ A * S ^ k)
    {r : ℝ} (hrS : r * S < 1) :
    AnalyticOnNhd ℂ (fun z => ∑' k, a k * z ^ k) (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, HasSum (fun k => a k * z ^ k) (∑' k, a k * z ^ k)) ∧
      (0 < r → taylorSeries (fun z => ∑' k, a k * z ^ k) = PowerSeries.mk a) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr, hr.not_gt, AnalyticOnNhd]
  have hsum : Summable fun k : ℕ => A * (S * r) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by rwa [mul_comm])).mul_left A
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (ha 0)
  have hle : ∀ (k : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) r → ‖a k * z ^ k‖ ≤ A * (S * r) ^ k :=
    fun k z hz => by
      rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
      exact mul_le_mul (ha k) (pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le k)
        (by positivity) (by positivity)
  have hs : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun k => a k * z ^ k) (∑' k, a k * z ^ k) :=
    fun z hz => (hsum.of_norm_bounded fun k => hle k z hz).hasSum
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun k => (differentiableOn_id.pow k).const_mul (a k)) isOpen_ball hle).analyticOnNhd
      isOpen_ball, hs, fun _ => taylorSeries_eq_of_hasSum (eventually_of_mem
        (ball_mem_nhds 0 hr) hs)⟩

variable {cs : ℕ → LaurentSeries ℂ} {Fs : ℕ → ℂ → ℂ} {A S : ℝ} {N : ℤ}

/-- The values on a punctured disc of functions with bounded coefficients. -/
theorem exists_norm_le_of_expansion (hρ : 0 < ρ) (hN : ∀ k, ∀ j < N, (cs k).coeff j = 0)
    (hb : ∀ k j, ‖(cs k).coeff j‖ ≤ A * S ^ k * ρ ^ (-j))
    (hsum : ∀ k, ∀ w ∈ ball (0 : ℂ) ρ, w ≠ 0 →
      HasSum (fun j : ℤ => (cs k).coeff j * w ^ j) (Fs k w))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (hw0 : w ≠ 0) :
    ∃ U ∈ 𝓝 w, ∃ B, ∀ v ∈ U, ∀ k, ‖Fs k v‖ ≤ B * S ^ k := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwρ : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
  obtain ⟨ε, hwε, hε⟩ := exists_between hwρ
  set B := ∑' m : ℕ, A * ((ε / ρ) ^ m * max ((ε / ρ) ^ N) (((‖w‖ / 2) / ρ) ^ N))
  refine ⟨ball 0 ε ∩ (closedBall 0 (‖w‖ / 2))ᶜ, inter_mem
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwε))
    (isClosed_closedBall.isOpen_compl.mem_nhds fun h => by
      rw [mem_closedBall_zero_iff] at h
      linarith), B, fun v hv k => ?_⟩
  have hv1 : ‖v‖ < ε := mem_ball_zero_iff.1 hv.1
  have hv2 : ‖w‖ / 2 < ‖v‖ := not_le.1 fun h => hv.2 (mem_closedBall_zero_iff.2 h)
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv2; linarith
  have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
  have h := (hinj.hasSum_iff fun j hj => by
    rw [hN k j (lt_of_not_ge fun hle => hj ⟨(j - N).toNat, by
      show N + ((j - N).toNat : ℤ) = j
      omega⟩), zero_mul]).2 (hsum k v (mem_ball_zero_iff.2 (hv1.trans hε)) hv0)
  have hq : ε / ρ < 1 := (div_lt_one hρ).2 hε
  have hq0 : 0 ≤ ε / ρ := div_nonneg (hwn.trans hwε).le hρ.le
  have hgs : Summable fun m : ℕ =>
      A * ((ε / ρ) ^ m * max ((ε / ρ) ^ N) (((‖w‖ / 2) / ρ) ^ N)) * S ^ k :=
    (((summable_geometric_of_lt_one hq0 hq).mul_right _).mul_left A).mul_right _
  rw [← h.tsum_eq, ← tsum_mul_right]
  refine tsum_of_norm_bounded hgs.hasSum fun m => ?_
  rw [Function.comp_apply, norm_mul, norm_zpow]
  refine (mul_le_mul_of_nonneg_right (hb k _) (by positivity)).trans ?_
  have hAS : 0 ≤ A * S ^ k := by
    have := (norm_nonneg _).trans (hb k 0)
    simpa using this
  rw [mul_assoc, zpow_neg, inv_mul_eq_div, ← div_zpow, zpow_add₀ (by positivity), zpow_natCast,
    mul_comm ((‖v‖ / ρ) ^ N),
    show A * ((ε / ρ) ^ m * max ((ε / ρ) ^ N) (((‖w‖ / 2) / ρ) ^ N)) * S ^ k =
      A * S ^ k * ((ε / ρ) ^ m * max ((ε / ρ) ^ N) (((‖w‖ / 2) / ρ) ^ N)) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hv1.le hρ.le) m) ?_
    (by positivity) (by positivity)) hAS
  rcases le_or_gt 0 N with hN0 | hN0
  · exact (zpow_le_zpow_left₀ hN0 (by positivity) (div_le_div_of_nonneg_right hv1.le hρ.le)).trans
      (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = -(M : ℤ) := ⟨N.natAbs, by omega⟩
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hv2.le hρ.le) M)

/-- **A series in a parameter of expansions.**  On the punctured disc it sums to a function whose
expansion has the sums of the coefficients. -/
theorem hasSum_tsum_expansion (hρ : 0 < ρ) (hS : 0 ≤ S)
    (hN : ∀ k, ∀ j < N, (cs k).coeff j = 0)
    (hb : ∀ k j, ‖(cs k).coeff j‖ ≤ A * S ^ k * ρ ^ (-j))
    (hsum : ∀ k, ∀ w ∈ ball (0 : ℂ) ρ, w ≠ 0 →
      HasSum (fun j : ℤ => (cs k).coeff j * w ^ j) (Fs k w))
    {z : ℂ} (hz : ‖z‖ * S < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (hw0 : w ≠ 0) :
    Summable (fun k => z ^ k * Fs k w) ∧
      HasSum (fun j : ℤ => (∑' k, z ^ k * (cs k).coeff j) * w ^ j) (∑' k, z ^ k * Fs k w) := by
  have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
  have houtside : ∀ j : ℤ, j ∉ range (fun m : ℕ => N + (m : ℤ)) → j < N := fun j hj =>
    lt_of_not_ge fun hle => hj ⟨(j - N).toNat, by
      show N + ((j - N).toNat : ℤ) = j
      omega⟩
  have hq : ‖w‖ / ρ < 1 := (div_lt_one hρ).2 (mem_ball_zero_iff.1 hw)
  set f : ℕ × ℕ → ℂ := fun p => z ^ p.1 * ((cs p.1).coeff (N + p.2) * w ^ (N + (p.2 : ℤ)))
   
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (by positivity) hz).mul_of_nonneg
        (summable_geometric_of_lt_one (by positivity) hq) (fun k => by positivity)
          fun m => by positivity).mul_left (A * (‖w‖ / ρ) ^ N)) fun p => ?_
    simp only [f, norm_mul, norm_pow, norm_zpow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb _ _) (by positivity))
      (by positivity)).trans_eq ?_
    rw [div_zpow, div_pow, mul_pow, zpow_neg, zpow_add₀ (norm_ne_zero_iff.2 hw0),
      zpow_add₀ hρ.ne', zpow_natCast, zpow_natCast]
    ring
  have hk : ∀ k, HasSum (fun m => f (k, m)) (z ^ k * Fs k w) := fun k => by
    have h1 : HasSum (fun m : ℕ => (cs k).coeff (N + m) * w ^ (N + (m : ℤ))) (Fs k w) :=
      (hinj.hasSum_iff (f := fun j : ℤ => (cs k).coeff j * w ^ j) fun j hj => by
        rw [hN k j (houtside j hj), zero_mul]).2 (hsum k w hw hw0)
    exact h1.mul_left (z ^ k)
  have htot := hf.hasSum.prod_fiberwise hk
  refine ⟨htot.summable, ?_⟩
  rw [htot.tsum_eq]
  refine (hinj.hasSum_iff fun j hj => ?_).1 ?_
  · simp [hN _ j (houtside j hj)]
  have hswap : HasSum (f ∘ Prod.swap) (∑' p, f p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hf.hasSum
  refine hswap.prod_fiberwise fun m => ?_
  have hm : Summable fun k => f (k, m) := hswap.summable.prod_factor m
  rw [Function.comp_apply, ← tsum_mul_right]
  rw [show (∑' x : ℕ, z ^ x * (cs x).coeff (N + m) * w ^ (N + (m : ℤ))) = ∑' x, f (x, m) from
    tsum_congr fun x => mul_assoc _ _ _]
  exact hm.hasSum

/-- A term of the double series in `w` and `z / w`. -/
theorem norm_annulus_term_le {a : ℕ → ℕ → ℂ} {B ρ S θ : ℝ}
    (h₁ : ∀ i k, k ≤ i → ‖a i k‖ ≤ B * ρ ^ (i - k) * S ^ k)
    (h₂ : ∀ i k, i ≤ k → ‖a i k‖ ≤ B * ρ ^ (k - i) * S ^ i)
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {z w : ℂ} (hw : w ≠ 0)
    (hρw : ρ * ‖w‖ ≤ θ ^ 2) (hρz : ρ * ‖z / w‖ ≤ θ ^ 2) (hSz : S * ‖z‖ ≤ θ ^ 2) (i k : ℕ) :
    ‖a i k * w ^ i * (z / w) ^ k‖ ≤ B * (θ ^ i * θ ^ k) := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (h₁ 0 0 le_rfl)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_add]
  have hz : ‖w‖ * ‖z / w‖ = ‖z‖ := by
    rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  rcases le_total k i with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₁ _ _ h) (by positivity))
      (by positivity)).trans ?_
    rw [Nat.add_sub_cancel_left, show B * ρ ^ j * S ^ k * ‖w‖ ^ (k + j) * ‖z / w‖ ^ k =
      B * ((ρ * ‖w‖) ^ j * (S * (‖w‖ * ‖z / w‖)) ^ k) by ring, hz]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul (pow_le_pow_left₀ (by positivity) hρw j)
      (pow_le_pow_left₀ (by positivity) hSz k) (by positivity) (by positivity)).trans ?_) hB
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hθ hθ1 (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₂ _ _ h) (by positivity))
      (by positivity)).trans ?_
    rw [Nat.add_sub_cancel_left, show B * ρ ^ j * S ^ i * ‖w‖ ^ i * ‖z / w‖ ^ (i + j) =
      B * ((ρ * ‖z / w‖) ^ j * (S * (‖w‖ * ‖z / w‖)) ^ i) by ring, hz]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul (pow_le_pow_left₀ (by positivity) hρz j)
      (pow_le_pow_left₀ (by positivity) hSz i) (by positivity) (by positivity)).trans ?_) hB
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hθ hθ1 (by omega)

/-- The double series in `w` and `z / w`. -/
def annulusSeries (a : ℕ → ℕ → ℂ) (z w : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, a p.1 p.2 * w ^ p.1 * (z / w) ^ p.2

/-- **The double series is holomorphic on the annulus** and sums absolutely there. -/
theorem differentiableOn_annulusSeries {a : ℕ → ℕ → ℂ} {B ρ S : ℝ}
    (h₁ : ∀ i k, k ≤ i → ‖a i k‖ ≤ B * ρ ^ (i - k) * S ^ k)
    (h₂ : ∀ i k, i ≤ k → ‖a i k‖ ≤ B * ρ ^ (k - i) * S ^ i)
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S) {z : ℂ} (hz : S * ‖z‖ < 1) :
    DifferentiableOn ℂ (annulusSeries a z) {w | w ≠ 0 ∧ ρ * ‖w‖ < 1 ∧ ρ * ‖z / w‖ < 1} ∧
      ∀ w : ℂ, w ≠ 0 → ρ * ‖w‖ < 1 → ρ * ‖z / w‖ < 1 →
        HasSum (fun p : ℕ × ℕ => a p.1 p.2 * w ^ p.1 * (z / w) ^ p.2) (annulusSeries a z w) := by
  have key : ∀ w : ℂ, w ≠ 0 → ρ * ‖w‖ < 1 → ρ * ‖z / w‖ < 1 → ∃ U, IsOpen U ∧ w ∈ U ∧
      (∀ v ∈ U, v ≠ 0) ∧ ∃ u : ℕ × ℕ → ℝ, Summable u ∧
        ∀ p, ∀ v ∈ U, ‖a p.1 p.2 * v ^ p.1 * (z / v) ^ p.2‖ ≤ u p := fun w hw h1 h2 => by
    obtain ⟨q, hq, hq1⟩ := exists_between (max_lt (max_lt h1 h2) hz)
    have hq0 : 0 ≤ q := (le_trans (by positivity) (le_max_right _ _)).trans hq.le
    simp only [max_lt_iff] at hq
    have hθ : Real.sqrt q < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hq1)
    refine ⟨({v : ℂ | v ≠ 0} ∩ {v | ρ * ‖v‖ < q}) ∩ {v | ρ * ‖z‖ < q * ‖v‖},
      (isOpen_ne.inter (isOpen_lt (by fun_prop) (by fun_prop))).inter
        (isOpen_lt (by fun_prop) (by fun_prop)), ⟨⟨hw, hq.1.1⟩, ?_⟩, fun v hv => hv.1.1,
      fun p => B * (Real.sqrt q ^ p.1 * Real.sqrt q ^ p.2),
      ((summable_geometric_of_lt_one (Real.sqrt_nonneg q) hθ).mul_of_nonneg
        (summable_geometric_of_lt_one (Real.sqrt_nonneg q) hθ) (fun _ => by positivity)
          fun _ => by positivity).mul_left B, fun p v hv => ?_⟩
    · have := mul_lt_mul_of_pos_right hq.1.2 (norm_pos_iff.2 hw)
      rwa [norm_div, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)] at this
    · refine norm_annulus_term_le h₁ h₂ hρ hS (Real.sqrt_nonneg q) hθ.le hv.1.1 ?_ ?_ ?_ _ _ <;>
        rw [Real.sq_sqrt hq0]
      · exact hv.1.2.le
      · rw [norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 hv.1.1)]
        exact hv.2.le
      · exact hq.2.le
  refine ⟨fun w hw => ?_, fun w hw h1 h2 => ?_⟩
  · obtain ⟨U, hU, hwU, hne, u, hu, hle⟩ := key w hw.1 hw.2.1 hw.2.2
    exact ((Complex.differentiableOn_tsum_of_summable_norm hu (fun p => ((differentiableOn_id.pow _
      ).const_mul _).mul (((differentiableOn_const z).div differentiableOn_id hne).pow _)) hU
        hle).differentiableAt (hU.mem_nhds hwU)).differentiableWithinAt
  · obtain ⟨U, -, hwU, -, u, hu, hle⟩ := key w hw h1 h2
    exact (hu.of_norm_bounded fun p => hle p w hwU).hasSum

end FarTopology.ConformalBlocks

end
