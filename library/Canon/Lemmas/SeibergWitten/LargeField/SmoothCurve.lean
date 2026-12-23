/-
Smooth curves through the points of a sequence.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Smooth curves through the points of a sequence

A sequence in a compact subset of a normed space has a subsequence which lies on a smooth curve. So
a bound which holds along each smooth curve holds on compact sets.

## Main results

* `SeibergWitten.LargeField.exists_contDiff_pieces`: the curves.
* `SeibergWitten.LargeField.exists_forall_mem_of_forall_contDiff`: bounds on compact sets.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.LargeField

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function with support in an interval vanishes off it with its derivative. -/
theorem deriv_eq_zero_of_notMem_Icc {φ : ℝ → ℝ} {a b : ℝ} (hs : ∀ x ∉ Icc a b, φ x = 0) :
    ∀ x ∉ Icc a b, deriv φ x = 0 := fun _ hx =>
  (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
    (eventually_of_mem ((isClosed_Icc (a := a) (b := b)).isOpen_compl.mem_nhds hx) hs)).trans
      (deriv_const _ _)

/-- Copies of a bump function at the powers of `1 / 2`, with values that decrease fast, have a sum
with a derivative of the same kind. -/
theorem hasDerivAt_tsum_smul {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hs : ∀ x ∉ Icc (1 / 2 : ℝ) 2, φ x = 0) {b : ℕ → W}
    (hb : Summable fun n => 4 ^ n * ‖b n‖) (t : ℝ) :
    HasDerivAt (fun t => ∑' n, φ (2 ^ n * t) • b n)
      (∑' n, deriv φ (2 ^ n * t) • (2 : ℝ) ^ n • b n) t := by
  have hs' := deriv_eq_zero_of_notMem_Icc hs
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : (0 : ℝ) ∉ Icc (1 / 2 : ℝ) 2 := fun h => by linarith [h.1]
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 2 : ℝ) 2)
      hφ.continuous.continuousOn
    have h1 (x : ℝ) : |φ x| ≤ 4 * |K| * x ^ 2 := by
      by_cases hx : x ∈ Icc (1 / 2 : ℝ) 2
      · have h2 : 1 ≤ 4 * x ^ 2 := by nlinarith [hx.1]
        have h3 := (hK x hx).trans (le_abs_self K)
        rw [Real.norm_eq_abs] at h3
        nlinarith [abs_nonneg K]
      · rw [hs x hx, abs_zero]
        positivity
    have h2 : (fun t => ∑' n, φ (2 ^ n * t) • b n) =O[𝓝 0] fun t => ‖t - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (4 * |K| * ∑' n, 4 ^ n * ‖b n‖) (.of_forall fun t => ?_)
      refine (tsum_of_norm_bounded ((hb.hasSum.mul_left (4 * |K| * t ^ 2))) fun n => ?_).trans_eq ?_
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)).trans_eq ?_
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
        ring
      · rw [sub_zero, norm_pow, norm_norm, Real.norm_eq_abs, sq_abs]
        ring
    have h3 := (h2.hasFDerivAt one_lt_two).hasDerivAt
    simpa [hs' 0 h0] using h3
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 / |t|) one_lt_two
    have ht0 : 0 < |t| := abs_pos.2 ht
    have h1 (s : ℝ) (hst : |t| / 2 < |s|) (n : ℕ) (hn : n ∉ Finset.range N) :
        2 ^ n * s ∉ Icc (1 / 2 : ℝ) 2 := fun h => by
      have h2 : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by simpa using hn)
      have h3 : |2 ^ n * s| ≤ 2 := abs_le.2 ⟨by linarith [h.1], h.2⟩
      rw [abs_mul, abs_of_pos (by positivity)] at h3
      rw [div_lt_iff₀ ht0] at hN
      have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg s)
      have h5 := mul_lt_mul_of_pos_left hst (by positivity : (0 : ℝ) < 2 ^ N)
      linarith
    have h2 : ∀ᶠ s in 𝓝 t, |t| / 2 < |s| :=
      continuous_abs.continuousAt.eventually (lt_mem_nhds (by linarith))
    rw [tsum_eq_sum fun n hn => by rw [hs' _ (h1 t (by linarith) n hn), zero_smul]]
    refine HasDerivAt.congr_of_eventuallyEq (f := fun s => ∑ n ∈ Finset.range N,
      φ (2 ^ n * s) • b n) (HasDerivAt.fun_sum fun n _ => ?_) (h2.mono fun s hst =>
        tsum_eq_sum fun n hn => by rw [hs _ (h1 s hst n hn), zero_smul])
    rw [smul_smul]
    refine HasDerivAt.smul_const ?_ (b n)
    exact ((hφ.differentiable one_ne_zero _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul (2 ^ n))).congr_deriv (by ring)

/-- **Smooth curves** through the points of a sequence which tends to zero fast. -/
theorem contDiff_tsum_smul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : ∀ x ∉ Icc (1 / 2 : ℝ) 2, φ x = 0) {b : ℕ → W}
    (hb : ∀ k : ℕ, Summable fun n => ((2 : ℝ) ^ k) ^ n * ‖b n‖) :
    ContDiff ℝ ∞ fun t => ∑' n, φ (2 ^ n * t) • b n := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing φ b with
  | zero =>
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => ?_)
    exact (hasDerivAt_tsum_smul (hφ.of_le (by simp)) hs ((hb 2).congr fun n => by norm_num)
      t).continuousAt
  | succ m ih =>
    have h1 := hasDerivAt_tsum_smul (b := b) (hφ.of_le (by simp)) hs
      ((hb 2).congr fun n => by norm_num)
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (h1 t).deriv]
    refine ih (hφ.iterate_deriv 1) (deriv_eq_zero_of_notMem_Icc hs) fun k => ?_
    refine (hb (k + 1)).congr fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ, mul_pow, mul_assoc]

/-- **Smooth curves through the pieces of a sequence**: curves which tend to zero fast are pieces of
one smooth curve, which runs between them along segments from zero. -/
theorem exists_contDiff_pieces {J : Type*} [Fintype J] {g : J → ℝ → ℝ}
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) {b : ℕ → J → W}
    (hb : ∀ j, ∀ k : ℕ, Summable fun n => ((2 : ℝ) ^ k) ^ n * ‖b n j‖) :
    ∃ c : ℝ → W, ContDiff ℝ ∞ c ∧ c 0 = 0 ∧
      (∀ n, ∀ t ∈ Icc (-2 : ℝ) 2, c (((2 : ℝ) ^ n)⁻¹ * (1 + t / 16)) = ∑ j, g j t • b n j) ∧
      ∀ t, ∃ n, ∃ l ∈ Icc (0 : ℝ) 1, ∃ t', c t = l • ∑ j, g j t' • b n j := by
  let φ : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hφ (x : ℝ) (hx : 1 / 4 ≤ |x - 1|) : φ x = 0 := φ.zero_of_le_dist hx
  let c (t : ℝ) : W := ∑ j, ∑' n, (φ (2 ^ n * t) * g j (16 * (2 ^ n * t - 1))) • b n j
  have hc (t : ℝ) (n : ℕ) (h : |2 ^ n * t - 1| < 1 / 4) :
      c t = φ (2 ^ n * t) • ∑ j, g j (16 * (2 ^ n * t - 1)) • b n j := by
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    have h3 (m : ℕ) (hm : m ≠ n) : φ (2 ^ m * t) = 0 := by
      have ht : 0 < t := by
        by_contra! ht
        nlinarith [pow_pos (two_pos (α := ℝ)) n]
      refine hφ _ (le_abs.2 ?_)
      rcases hm.lt_or_gt with hm | hm
      · have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm : (2 : ℝ) ^ (m + 1) ≤
          2 ^ n) ht.le
        rw [pow_succ] at h4
        exact .inr (by linarith)
      · have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm : (2 : ℝ) ^ (n + 1) ≤
          2 ^ m) ht.le
        rw [pow_succ] at h4
        exact .inl (by linarith)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_eq_single n fun m hm => by rw [h3 m hm, zero_mul, zero_smul], mul_smul]
  have h0 (t : ℝ) (h : ∀ n : ℕ, 1 / 4 ≤ |2 ^ n * t - 1|) : c t = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hφ _ (h _)]
  refine ⟨c, ContDiff.sum fun j _ => contDiff_tsum_smul (φ := fun x => φ x * g j (16 * (x - 1)))
    (φ.contDiff.mul ((hg j).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    (fun x hx => ?_) (hb j), h0 0 (by norm_num), fun n t ht => ?_, fun t => ?_⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rw [hφ x (le_abs.2 (hx.symm.imp (by intro; linarith) (by intro; linarith))), zero_mul]
  · have h1 : (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹ * (1 + t / 16)) = 1 + t / 16 :=
      mul_inv_cancel_left₀ (by positivity) _
    rw [hc _ n (by rw [h1, abs_lt]; constructor <;> linarith [ht.1, ht.2]), h1,
      φ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2]), one_smul]
    simp only [add_sub_cancel_left, mul_div_cancel₀ t (by norm_num : (16 : ℝ) ≠ 0)]
  · by_cases h : ∃ n : ℕ, |2 ^ n * t - 1| < 1 / 4
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, _, ⟨φ.nonneg, φ.le_one⟩, _, hc t n hn⟩
    · push Not at h
      exact ⟨0, 0, by simp, 0, by rw [h0 t h, zero_smul]⟩

/-- **Bounds on compact sets** follow from bounds along smooth curves. -/
theorem exists_forall_mem_of_forall_contDiff {M : Set W} (hM : IsCompact M) {p : W → ℕ → Prop}
    (hp : ∀ w, Monotone (p w)) (h : ∀ c : ℝ → W, ContDiff ℝ ∞ c → (∀ t, c t ∈ convexHull ℝ M) →
      ∃ n, ∀ t ∈ Icc (0 : ℝ) 1, p (c t) n) :
    ∃ n, ∀ w ∈ M, p w n := by
  by_contra! hc
  choose w hwM hw using hc
  obtain ⟨a, haM, ψ, hψ, ha⟩ := hM.tendsto_subseq hwM
  have h1 (n : ℕ) : ∃ m, n ≤ m ∧ ‖w (ψ m) - a‖ ≤ 1 / n.factorial := by
    obtain ⟨m, h2, h3⟩ := ((ha.eventually (Metric.closedBall_mem_nhds a
      (by positivity : 0 < 1 / (n.factorial : ℝ)))).and (eventually_ge_atTop n)).exists
    exact ⟨m, h3, by simpa [dist_eq_norm] using h2⟩
  choose k hk hka using h1
  obtain ⟨c, hc, -, h2, h3⟩ := exists_contDiff_pieces (J := Unit) (g := fun _ _ => 1)
    (fun _ => contDiff_const) (b := fun n _ => w (ψ (k n)) - a) fun _ j =>
      (Real.summable_pow_div_factorial (2 ^ j)).of_nonneg_of_le (fun n => by positivity) fun n =>
        (mul_le_mul_of_nonneg_left (hka n) (by positivity)).trans_eq (mul_one_div _ _)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at h2 h3
  obtain ⟨n, hn⟩ := h (fun t => a + c t) (contDiff_const.add hc) fun t => by
    obtain ⟨n, l, hl, -, h3⟩ := h3 t
    rw [h3]
    exact (convex_convexHull ℝ M).add_smul_sub_mem (subset_convexHull ℝ M haM)
      (subset_convexHull ℝ M (hwM _)) hl
  have h4 := hn (((2 : ℝ) ^ n)⁻¹ * (1 + 0 / 16)) ⟨by positivity, by
    rw [zero_div, add_zero, mul_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)⟩
  rw [h2 n 0 (by norm_num), add_sub_cancel] at h4
  exact hw _ (hp _ ((hk n).trans hψ.le_apply) h4)

end SeibergWitten.LargeField
