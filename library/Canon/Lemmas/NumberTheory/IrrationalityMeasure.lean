import Canon.NumberTheory.IrrationalityMeasure
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# The irrationality measure as a supremum

The irrationality measure of a real number is the supremum of the exponents `p` for which it has
infinitely many rational approximations `m / n` with an error less than `C / n ^ p`, for some `C`.
For irrational numbers it is finite if and only if the errors have a lower bound for all fractions.
-/

open Filter Set Topology

namespace Real

/-- **An irrational number has finite irrationality measure if and only if the exponents of its
rational approximations are bounded.** -/
theorem hasFiniteIrrationalityMeasure_iff_bddAbove {a : ℝ} :
    HasFiniteIrrationalityMeasure a ↔ Irrational a ∧ BddAbove {p | LiouvilleWith p a} := by
  refine and_congr_right fun ha => ⟨?_, ?_⟩
  · rintro ⟨C, μ, hC, -, h⟩
    refine ⟨μ, fun p hp => le_of_not_gt fun hμ => ?_⟩
    obtain ⟨q, hμq, hqp⟩ := exists_between hμ
    have hlim : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(q - μ)) < C :=
      ((tendsto_rpow_neg_atTop (sub_pos.2 hμq)).comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds hC)
    obtain ⟨n, ⟨m, -, hm⟩, hn, hn1⟩ :=
      ((hp.frequently_lt_rpow_neg hqp).and_eventually (hlim.and (eventually_ge_atTop 1))).exists
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    refine lt_irrefl ((n : ℝ) ^ (-q)) ?_
    calc (n : ℝ) ^ (-q) = (n : ℝ) ^ (-(q - μ)) * (n : ℝ) ^ (-μ) := by
          rw [← rpow_add hn0]; ring_nf
      _ < C * (n : ℝ) ^ (-μ) := mul_lt_mul_of_pos_right hn (rpow_pos_of_pos hn0 _)
      _ ≤ |a - m / n| := h m n hn1
      _ < (n : ℝ) ^ (-q) := hm
  · rintro ⟨b, hb⟩
    let p : ℝ := max b 0 + 1
    have hp0 : 0 < p := by positivity
    have hp : ¬ LiouvilleWith p a := fun h => (le_max_left b 0).not_gt
      (lt_of_lt_of_le (lt_add_one _) (hb h))
    have hlarge : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, 1 / (n : ℝ) ^ p ≤ |a - m / n| := by
      refine (not_frequently.1 fun h => hp ⟨1, h⟩).mono fun n hn m => le_of_not_gt fun h =>
        hn ⟨m, ?_, h⟩
      exact_mod_cast ha.ne_rat (m / n)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
    let f : ℕ → ℝ := fun n => |n * a - round (n * a)| / n
    have hf (n : ℕ) (hn : 1 ≤ n) : 0 < f n := by
      refine div_pos (abs_pos.2 (sub_ne_zero.2 ?_)) (by exact_mod_cast hn)
      exact (ha.natCast_mul (by omega)).ne_int _
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 ∧ ∀ n ∈ Finset.Icc 1 N, ε ≤ f n :=
      Filter.Eventually.and (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ h => h.2)
        ((Finset.eventually_all _).2 fun n hn =>
          mem_of_superset (Ioc_mem_nhdsGT (hf n (Finset.mem_Icc.1 hn).1)) fun _ h => h.2)
    obtain ⟨ε, ⟨h1, hε⟩, hε0⟩ := (hsmall.and self_mem_nhdsWithin).exists
    refine ⟨ε, p, hε0, hp0, fun m n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rcases le_total N n with h | h
    · refine le_trans ?_ (hN n h m)
      rw [one_div, ← rpow_neg hn0.le]
      exact mul_le_of_le_one_left (rpow_nonneg hn0.le _) h1
    · calc ε * (n : ℝ) ^ (-p) ≤ ε := mul_le_of_le_one_right hε0.le
            (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.2 hp0.le))
        _ ≤ f n := hε n (Finset.mem_Icc.2 ⟨hn, h⟩)
        _ ≤ |n * a - m| / n := div_le_div_of_nonneg_right (round_le _ m) hn0.le
        _ = |a - m / n| := by
          rw [← abs_of_pos hn0, ← abs_div, abs_of_pos hn0, sub_div, mul_div_cancel_left₀ _ hn0.ne']

end Real
