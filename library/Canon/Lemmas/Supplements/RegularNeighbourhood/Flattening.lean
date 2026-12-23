/-
Regular neighbourhoods from a function that is not smooth on its zero set.
-/
import Canon.Lemmas.RegularNeighbourhood.SmoothModel
import Canon.FurtherTheorems.SmoothNeighbourhood

/-!
# Flattening a function at its zero set

A continuous function which is smooth without critical points where it is positive and small
defines smooth regular neighbourhoods of its zero set: a series of flat functions of it is smooth
everywhere.

## Main result

* `Supplements.RegularNeighbourhood.isSmoothRegularNeighbourhood_of_continuous`
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Supplements.RegularNeighbourhood

open ComparisonTheorems.RegularNeighbourhood

/-- The flat function increases where it is positive. -/
theorem expNegInvGlue_lt {s t : ℝ} (ht : 0 < t) (hst : s < t) :
    expNegInvGlue s < expNegInvGlue t := by
  rcases le_or_gt s 0 with hs | hs
  · rw [expNegInvGlue.zero_of_nonpos hs]
    exact expNegInvGlue.pos_of_pos ht
  · rw [expNegInvGlue, expNegInvGlue, if_neg hs.not_ge, if_neg ht.not_ge]
    exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hs hst))

/-- **Flattening.** A continuous function `f ≥ 0`, smooth and without critical points where it is
positive and at most `b`, with a compact sublevel set at `b`, defines regular neighbourhoods of its
zero set, although it need not be smooth there. -/
theorem isSmoothRegularNeighbourhood_of_continuous {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : IsCompact {x | f x ≤ b})
    (hs : ∀ x, 0 < f x → f x ≤ b → ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x ≠ 0) (hout : ∃ x, a < f x) :
    IsSmoothRegularNeighbourhood 3 {x | f x = 0} {x | f x ≤ a} := by
  have hb0 : 0 < b := ha.trans hab
  -- the function `k ∘ f` is constant where `f` is at least `b`
  set k : ℝ → ℝ := fun t => -expNegInvGlue (b - t) with hk
  have hks : ContDiff ℝ ∞ k := (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).neg
  have hkd : ∀ t < b, ∃ d, 0 < d ∧ HasDerivAt k d t := fun t ht => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_expNegInvGlue (sub_pos.2 ht)
    refine ⟨d, hd, ?_⟩
    have h1 : HasDerivAt (fun t => b - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub b
    have h2 := (hd'.comp t h1).neg
    rwa [mul_neg_one, neg_neg] at h2
  have hkmono : Monotone k := fun s t hst => neg_le_neg (expNegInvGlue.monotone (by linarith))
  have hklt : ∀ s t, s < b → s < t → k s < k t := fun s t hs hst =>
    neg_lt_neg (expNegInvGlue_lt (sub_pos.2 hs) (by linarith))
  have hkb : ∀ t, b ≤ t → k t = 0 := fun t ht => by
    simp [hk, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]
  -- heights that tend to zero
  set β : ℕ → ℝ := fun n => b * (1 / 2) ^ (n + 1) with hβ
  have hβ0 : ∀ n, 0 < β n := fun n => by positivity
  have hβb : ∀ n, β n < b := fun n =>
    mul_lt_of_lt_one_right hb0 (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))
  have hβlim : Tendsto β atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul b
    rwa [mul_zero] at this
  set θ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x => expNegInvGlue (k (f x) - k (β n))
  have hθ : ∀ n x, θ n x = expNegInvGlue (k (f x) - k (β n)) := fun _ _ => rfl
  have hθs : ∀ n, ContDiff ℝ ∞ (θ n) := fun n => contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_or_ge (f x) (β n) with h1 | h1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hf.continuousAt.eventually_lt_const h1] with y hy
      exact expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (hkmono hy.le))
    rcases le_or_gt (f x) b with h2 | h2
    · exact expNegInvGlue.contDiff.contDiffAt.comp x
        ((hks.contDiffAt.comp x (hs x ((hβ0 n).trans_le h1) h2).1).sub contDiffAt_const)
    · refine (contDiffAt_const (c := expNegInvGlue (0 - k (β n)))).congr_of_eventuallyEq ?_
      filter_upwards [hf.continuousAt.eventually_const_lt h2] with y hy
      rw [hθ, hkb _ hy.le]
  have hθb : ∀ n j, ∃ B, ∀ x, ‖iteratedFDeriv ℝ j (θ n) x‖ ≤ B := fun n j => by
    refine exists_bound_iteratedFDeriv (hθs n) (b := expNegInvGlue (0 - k (β n)))
      (HasCompactSupport.intro hb fun x hx => ?_) j
    rw [hθ, hkb _ (not_le.1 hx).le, sub_self]
  obtain ⟨c, hc, hρ, hsum, hderiv⟩ := exists_smooth_series hθs hθb
  have hθ0 : ∀ n x, 0 ≤ c n * θ n x := fun n x => mul_nonneg (hc n).le (expNegInvGlue.nonneg _)
  have hle : ∀ n x, c n * θ n x ≤ ∑' n, c n * θ n x := fun n x =>
    (hsum x).le_tsum n fun i _ => hθ0 i x
  have hex : ∀ t, 0 < t → ∃ n, k (β n) < k t := fun t ht => by
    obtain ⟨n, hn⟩ := (hβlim.eventually_lt_const ht).exists
    exact ⟨n, hklt _ _ (hβb n) hn⟩
  -- the value of the series at the level `a`
  set v : ℕ → ℝ := fun n => c n * expNegInvGlue (k a - k (β n))
  have hv0 : ∀ n, 0 ≤ v n := fun n => mul_nonneg (hc n).le (expNegInvGlue.nonneg _)
  have hvle : ∀ x, a ≤ f x → ∀ n, v n ≤ c n * θ n x := fun x hx n =>
    mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (sub_le_sub_right (hkmono hx) _)) (hc n).le
  have hvs : Summable v := by
    obtain ⟨x, hx⟩ := hout
    exact .of_nonneg_of_le hv0 (hvle x hx.le) (hsum x)
  obtain ⟨m, hm⟩ := hex a ha
  refine ⟨hb.of_isClosed_subset (isClosed_le hf continuous_const) fun x hx => le_trans hx hab.le,
    fun x => ∑' n, c n * θ n x, ∑' n, v n, ?_, hρ.contMDiff, fun x => tsum_nonneg fun n => hθ0 n x,
    fun x => ⟨fun h => ?_, fun h => ?_⟩, ?_, fun x hx hxX h => ?_⟩
  · exact (mul_pos (hc m) (expNegInvGlue.pos_of_pos (sub_pos.2 hm))).trans_le
      (hvs.le_tsum m fun i _ => hv0 i)
  · by_contra hx
    obtain ⟨n, hn⟩ := hex (f x) ((h0 x).lt_of_ne' hx)
    exact ((hle n x).trans_eq h).not_gt (mul_pos (hc n) (expNegInvGlue.pos_of_pos (sub_pos.2 hn)))
  · refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [hθ, expNegInvGlue.zero_of_nonpos, mul_zero]
    rw [mem_ofPred_eq] at h
    rw [h]
    exact sub_nonpos.2 (hkmono (hβ0 n).le)
  · ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun hx => (hsum x).tsum_le_tsum (fun n => ?_) hvs, fun hx => not_lt.1 fun hlt => ?_⟩
    · exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (sub_le_sub_right (hkmono hx) _))
        (hc n).le
    · refine hx.not_gt (hvs.tsum_lt_tsum (hvle x hlt.le) (i := m) ?_ (hsum x))
      exact mul_lt_mul_of_pos_left (expNegInvGlue_lt (sub_pos.2 (hm.trans (hklt _ _ hab hlt)))
        (sub_lt_sub_right (hklt _ _ hab hlt) _)) (hc m)
  · -- each term increases in a direction in which `f` does, and one of them strictly
    rw [mfderiv_eq_fderiv] at h
    have hx0 : 0 < f x := (h0 x).lt_of_ne' hxX
    have hxb : f x < b := lt_of_le_of_lt hx hab
    obtain ⟨hfx, hfx'⟩ := hs x hx0 hxb.le
    obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ f x w := by
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hfx'
      rcases lt_or_gt_of_ne hw with h1 | h1
      · exact ⟨-w, by rw [map_neg]; exact neg_pos.2 h1⟩
      · exact ⟨w, h1⟩
    obtain ⟨d, hd, hkx⟩ := hkd _ hxb
    have hterm : ∀ n, 0 ≤ c n * fderiv ℝ (θ n) x w ∧
        (k (β n) < k (f x) → 0 < c n * fderiv ℝ (θ n) x w) := fun n => by
      have h1 : HasFDerivAt (fun y => k (f y) - k (β n)) (d • fderiv ℝ f x) x :=
        (hkx.comp_hasFDerivAt x (hfx.differentiableAt (by simp)).hasFDerivAt).sub_const _
      rcases lt_or_ge (k (β n)) (k (f x)) with h2 | h2
      · obtain ⟨d', hd', h3⟩ := exists_hasDerivAt_expNegInvGlue (sub_pos.2 h2)
        have h4 : fderiv ℝ (θ n) x w = d' * (d * fderiv ℝ f x w) := by
          rw [show θ n = expNegInvGlue ∘ fun y => k (f y) - k (β n) from rfl,
            (h3.comp_hasFDerivAt x h1).fderiv]
          rfl
        have h5 : 0 < c n * fderiv ℝ (θ n) x w := by
          rw [h4]
          have := hc n
          positivity
        exact ⟨h5.le, fun _ => h5⟩
      · have h3 : IsLocalMin (θ n) x := Eventually.of_forall fun y => by
          rw [hθ, hθ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h2)]
          exact expNegInvGlue.nonneg _
        rw [h3.fderiv_eq_zero]
        simp [h2.not_gt]
    obtain ⟨n, hn⟩ := hex (f x) hx0
    have h1 := hasSum_lt (fun n => (hterm n).1) ((hterm n).2 hn) hasSum_zero (hderiv x w)
    rw [h] at h1
    exact lt_irrefl _ h1

end Supplements.RegularNeighbourhood
