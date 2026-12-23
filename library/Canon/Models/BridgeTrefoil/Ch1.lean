import Canon.Models.BridgeTrefoil.Statement
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Field.Periodic

noncomputable section

open Function Set Real

namespace BridgeTrefoil

/-- (1a) holds: a continuous `2π`-periodic function takes a greatest value. -/
theorem holds_owed_1a_top : owed_1a_top := by
  intro h hc hp
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * π)) hc.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨y, hy, hty⟩ := hp.exists_mem_Ico₀ (by positivity) t
  rw [hty]
  exact isMaxOn_iff.1 ht₀ y (Ico_subset_Icc_self hy)

/-- A continuous function with no local maximum strictly inside `(t₀, t₀ + 2π)` has no hump
there: no `x < z < w` in `[t₀, t₀ + 2π]` with `h x ≤ h z` and `h w ≤ h z`. -/
theorem no_hump {h : ℝ → ℝ} {t₀ : ℝ} (hc : Continuous h)
    (hno : ∀ c ∈ Ioo t₀ (t₀ + 2 * π), ¬ IsLocalMax h c) {x z w : ℝ} (hx : t₀ ≤ x)
    (hxz : x < z) (hzw : z < w) (hw : w ≤ t₀ + 2 * π) (h1 : h x ≤ h z) (h2 : h w ≤ h z) :
    False := by
  obtain ⟨c, hcJ, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hxz.trans hzw).le)
    hc.continuousOn
  by_cases hcz : h c ≤ h z
  · have hz : IsMaxOn h (Icc x w) z := fun t ht => (isMaxOn_iff.1 hcmax t ht).trans hcz
    exact hno z ⟨by linarith, by linarith⟩ (hz.isLocalMax (Icc_mem_nhds hxz hzw))
  · push Not at hcz
    have hcx : x < c := lt_of_le_of_ne hcJ.1 (fun e => by rw [← e] at hcz; linarith)
    have hcw : c < w := lt_of_le_of_ne hcJ.2 (fun e => by rw [e] at hcz; linarith)
    exact hno c ⟨by linarith, by linarith⟩ (hcmax.isLocalMax (Icc_mem_nhds hcx hcw))

/-- (1b) holds: a continuous `2π`-periodic function with its greatest value at `t₀` and no local
maximum off `t₀ + 2πℤ` falls strictly from `t₀` to a bottom `m` and rises strictly from `m` to
`t₀ + 2π`; the bottom is a least value on the period. -/
theorem holds_owed_1b_valley : owed_1b_valley := by
  intro h t₀ hc hp htop hloc
  have h2π : 0 < 2 * π := by positivity
  have hno : ∀ c ∈ Ioo t₀ (t₀ + 2 * π), ¬ IsLocalMax h c := by
    rintro c ⟨hc1, hc2⟩ hmax
    obtain ⟨n, rfl⟩ := hloc c hmax
    have hn0 : (0 : ℝ) < n := by
      by_contra hh
      push Not at hh
      nlinarith
    have hn1 : (n : ℝ) < 1 := by
      by_contra hh
      push Not at hh
      nlinarith
    have a : (0 : ℤ) < n := by exact_mod_cast hn0
    have b : n < (1 : ℤ) := by exact_mod_cast hn1
    omega
  obtain ⟨m, hmI, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : t₀ ≤ t₀ + 2 * π)) hc.continuousOn
  have hmin' : ∀ t ∈ Icc t₀ (t₀ + 2 * π), h m ≤ h t := fun t ht => isMinOn_iff.1 hmin t ht
  have hend : h (t₀ + 2 * π) = h t₀ := hp t₀
  have hπI : t₀ + π ∈ Icc t₀ (t₀ + 2 * π) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hlow : h m < h t₀ := by
    by_contra hh
    push Not at hh
    exact no_hump hc hno le_rfl (by linarith [pi_pos] : t₀ < t₀ + π)
      (by linarith [pi_pos] : t₀ + π < t₀ + 2 * π) le_rfl (hh.trans (hmin' _ hπI))
      (by rw [hend]; exact hh.trans (hmin' _ hπI))
  have hm1 : t₀ < m := lt_of_le_of_ne hmI.1 (fun e => by rw [← e] at hlow; exact lt_irrefl _ hlow)
  have hm2 : m < t₀ + 2 * π :=
    lt_of_le_of_ne hmI.2 (fun e => by rw [e, hend] at hlow; exact lt_irrefl _ hlow)
  refine ⟨m, hm1, hm2, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · by_contra hh
    push Not at hh
    rcases hy.2.lt_or_eq with hym | heq
    · exact no_hump hc hno hx.1 hxy hym hm2.le hh (hmin' y ⟨by linarith [hx.1], by linarith⟩)
    · have hxm : x < m := heq ▸ hxy
      have hxm' : h x ≤ h m := heq ▸ hh
      have hzI : (x + m) / 2 ∈ Icc t₀ (t₀ + 2 * π) := ⟨by linarith [hx.1], by linarith⟩
      exact no_hump hc hno hx.1 (by linarith : x < (x + m) / 2) (by linarith : (x + m) / 2 < m)
        hm2.le (hxm'.trans (hmin' _ hzI)) (hmin' _ hzI)
  · by_contra hh
    push Not at hh
    rcases hx.1.lt_or_eq with hmx | heq
    · exact no_hump hc hno hm1.le hmx hxy hy.2 (hmin' x ⟨by linarith, by linarith [hy.2]⟩) hh
    · have hmy : m < y := heq ▸ hxy
      have hy' : h y ≤ h m := heq ▸ hh
      have hzI : (m + y) / 2 ∈ Icc t₀ (t₀ + 2 * π) := ⟨by linarith, by linarith [hy.2]⟩
      exact no_hump hc hno hm1.le (by linarith : m < (m + y) / 2) (by linarith : (m + y) / 2 < y)
        hy.2 (hmin' _ hzI) (hy'.trans (hmin' _ hzI))

/-- (1c) holds: the bottom of a valley is unique and lies strictly below the top. -/
theorem holds_owed_1c_bottom : owed_1c_bottom := by
  rintro h t₀ m m' ⟨h1, h2, ha, hm⟩ ⟨h1', h2', ha', hm'⟩
  refine ⟨?_, ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact lt_asymm (ha' ⟨h1.le, hlt.le⟩ ⟨h1'.le, le_rfl⟩ hlt)
      (hm ⟨le_rfl, h2.le⟩ ⟨hlt.le, h2'.le⟩ hlt)
  · exact lt_asymm (ha ⟨h1'.le, hlt.le⟩ ⟨h1.le, le_rfl⟩ hlt)
      (hm' ⟨le_rfl, h2'.le⟩ ⟨hlt.le, h2.le⟩ hlt)

end BridgeTrefoil
