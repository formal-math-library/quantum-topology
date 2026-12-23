/-
A path of a convex piece of the plane between two disjoint closed sets.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Free paths

In a compact convex set of the plane let two disjoint closed sets be given and two points off
both. If a path between the points avoids the first set and another path avoids the second, a
path avoids both: else the angle of a function that is `exp (i π φ)` on the points reached and its
conjugate elsewhere, with `φ` zero on one set and one on the other, would turn along the two
paths by different amounts.

## Main results

* `Manifold3.SeifertIsotopy.exists_path_off_union`
-/

open Set Function Topology Filter Complex
open scoped Real unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A continuous angle along a path that never is a multiple of `2 π` apart from `c` stays in one
turn. -/
private theorem exists_turn {f : I → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ t, ∀ m : ℤ, f t ≠ c + m * (2 * π)) :
    ∃ m : ℤ, ∀ t, c + m * (2 * π) < f t ∧ f t < c + (m + 1) * (2 * π) := by
  have hpi := Real.two_pi_pos
  refine ⟨⌊(f 0 - c) / (2 * π)⌋, fun t => ?_⟩
  set m := ⌊(f 0 - c) / (2 * π)⌋
  have h1 := Int.floor_le ((f 0 - c) / (2 * π))
  have h2 := Int.lt_floor_add_one ((f 0 - c) / (2 * π))
  rw [le_div_iff₀ hpi] at h1
  rw [div_lt_iff₀ hpi] at h2
  have hlo : c + m * (2 * π) < f 0 := lt_of_le_of_ne (by linarith) fun e => h 0 m e.symm
  have hc : IsPreconnected (range f) := isPreconnected_range hf
  constructor <;> by_contra! hle
  · obtain ⟨u, hu⟩ := hc.ordConnected.out ⟨t, rfl⟩ ⟨0, rfl⟩ ⟨hle, hlo.le⟩
    exact h u m hu
  · obtain ⟨u, hu⟩ := hc.ordConnected.out ⟨0, rfl⟩ ⟨t, rfl⟩
      (show c + (m + 1) * (2 * π) ∈ Icc (f 0) (f t) from ⟨by linarith, hle⟩)
    exact h u (m + 1) (by push_cast; exact hu)

/-- **A path off both sets.** -/
theorem exists_path_off_union {R U V : Set ℂ} (hR : Convex ℝ R) (hRk : IsCompact R)
    (hU : IsClosed U) (hV : IsClosed V) (hUV : Disjoint U V) {a b : ℂ} (γ δ : Path a b)
    (hγR : ∀ t, γ t ∈ R) (hγ : ∀ t, γ t ∉ V) (hδR : ∀ t, δ t ∈ R) (hδ : ∀ t, δ t ∉ U)
    (haU : a ∉ U) (hbV : b ∉ V) : JoinedIn (R \ (U ∪ V)) a b := by
  classical
  by_contra hjoin
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · refine hjoin ⟨γ, fun t => ⟨hγR t, ?_⟩⟩
    simp only [hUe, empty_union]
    exact hγ t
  rcases V.eq_empty_or_nonempty with hVe | hVne
  · refine hjoin ⟨δ, fun t => ⟨hδR t, ?_⟩⟩
    simp only [hVe, union_empty]
    exact hδ t
  set φ : ℂ → ℝ := fun z => Metric.infDist z U / (Metric.infDist z U + Metric.infDist z V)
  have hden : ∀ z, 0 < Metric.infDist z U + Metric.infDist z V := fun z => by
    rcases lt_or_eq_of_le (Metric.infDist_nonneg (x := z) (s := U)) with h | h
    · linarith [Metric.infDist_nonneg (x := z) (s := V)]
    · have hzU := (hU.mem_iff_infDist_zero hUne).2 h.symm
      have hne : Metric.infDist z V ≠ 0 := fun e =>
        disjoint_left.1 hUV hzU ((hV.mem_iff_infDist_zero hVne).2 e)
      have := lt_of_le_of_ne (Metric.infDist_nonneg (x := z) (s := V)) hne.symm
      linarith
  have hφc : Continuous φ := (Metric.continuous_infDist_pt U).div
    ((Metric.continuous_infDist_pt U).add (Metric.continuous_infDist_pt V)) fun z => (hden z).ne'
  have hφU : ∀ z ∈ U, φ z = 0 := fun z hz => by simp [φ, Metric.infDist_zero_of_mem hz]
  have hφV : ∀ z ∈ V, φ z = 1 := fun z hz => by
    have := (hden z).ne'
    simp only [φ, Metric.infDist_zero_of_mem hz, add_zero] at this ⊢
    exact div_self this
  have hφ01 : ∀ z, φ z ∈ Icc (0 : ℝ) 1 := fun z => ⟨div_nonneg Metric.infDist_nonneg (hden z).le,
    (div_le_one (hden z)).2 (le_add_of_nonneg_right Metric.infDist_nonneg)⟩
  have hφ1 : ∀ z ∉ V, φ z < 1 := fun z hz => by
    rw [div_lt_one (hden z), lt_add_iff_pos_right]
    exact (hV.notMem_iff_infDist_pos hVne).1 hz
  have hφ0 : ∀ z ∉ U, 0 < φ z := fun z hz =>
    div_pos ((hU.notMem_iff_infDist_pos hUne).1 hz) (hden z)
  set Ω := {z : ℂ | JoinedIn (R \ (U ∪ V)) a z}
  set f : ℂ → ℂ := fun z => Complex.exp ((if z ∈ Ω then (π * φ z : ℝ) else -(π * φ z) : ℝ) * Complex.I)
  -- next to a point off both sets all points are reached, or none
  have hloc : ∀ z ∈ R, z ∉ U ∪ V → ∀ᶠ w in 𝓝[R] z, w ∈ Ω ↔ z ∈ Ω := by
    intro z hz hzn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.union hV).isOpen_compl z hzn
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hε), self_mem_nhdsWithin]
      with w hw hwR
    have hj : JoinedIn (R \ (U ∪ V)) z w := ((((convex_ball z ε).inter hR).isPathConnected
      ⟨z, Metric.mem_ball_self hε, hz⟩).joinedIn z ⟨Metric.mem_ball_self hε, hz⟩ w
      ⟨hw, hwR⟩).mono fun x hx => ⟨hx.2, hball hx.1⟩
    exact ⟨fun h => h.trans hj.symm, fun h => h.trans hj⟩
  have hf : ContinuousOn f R := by
    intro z hz
    by_cases hzn : z ∈ U ∪ V
    · -- there the two angles give one point of the circle
      have hkey : Tendsto (fun w => Complex.exp ((π * φ w : ℝ) * Complex.I)) (𝓝[R] z) (𝓝 (f z)) ∧
          Tendsto (fun w => Complex.exp ((-(π * φ w) : ℝ) * Complex.I)) (𝓝[R] z) (𝓝 (f z)) := by
        have e : Complex.exp ((π * φ z : ℝ) * Complex.I) = Complex.exp ((-(π * φ z) : ℝ) * Complex.I) := by
          rcases hzn with h | h
          · simp [hφU z h]
          · simp [hφV z h, Complex.exp_neg, Complex.exp_pi_mul_I]
        have hfz : f z = Complex.exp ((π * φ z : ℝ) * Complex.I) := by
          simp only [f]
          split_ifs
          · rfl
          · exact e.symm
        constructor
        · rw [hfz]
          exact ((by fun_prop : Continuous fun w => Complex.exp ((π * φ w : ℝ) * Complex.I)).tendsto z
            ).mono_left nhdsWithin_le_nhds
        · rw [hfz, e]
          exact ((by fun_prop : Continuous fun w => Complex.exp ((-(π * φ w) : ℝ) * Complex.I)).tendsto z
            ).mono_left nhdsWithin_le_nhds
      refine (hkey.1.if' (p := fun w => w ∈ Ω) hkey.2).congr fun w => ?_
      simp only [f]
      split_ifs <;> rfl
    · refine ContinuousWithinAt.congr_of_eventuallyEq ?_ ?_ rfl
        (f := fun w => Complex.exp ((if z ∈ Ω then (π * φ w : ℝ) else -(π * φ w) : ℝ) * Complex.I))
      · split_ifs <;> exact (by fun_prop : Continuous _).continuousWithinAt
      · filter_upwards [hloc z hz hzn] with w hw
        simp only [f, hw]
  obtain ⟨L, hL, hexp⟩ := ContinuousLog.hasLogOn_of_isCompact_convex hRk hR hf
    fun z _ => Complex.exp_ne_zero _
  set F : ℂ → ℝ := fun z => (L z).im
  have hang : ∀ z ∈ R, ∃ m : ℤ,
      F z = (if z ∈ Ω then π * φ z else -(π * φ z)) + m * (2 * π) := fun z hz => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp z hz).symm
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simpa [F] using this
  have haΩ : a ∈ Ω := JoinedIn.refl ⟨by simpa using hγR 0, fun h =>
    h.elim haU fun h => hγ 0 (by simpa using h)⟩
  have hFc : ∀ {γ : Path a b}, (∀ t, γ t ∈ R) → Continuous fun t => F (γ t) := fun h =>
    Complex.continuous_im.comp (hL.comp_continuous (Path.continuous _) h)
  -- along the first path the angle is never half a turn
  have hpos : ∀ t, φ (γ t) < 1 → ∀ m : ℤ, F (γ t) ≠ π + m * (2 * π) := fun t ht m e => by
    obtain ⟨j, hj⟩ := hang _ (hγR t)
    have h0 := (hφ01 (γ t)).1
    rw [e] at hj
    split_ifs at hj
    · have h1 : φ (γ t) = 1 + 2 * ((m : ℝ) - j) := by nlinarith [Real.pi_pos]
      have h2 : ((-1 : ℤ) : ℝ) < (m - j : ℤ) := by push_cast; linarith
      have h3 : ((m - j : ℤ) : ℝ) < (0 : ℤ) := by push_cast; linarith
      norm_cast at h2 h3
      omega
    · have h1 : φ (γ t) = -1 + 2 * ((j : ℝ) - m) := by nlinarith [Real.pi_pos]
      have h2 : ((0 : ℤ) : ℝ) < (j - m : ℤ) := by push_cast; linarith
      have h3 : ((j - m : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
      norm_cast at h2 h3
      omega
  have hneg : ∀ t, 0 < φ (δ t) → ∀ m : ℤ, F (δ t) ≠ 0 + m * (2 * π) := fun t ht m e => by
    obtain ⟨j, hj⟩ := hang _ (hδR t)
    have h0 := (hφ01 (δ t)).2
    rw [e] at hj
    split_ifs at hj
    · have h1 : φ (δ t) = 2 * ((m : ℝ) - j) := by nlinarith [Real.pi_pos]
      have h2 : ((0 : ℤ) : ℝ) < (m - j : ℤ) := by push_cast; linarith
      have h3 : ((m - j : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
      norm_cast at h2 h3
      omega
    · have h1 : φ (δ t) = 2 * ((j : ℝ) - m) := by nlinarith [Real.pi_pos]
      have h2 : ((0 : ℤ) : ℝ) < (j - m : ℤ) := by push_cast; linarith
      have h3 : ((j - m : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
      norm_cast at h2 h3
      omega
  -- so the two paths turn by different amounts
  obtain ⟨j, hj⟩ := exists_turn (hFc hγR) fun t m => hpos t (hφ1 _ (hγ t)) m
  obtain ⟨k, hk⟩ := exists_turn (hFc hδR) fun t m => hneg t (hφ0 _ (hδ t)) m
  obtain ⟨p, hp⟩ := hang a (by simpa using hγR 0)
  obtain ⟨q, hq⟩ := hang b (by simpa using hγR 1)
  rw [if_pos haΩ] at hp
  rw [if_neg (show b ∉ Ω from hjoin)] at hq
  have a1 := hφ1 a (by simpa using hγ 0)
  have a0 := hφ0 a haU
  have b1 := hφ1 b hbV
  have b0 := hφ0 b (by simpa using hδ 1)
  obtain ⟨ja, ja'⟩ := hj 0
  obtain ⟨jb, jb'⟩ := hj 1
  obtain ⟨ka, ka'⟩ := hk 0
  obtain ⟨kb, kb'⟩ := hk 1
  simp only [Path.source, Path.target, hp, hq] at ja ja' jb jb' ka ka' kb kb'
  have hpi := Real.pi_pos
  -- the same turn on one path, the next one on the other
  have e1 : ((p : ℝ) - j) = 1 := by
    have h1 : ((0 : ℤ) : ℝ) < (p - j : ℤ) := by push_cast; nlinarith
    have h2 : ((p - j : ℤ) : ℝ) < (2 : ℤ) := by push_cast; nlinarith
    norm_cast at h1 h2
    exact_mod_cast (by omega : p - j = 1)
  have e2 : ((q : ℝ) - j) = 1 := by
    have h1 : ((0 : ℤ) : ℝ) < (q - j : ℤ) := by push_cast; nlinarith
    have h2 : ((q - j : ℤ) : ℝ) < (2 : ℤ) := by push_cast; nlinarith
    norm_cast at h1 h2
    exact_mod_cast (by omega : q - j = 1)
  have e3 : ((p : ℝ) - k) = 0 := by
    have h1 : ((-1 : ℤ) : ℝ) < (p - k : ℤ) := by push_cast; nlinarith
    have h2 : ((p - k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; nlinarith
    norm_cast at h1 h2
    exact_mod_cast (by omega : p - k = 0)
  have e4 : ((q : ℝ) - k) = 1 := by
    have h1 : ((0 : ℤ) : ℝ) < (q - k : ℤ) := by push_cast; nlinarith
    have h2 : ((q - k : ℤ) : ℝ) < (2 : ℤ) := by push_cast; nlinarith
    norm_cast at h1 h2
    exact_mod_cast (by omega : q - k = 1)
  linarith

end Manifold3.SeifertIsotopy

end
