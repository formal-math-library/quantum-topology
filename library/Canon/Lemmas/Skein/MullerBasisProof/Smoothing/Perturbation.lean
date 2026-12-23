/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moving the first coordinate of an embedded band towards the parameter

An injective immersion of a compact convex set shortens distances at most by a fixed factor.
So when the first coordinate `x` of an embedded rectangle, or of an embedded strip of degree one,
is replaced by `(1 - u) x + u t` with `u` small, `t` being the parameter along the band, the map
stays injective.

## Main statements

* `Skein.MullerSmoothing.exists_pos_mul_norm_sub_le`: the factor.
* `Skein.MullerSmoothing.exists_pos_forall_injOn_lerp_fst`: injectivity of the perturbed
  rectangle.
* `Skein.MullerSmoothing.exists_pos_forall_injOn_lerp_fst_periodic`: injectivity of the
  perturbed strip.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Skein.MullerSmoothing

/-- An injective immersion of a compact convex set is bounded below on differences. -/
theorem exists_pos_mul_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKu : UniqueDiffOn ℝ K) (hg : ContDiffOn ℝ 1 g K)
    (hinj : InjOn g K) (hd : ∀ p ∈ K, Function.Injective (fderivWithin ℝ g K p)) :
    ∃ c > 0, ∀ p ∈ K, ∀ q ∈ K, c * ‖p - q‖ ≤ ‖g p - g q‖ := by
  have hgc : ContinuousOn g K := hg.continuousOn
  suffices h : ∃ c > 0, ∀ z ∈ K ×ˢ K, c * ‖z.1 - z.2‖ ≤ ‖g z.1 - g z.2‖ by
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, fun p hp q hq => h (p, q) ⟨hp, hq⟩⟩
  refine (hK.prod hK).induction_on
    (p := fun s => ∃ c > 0, ∀ z ∈ s, c * ‖z.1 - z.2‖ ≤ ‖g z.1 - g z.2‖) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun z hz => hz.elim⟩
  · rintro s t hst ⟨c, hc, h⟩
    exact ⟨c, hc, fun z hz => h z (hst hz)⟩
  · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    refine ⟨min c c', lt_min hc hc', fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (h z hz)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (h' z hz)
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨c, hc, hanti⟩ := (fderivWithin ℝ g K p).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 (hd p hp))
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hpos : 0 < (2 * (c : ℝ))⁻¹ := by positivity
    obtain ⟨δ, hδ, hδK⟩ := Metric.continuousWithinAt_iff.1
      (hg.continuousOn_fderivWithin hKu le_rfl p hp) _ hpos
    refine ⟨(Metric.ball p δ ∩ K) ×ˢ (Metric.ball p δ ∩ K), ?_, (2 * (c : ℝ))⁻¹, hpos, ?_⟩
    · rw [nhdsWithin_prod_eq]
      exact prod_mem_prod (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ))
          self_mem_nhdsWithin)
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ)) self_mem_nhdsWithin)
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    have hb := ((convex_ball p δ).inter hKc).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := fderivWithin ℝ g K p)
      (fun z hz => ((hg.differentiableOn (by simp)) z hz.2).hasFDerivWithinAt.mono
        inter_subset_right)
      (fun z hz => (by
        have := hδK hz.2 hz.1
        rw [dist_eq_norm] at this
        exact this.le)) hx hy
    have h1 : ‖y - x‖ ≤ c * ‖fderivWithin ℝ g K p (y - x)‖ :=
      ZeroHomClass.bound_of_antilipschitz (fderivWithin ℝ g K p).toLinearMap hanti _
    have h2 : ‖fderivWithin ℝ g K p (y - x)‖ ≤ ‖g y - g x‖ + (2 * (c : ℝ))⁻¹ * ‖y - x‖ := by
      have := norm_sub_norm_le (fderivWithin ℝ g K p (y - x)) (g y - g x)
      rw [norm_sub_rev (fderivWithin ℝ g K p (y - x))] at this
      linarith
    show (2 * (c : ℝ))⁻¹ * ‖y - x‖ ≤ ‖g y - g x‖
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hc'.le)
    have h4 : (c : ℝ) * ((2 * (c : ℝ))⁻¹ * ‖y - x‖) = ‖y - x‖ / 2 := by field_simp
    have h5 : (2 * (c : ℝ))⁻¹ * ‖y - x‖ = ‖y - x‖ / (2 * c) := inv_mul_eq_div _ _
    rw [h5, div_le_iff₀ (by positivity)]
    linarith
  · have hne : g p ≠ g q := fun h => hpq (hinj hp hq h)
    have h1 : 0 < ‖g p - g q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨c, hc, hlt⟩ : ∃ c > 0, c * ‖p - q‖ < ‖g p - g q‖ := by
      refine ⟨‖g p - g q‖ / (‖p - q‖ + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (p - q)]
    have hf : ContinuousWithinAt (fun z : E × E => ‖g z.1 - g z.2‖ - c * ‖z.1 - z.2‖) (K ×ˢ K)
        (p, q) := by
      refine (ContinuousWithinAt.sub ?_ ?_).norm.sub ?_
      · exact (hgc p hp).comp (x := (p, q)) continuous_fst.continuousWithinAt fun z hz => hz.1
      · exact (hgc q hq).comp (x := (p, q)) continuous_snd.continuousWithinAt fun z hz => hz.2
      · exact (continuous_const.mul (continuous_fst.sub continuous_snd).norm).continuousWithinAt
    refine ⟨_, hf.eventually (lt_mem_nhds (sub_pos.2 hlt)), c, hc, fun z hz => ?_⟩
    have hz' : 0 < ‖g z.1 - g z.2‖ - c * ‖z.1 - z.2‖ := hz
    linarith

variable {g : ℝ × ℝ → ℝ × ℝ}

/-- Two points with one image under the perturbed map are equal, if the map is bounded below on
their difference. -/
theorem eq_of_lerp_fst_eq {c u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (huc : u < c * (1 - u))
    {p q : ℝ × ℝ} (hc : c * ‖p - q‖ ≤ ‖g p - g q‖)
    (h1 : (1 - u) * (g p).1 + u * p.1 = (1 - u) * (g q).1 + u * q.1) (h2 : (g p).2 = (g q).2) :
    p = q := by
  have h3 : (1 - u) * ((g p).1 - (g q).1) = u * (q.1 - p.1) := by linarith
  have h4 : ‖g p - g q‖ = |(g p).1 - (g q).1| := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, h2, sub_self, norm_zero, Real.norm_eq_abs,
      max_eq_left (abs_nonneg _)]
  have h5 : |q.1 - p.1| ≤ ‖p - q‖ := by
    rw [abs_sub_comm, Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs]
    exact le_max_left _ _
  have h6 : (1 - u) * |(g p).1 - (g q).1| = u * |q.1 - p.1| := by
    have := congrArg abs h3
    rwa [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hu] at this
  rw [h4] at hc
  by_contra hne
  have h7 : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h8 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 - u by linarith)
  have h9 := mul_le_mul_of_nonneg_left h5 hu
  nlinarith

/-- **A rectangle with slightly moved first coordinate stays embedded.** -/
theorem exists_pos_forall_injOn_lerp_fst
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)) :
    ∃ κ > 0, ∀ u ∈ Icc (0 : ℝ) κ, InjOn (fun p => ((1 - u) * (g p).1 + u * p.1, (g p).2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨c, hc, hb⟩ := exists_pos_mul_norm_sub_le (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) hg hinj hd
  refine ⟨c / (2 * (c + 1)), by positivity, fun u hu p hp q hq hpq => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hpq
  have h1 : u * (2 * (c + 1)) ≤ c := (le_div_iff₀ (by positivity)).1 hu.2
  exact eq_of_lerp_fst_eq hu.1 (by nlinarith) (by nlinarith) (hb p hp q hq) e1 e2

/-- **A strip of degree one with slightly moved first coordinate stays embedded.** -/
theorem exists_pos_forall_injOn_lerp_fst_periodic
    (hg : ContDiffOn ℝ 1 g (univ ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn g (univ ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ, g (t + k, s) = g (t, s) + ((k : ℝ), 0))
    (hd : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ g (univ ×ˢ Icc (-1 : ℝ) 1) p)) :
    ∃ κ > 0, ∀ u ∈ Icc (0 : ℝ) κ, InjOn (fun p => ((1 - u) * (g p).1 + u * p.1, (g p).2))
      (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have hbox : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ univ ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (subset_univ _) Subset.rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (f := fun p => (g p).1 - p.1)
    (((hg.fst).continuousOn.mono hbox).sub continuous_fst.continuousOn)
  have hMall : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, |(g p).1 - p.1| ≤ M := by
    intro p hp
    have h1 := hM (Int.fract p.1, p.2) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp.2⟩
    have h2 := congrArg Prod.fst (hper (Int.fract p.1) p.2 hp.2 ⌊p.1⌋)
    rw [Int.fract_add_floor, Prod.fst_add] at h2
    rw [Real.norm_eq_abs] at h1
    have h3 : (g p).1 - p.1 = (g (Int.fract p.1, p.2)).1 - Int.fract p.1 := by
      have := Int.fract_add_floor p.1
      linarith
    rw [h3]
    exact h1
  obtain ⟨B, hB, hBM⟩ : ∃ B : ℝ, 1 ≤ B ∧ 4 * M + 1 ≤ B :=
    ⟨max 1 (4 * M + 1), le_max_left _ _, le_max_right _ _⟩
  have hKsub : Icc (-B) B ×ˢ Icc (-1 : ℝ) 1 ⊆ univ ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (subset_univ _) Subset.rfl
  have hu : UniqueDiffOn ℝ (Icc (-B) B ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨c, hc, hb⟩ := exists_pos_mul_norm_sub_le (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _)) hu (hg.mono hKsub) (hinj.mono hKsub) fun p hp => by
      rw [fderivWithin_subset hKsub (hu p hp) ((hg.differentiableOn (by simp)) p (hKsub hp))]
      exact hd p (hKsub hp)
  refine ⟨min (1 / 2) (c / (2 * (c + 1))), by positivity, fun u hu p hp q hq hpq => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hpq
  have hu2 : u ≤ 1 / 2 := hu.2.trans (min_le_left _ _)
  have h1 : u * (2 * (c + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (hu.2.trans (min_le_right _ _))
  -- the two parameters differ by at most `2 M`
  have hd2 : |p.1 - q.1| ≤ 2 * M := by
    have a := abs_le.1 (hMall p hp)
    have b := abs_le.1 (hMall q hq)
    have a' := hMall p hp
    have e : p.1 - q.1 = (1 - u) * (((g q).1 - q.1) - ((g p).1 - p.1)) := by linarith
    rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u)]
    calc (1 - u) * |((g q).1 - q.1) - ((g p).1 - p.1)|
        ≤ 1 * |((g q).1 - q.1) - ((g p).1 - p.1)| :=
          mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg _)
      _ ≤ 2 * M := by rw [one_mul, abs_le]; constructor <;> linarith
  -- move both to the compact box
  set k : ℤ := ⌊p.1⌋ with hk
  have hfl := Int.floor_le p.1
  have hlt := Int.lt_floor_add_one p.1
  have hd3 := abs_le.1 hd2
  have hp' : (p.1 - k, p.2) ∈ Icc (-B) B ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hp.2⟩
  have hq' : (q.1 - k, q.2) ∈ Icc (-B) B ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hq.2⟩
  have hp'' := hper (p.1 - k) p.2 hp.2 k
  have hq'' := hper (q.1 - k) q.2 hq.2 k
  rw [sub_add_cancel] at hp'' hq''
  have hp1 := congrArg Prod.fst hp''
  have hp2 := congrArg Prod.snd hp''
  have hq1 := congrArg Prod.fst hq''
  have hq2 := congrArg Prod.snd hq''
  simp only [Prod.fst_add, Prod.snd_add, add_zero] at hp1 hp2 hq1 hq2
  have h := eq_of_lerp_fst_eq (c := c) hu.1 (by linarith) (by nlinarith) (hb _ hp' _ hq')
    (by
      show (1 - u) * (g (p.1 - k, p.2)).1 + u * (p.1 - k) =
        (1 - u) * (g (q.1 - k, q.2)).1 + u * (q.1 - k)
      linear_combination e1 - (1 - u) * hp1 + (1 - u) * hq1)
    (by rw [← hp2, ← hq2]; exact e2)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (by linarith) h₂

end Skein.MullerSmoothing
