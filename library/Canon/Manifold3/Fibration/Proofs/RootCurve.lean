/-
Curves of roots of a function of two variables.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curves of roots

Where a function of two variables is increasing in the first one, its level is the graph of a
continuous function of the second one.

## Main result

* `Real.exists_rootCurve`
-/

open Set Filter
open scoped Topology

namespace Real

/-- A regular point of a level of a function of two variables lies in a box in which the level is
a continuous graph over the second variable and the function increases in the first one. -/
theorem exists_rootCurve {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {u s : ℝ} (hu : (u, 0) ∈ U) (hs : F (u, 0) = s)
    (hd : 0 < deriv (fun t => F (t, 0)) u) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ η : ℝ, 0 < η ∧
      ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc (-η) η) ∧ ρ 0 = u ∧ ∀ y ∈ Icc (-η) η,
        ρ y ∈ Ioo (u - δ) (u + δ) ∧ F (ρ y, y) = s ∧
        StrictMonoOn (fun t => F (t, y)) (Icc (u - δ) (u + δ)) := by
  have hdiff : ∀ p ∈ U, HasFDerivAt F (fderiv ℝ F p) p := fun p hp =>
    ((hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hline : ∀ t y : ℝ, (t, y) ∈ U →
      HasDerivAt (fun t => F (t, y)) (fderiv ℝ F (t, y) (1, 0)) t := fun t y ht =>
    (hdiff _ ht).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hDc : ContinuousOn (fun p => fderiv ℝ F p (1, 0)) U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hpos : ∀ᶠ p in 𝓝 ((u, 0) : ℝ × ℝ), p ∈ U ∧ 0 < fderiv ℝ F p (1, 0) :=
    (hU.eventually_mem hu).and ((hDc.continuousAt (hU.mem_nhds hu)).eventually
      (lt_mem_nhds (show 0 < fderiv ℝ F (u, 0) (1, 0) by rwa [← (hline u 0 hu).deriv])))
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨r / 2, by linarith, fun δ hδ hδr => ?_⟩
  have hmem : ∀ t ∈ Icc (u - δ) (u + δ), ∀ y, |y| < r →
      (t, y) ∈ U ∧ 0 < fderiv ℝ F (t, y) (1, 0) := fun t ht y hy => hbox (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨(show |t - u| ≤ δ from abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt
      (by linarith), hy⟩)
  have hmono : ∀ y, |y| < r → StrictMonoOn (fun t => F (t, y)) (Icc (u - δ) (u + δ)) :=
    fun y hy => strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (f' := fun t => fderiv ℝ F (t, y) (1, 0))
      (fun t ht => (hline t y (hmem t ht y hy).1).continuousAt.continuousWithinAt)
      (fun t ht => (hline t y (hmem t (interior_subset ht) y hy).1).hasDerivWithinAt)
      fun t ht => (hmem t (interior_subset ht) y hy).2
  have hr0 : |(0 : ℝ)| < r := by rwa [abs_zero]
  have hul : u - δ ∈ Icc (u - δ) (u + δ) := left_mem_Icc.2 (by linarith)
  have hur : u + δ ∈ Icc (u - δ) (u + δ) := right_mem_Icc.2 (by linarith)
  have humid : u ∈ Icc (u - δ) (u + δ) := ⟨by linarith, by linarith⟩
  have hcont : ∀ t ∈ Icc (u - δ) (u + δ), ∀ y, |y| < r →
      ContinuousAt (fun z => F (t, z)) y := fun t ht y hy =>
    (hdiff _ (hmem t ht y hy).1).continuousAt.comp (f := fun z => (t, z)) (by fun_prop)
  have hsgn : ∀ᶠ y in 𝓝 (0 : ℝ), |y| < r ∧ F (u - δ, y) < s ∧ s < F (u + δ, y) :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hr0)).and
      (((hcont _ hul 0 hr0).eventually
          (gt_mem_nhds (hs ▸ hmono 0 hr0 hul humid (by linarith)))).and
        ((hcont _ hur 0 hr0).eventually
          (lt_mem_nhds (hs ▸ hmono 0 hr0 humid hur (by linarith)))))
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 hsgn
  have hy : ∀ y ∈ Icc (-(η₀ / 2)) (η₀ / 2), |y| < r ∧ F (u - δ, y) < s ∧ s < F (u + δ, y) :=
    fun y hy => hη (by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.2 hy) (by linarith))
  have hroot : ∀ y, ∃ t, y ∈ Icc (-(η₀ / 2)) (η₀ / 2) → t ∈ Ioo (u - δ) (u + δ) ∧ F (t, y) = s := by
    intro y
    by_cases h : y ∈ Icc (-(η₀ / 2)) (η₀ / 2)
    swap
    · exact ⟨u, fun h' => absurd h' h⟩
    obtain ⟨t, ht, htF⟩ := intermediate_value_Ioo (by linarith : u - δ ≤ u + δ)
      (fun t ht => (hline t y (hmem t ht y (hy y h).1).1).continuousAt.continuousWithinAt)
      ⟨(hy y h).2.1, (hy y h).2.2⟩
    exact ⟨t, fun _ => ⟨ht, htF⟩⟩
  choose ρ hρ using hroot
  refine ⟨η₀ / 2, by linarith, ρ, fun y₀ hy₀ => ?_, ?_,
    fun y h => ⟨(hρ y h).1, (hρ y h).2, hmono y (hy y h).1⟩⟩
  · rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨hr₀, -, -⟩ := hy y₀ hy₀
    obtain ⟨hρ₀, hFρ₀⟩ := hρ y₀ hy₀
    set a := max (u - δ) (ρ y₀ - ε / 2)
    set b := min (u + δ) (ρ y₀ + ε / 2)
    have ha : a ∈ Icc (u - δ) (u + δ) :=
      ⟨le_max_left _ _, max_le (by linarith) (by linarith [hρ₀.2])⟩
    have hb : b ∈ Icc (u - δ) (u + δ) :=
      ⟨le_min (by linarith) (by linarith [hρ₀.1]), min_le_left _ _⟩
    have haρ : a < ρ y₀ := max_lt hρ₀.1 (by linarith)
    have hρb : ρ y₀ < b := lt_min hρ₀.2 (by linarith)
    have h1 := (hcont a ha y₀ hr₀).eventually
      (gt_mem_nhds ((hmono y₀ hr₀ ha (Ioo_subset_Icc_self hρ₀) haρ).trans_eq hFρ₀))
    have h2 := (hcont b hb y₀ hr₀).eventually
      (lt_mem_nhds (hFρ₀.symm.trans_lt (hmono y₀ hr₀ (Ioo_subset_Icc_self hρ₀) hb hρb)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.and h2), self_mem_nhdsWithin] with y hy' hyI
    obtain ⟨hyρ, hyF⟩ := hρ y hyI
    have hm := hmono y (hy y hyI).1
    have h3 : a < ρ y := (hm.lt_iff_lt ha (Ioo_subset_Icc_self hyρ)).1 (by rw [hyF]; exact hy'.1)
    have h4 : ρ y < b := (hm.lt_iff_lt (Ioo_subset_Icc_self hyρ) hb).1 (by rw [hyF]; exact hy'.2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (u - δ) (ρ y₀ - ε / 2),
      min_le_right (u + δ) (ρ y₀ + ε / 2)]
  · have h0 : (0 : ℝ) ∈ Icc (-(η₀ / 2)) (η₀ / 2) := ⟨by linarith, by linarith⟩
    exact (hmono 0 hr0).injOn (Ioo_subset_Icc_self (hρ 0 h0).1) humid
      ((hρ 0 h0).2.trans hs.symm)

end Real
