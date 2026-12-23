import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough

/-!
# Increasing changes of an interval

Two increasing functions of the line are joined over an interval when the first is lower at its
start than the second at its end. So finitely many points of an interval go to points in the same
order by a smooth map with positive derivative that fixes everything outside the interval.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- Two increasing functions are joined over an interval. -/
theorem exists_increasing_join {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : ∀ x, 0 < deriv f x) (hg' : ∀ x, 0 < deriv g x)
    (hfg : f a < g b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧ (∀ x ≤ a, h x = f x) ∧
      ∀ x, b ≤ x → h x = g x := by
  obtain ⟨τ, hτ, hτ', e, he, hτa, hτb⟩ :=
    Skein.Plumbing.exists_increasing_interpolation hab hf hg hf' hg' hfg
  let h : ℝ → ℝ := fun x => if x ≤ a then f x else if b ≤ x then g x else τ x
  have key : ∀ x, h =ᶠ[𝓝 x] f ∨ h =ᶠ[𝓝 x] g ∨ h =ᶠ[𝓝 x] τ := fun x => by
    rcases lt_trichotomy x a with hx | rfl | hx
    · left
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp [h, hy.le]
    · right; right
      filter_upwards [eventually_lt_nhds hab,
        Metric.closedBall_mem_nhds x he] with y hy hy'
      rw [Metric.mem_closedBall, Real.dist_eq] at hy'
      simp only [h, if_neg (not_le.2 hy)]
      split <;> simp [hτa y hy']
    rcases lt_trichotomy x b with hx' | rfl | hx'
    · right; right
      filter_upwards [eventually_gt_nhds hx, eventually_lt_nhds hx'] with y hy hy'
      simp [h, not_le.2 hy, not_le.2 hy']
    · right; right
      filter_upwards [eventually_gt_nhds hx, Metric.closedBall_mem_nhds x he] with y hy hy'
      rw [Metric.mem_closedBall, Real.dist_eq] at hy'
      simp only [h, if_neg (not_le.2 hy)]
      split <;> simp [hτb y hy']
    · right; left
      filter_upwards [eventually_gt_nhds hx, eventually_gt_nhds hx'] with y hy hy'
      simp [h, not_le.2 hy, hy'.le]
  refine ⟨h, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x hx => if_pos hx,
    fun x hx => ?_⟩
  · rcases key x with k | k | k
    exacts [hf.contDiffAt.congr_of_eventuallyEq k, hg.contDiffAt.congr_of_eventuallyEq k,
      hτ.contDiffAt.congr_of_eventuallyEq k]
  · rcases key x with k | k | k <;> rw [k.deriv_eq]
    exacts [hf' x, hg' x, hτ' x]
  · simp [h, not_le.2 (hab.trans_le hx), hx]

/-- Points of an interval go to points in the same order by a smooth map with positive derivative
that fixes everything outside the interval. -/
theorem exists_increasing_fixed_outside {l r : ℝ} (n : ℕ) (t p : Fin (n + 1) → ℝ)
    (ht : StrictMono t) (hp : StrictMono p) (ht' : ∀ i, t i ∈ Ioo l r) (hp' : ∀ i, p i ∈ Ioo l r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x ∉ Ioo l r, f x = x) ∧
      ∀ i, f (t i) = p i := by
  obtain ⟨f, hf, hf', hfp⟩ := exists_increasing_through n t p ht hp
  have hid : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  obtain ⟨g, hg, hg', hgl, hgr⟩ := exists_increasing_join (ht' 0).1 contDiff_id hf hid hf'
    (by rw [hfp]; exact (hp' 0).1)
  obtain ⟨h, hh, hh', hhl, hhr⟩ := exists_increasing_join (ht' (Fin.last n)).2 hg contDiff_id hg'
    hid (by rw [hgr _ (ht.monotone (Fin.zero_le _)), hfp]; exact (hp' (Fin.last n)).2)
  refine ⟨h, hh, hh', fun x hx => ?_, fun i => ?_⟩
  · rcases not_and_or.1 hx with hx | hx <;> rw [not_lt] at hx
    · rw [hhl x (hx.trans (ht' (Fin.last n)).1.le), hgl x hx, id]
    · exact hhr x hx
  · rw [hhl _ (ht.monotone (Fin.le_last i)), hgr _ (ht.monotone (Fin.zero_le i)), hfp]

end Canon
