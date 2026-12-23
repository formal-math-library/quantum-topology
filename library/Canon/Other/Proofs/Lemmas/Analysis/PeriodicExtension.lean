import Canon.Other.Proofs.Lemmas.Braid.Braiding.Periodize
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic functions with prescribed values near an interval

A smooth function can be continued from a short interval to a function of period one that
vanishes on a given closed periodic set apart from the interval.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The parameters that lie in an interval modulo one form a closed set. -/
lemma isClosed_setOf_exists_int_mem_Icc (s f : ℝ) :
    IsClosed {t : ℝ | ∃ k : ℤ, t + k ∈ Icc s f} := by
  have h : {t : ℝ | ∃ k : ℤ, t + k ∈ Icc s f} =
      ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Icc s f) := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, by simp⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp he)
      simp at hk
      exact ⟨-k, by rwa [show t + ((-k : ℤ) : ℝ) = u by push_cast; linarith]⟩
  rw [h]
  exact ((isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed).preimage
    (AddCircle.continuous_mk' 1)

/-- A smooth function agrees near a short interval with one of period one that vanishes on a
closed periodic set apart from the interval. -/
theorem exists_periodic_eventuallyEq {s f : ℝ} (hsf : s ≤ f) (hf : f < s + 1) {K : Set ℝ}
    (hK : IsClosed K) (hper : ∀ t ∈ K, ∀ k : ℤ, t + k ∈ K) (hdis : Disjoint (Icc s f) K)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v 1 ∧ EqOn v 0 K ∧
      ∀ t ∈ Icc s f, v =ᶠ[𝓝 t] g := by
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_cthickening_subset_open hK.isOpen_compl
    hdis.subset_compl_right
  set η := min δ ((1 - (f - s)) / 4)
  have hη : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hη' : η ≤ (1 - (f - s)) / 4 := min_le_right _ _
  let b : ContDiffBump ((s + f) / 2) :=
    ⟨(f - s) / 2 + η / 2, (f - s) / 2 + η, by linarith, by linarith⟩
  set φ : ℝ → ℝ := fun x => b x * g x
  set a := (s + f) / 2 - 1 / 2
  have hzero : ∀ x, (f - s) / 2 + η ≤ |x - (s + f) / 2| → φ x = 0 := fun x hx => by
    simp [φ, b.zero_of_le_dist (x := x) (by rwa [Real.dist_eq])]
  have hd : 0 < 1 / 2 - ((f - s) / 2 + η) := by linarith
  have h₀ : ∀ x ≤ a + (1 / 2 - ((f - s) / 2 + η)), φ x = 0 := fun x hx =>
    hzero x (le_trans (by simp only [a] at hx; linarith) (neg_le_abs _))
  have h₁ : ∀ x, a + 1 - (1 / 2 - ((f - s) / 2 + η)) ≤ x → φ x = 0 := fun x hx =>
    hzero x (le_trans (by simp only [a] at hx; linarith) (le_abs_self _))
  refine ⟨Braiding.periodize a φ, Braiding.contDiff_periodize hd h₀ h₁ (b.contDiff.mul hg),
    Braiding.periodic_periodize a φ, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨m, hm⟩ := Braiding.exists_mem_period a t
    rw [Pi.zero_apply, Braiding.periodize_eq hm]
    refine hzero _ ?_
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    have hmem : t - m ∈ Metric.cthickening δ (Icc s f) := by
      refine Metric.mem_cthickening_of_dist_le (t - m) (max s (min f (t - m))) δ _
        ⟨le_max_left _ _, max_le hsf (min_le_left _ _)⟩ ?_
      rw [Real.dist_eq, abs_le]
      rcases max_choice s (min f (t - m)) with h | h <;>
        rcases min_choice f (t - m) with h' | h' <;>
        constructor <;>
        nlinarith [le_max_left s (min f (t - m)), le_max_right s (min f (t - m)),
          min_le_left f (t - m), min_le_right f (t - m)]
    exact hthick hmem (by simpa [sub_eq_add_neg] using hper t ht (-m))
  · filter_upwards [Ioo_mem_nhds (show s - η / 2 < t by linarith [ht.1])
      (show t < f + η / 2 by linarith [ht.2])] with x hx
    have hmem : x - ((0 : ℤ) : ℝ) ∈ Ico a (a + 1) := by
      simp only [a, Int.cast_zero, sub_zero]
      constructor <;> linarith [hx.1, hx.2]
    rw [Braiding.periodize_eq hmem, Int.cast_zero, sub_zero]
    have hb : b x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -((f - s) / 2 + η / 2) ≤ _ ∧ _ ≤ (f - s) / 2 + η / 2
      constructor <;> linarith [hx.1, hx.2])
    simp [φ, hb]

end Canon
