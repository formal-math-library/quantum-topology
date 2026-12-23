import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith

/-!
# Periodic continuation of a change inside a window

A smooth function of a parameter and a time that vanishes outside a window shorter than one
period continues to a smooth function of period one in the time.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A smooth function that vanishes outside a window shorter than one period has a smooth
periodic continuation that vanishes away from the translates of the window. -/
theorem exists_periodic_window {s f : ℝ} (hf : f < s + 1) {g : X × ℝ → F}
    (hg : ContDiff ℝ ∞ g) (hsupp : ∀ x t, t ∉ Ioo s f → g (x, t) = 0) :
    ∃ w : X × ℝ → F, ContDiff ℝ ∞ w ∧ (∀ x (t : ℝ) (m : ℤ), w (x, t + m) = w (x, t)) ∧
      (∀ x t, t ∈ Icc s f → w (x, t) = g (x, t)) ∧
      ∀ x (t : ℝ), (∀ m : ℤ, t + m ∉ Ioo s f) → w (x, t) = 0 := by
  set a := (s + f - 1) / 2 with ha
  let w : X × ℝ → F := fun p => g (p.1, a + Int.fract (p.2 - a))
  have heq : ∀ x (t : ℝ) (m : ℤ), t - m ∈ Ico a (a + 1) → w (x, t) = g (x, t - m) := fun x t m h => by
    have hm : ⌊t - a⌋ = m := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [w, Int.fract, hm]
    ring_nf
  refine ⟨w, contDiff_iff_contDiffAt.2 fun ⟨x, t⟩ => ?_, fun x t m => ?_, fun x t ht => ?_,
    fun x t h => ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, t - m ∈ Ico a (a + 1) :=
      ⟨⌊t - a⌋, by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩
    have hg' : ContDiffAt ℝ ∞ (fun p : X × ℝ => g (p.1, p.2 - m)) (x, t) :=
      (hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt
    refine hg'.congr_of_eventuallyEq ?_
    have hnhds : ∀ᶠ p : X × ℝ in 𝓝 (x, t),
        p.2 ∈ Ioo (t - min (1 / 2) ((1 - (f - s)) / 2)) (t + min (1 / 2) ((1 - (f - s)) / 2)) := by
      have := lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < (1 - (f - s)) / 2)
      exact continuous_snd.continuousAt.eventually_mem (Ioo_mem_nhds (by simp; linarith) (by simp; linarith))
    have hd₁ := min_le_left (1 / 2 : ℝ) ((1 - (f - s)) / 2)
    have hd₂ := min_le_right (1 / 2 : ℝ) ((1 - (f - s)) / 2)
    rcases hm.1.eq_or_lt with he | hlt
    · filter_upwards [hnhds] with p hp
      rcases lt_or_ge (p.2 - m) a with hlt | hge
      · rw [show p = (p.1, p.2) from rfl, heq p.1 p.2 (m - 1)
          ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩,
          hsupp _ _ fun h => by push_cast at h; linarith [h.2, hp.1],
          hsupp _ _ fun h => by linarith [h.1]]
      · exact heq p.1 p.2 m ⟨hge, by linarith [hp.2]⟩
    · filter_upwards [continuous_snd.continuousAt.eventually_mem
        (Ioo_mem_nhds (show (m : ℝ) + a < (x, t).2 by simpa using by linarith)
          (show (x, t).2 < m + a + 1 by simpa using by linarith [hm.2]))] with p hp
      exact heq p.1 p.2 m ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · simp only [w, add_sub_right_comm, Int.fract_add_intCast]
  · simpa using heq x t 0 ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
  · refine hsupp x _ fun hn => h (-⌊t - a⌋) ?_
    simp only [Int.fract] at hn
    convert hn using 1
    push_cast
    ring

end Canon
