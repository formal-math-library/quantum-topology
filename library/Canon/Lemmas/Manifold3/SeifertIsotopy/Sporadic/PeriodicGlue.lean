/-
A smooth family repeated with period one.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Periodic extension of a family of curves

A family of curves over an interval of length one whose two ends fit into one smooth family is
repeated with period one to a smooth family.

## Main results

* `Manifold3.SeifertIsotopy.contMDiff_fract_glue`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **A family repeated.** Near the two ends of the interval the family `F` is the family `G`. -/
theorem contMDiff_fract_glue {F G : ℝ × ℝ → M} {κ : ℝ} (hκ : 0 < κ)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F (univ ×ˢ Ioo 0 1))
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G (univ ×ˢ Ioo (-κ) κ))
    (hl : ∀ s, ∀ y ∈ Ico 0 κ, F (s, y) = G (s, y))
    (hr : ∀ s, ∀ y ∈ Ioo (-κ) 0, F (s, 1 + y) = G (s, y)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => F (p.1, Int.fract p.2) := by
  intro p
  set n := ⌊p.2⌋
  have hsh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, q.2 - n) :=
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff
  have hfr : p.2 - n = Int.fract p.2 := rfl
  rcases (Int.fract_nonneg p.2).eq_or_lt with h0 | h0
  · have hmem : (p.1, p.2 - (n : ℝ)) ∈ (univ : Set ℝ) ×ˢ Ioo (-κ) κ := by
      rw [hfr, ← h0]
      exact ⟨mem_univ _, neg_lt_zero.2 hκ, hκ⟩
    refine ((hG.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).comp p
      hsh.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt (x := p)).preimage_mem_nhds
      (Metric.ball_mem_nhds p.2 (lt_min hκ (show (0 : ℝ) < 1 / 2 by norm_num)))] with q hq
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hq
    have hpn : p.2 = (n : ℝ) := by linarith
    obtain ⟨h1, h2⟩ := hq
    have hκ2 := min_le_left κ (1 / 2 : ℝ)
    have h12 := min_le_right κ (1 / 2 : ℝ)
    rcases le_or_gt (n : ℝ) q.2 with h3 | h3
    · have hfq : Int.fract q.2 = q.2 - n :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, n, by ring⟩
      rw [hfq]
      exact hl _ _ ⟨by linarith, by linarith⟩
    · have hfq : Int.fract q.2 = 1 + (q.2 - n) :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, n - 1, by push_cast; ring⟩
      rw [hfq]
      exact hr _ _ ⟨by linarith, by linarith⟩
  · have hmem : (p.1, p.2 - (n : ℝ)) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, hfr ▸ h0, hfr ▸ Int.fract_lt_one p.2⟩
    refine ((hF.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).comp p
      hsh.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt (x := p)).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show p.2 ∈ Ioo (n : ℝ) (n + 1) from
        ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩))] with q hq
    obtain ⟨h1, h2⟩ := hq
    have hfq : Int.fract q.2 = q.2 - n :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, n, by ring⟩
    rw [hfq]
    rfl

end Manifold3.SeifertIsotopy
