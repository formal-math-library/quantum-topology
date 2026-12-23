import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Separation.Hausdorff

/-!
# The interior of the complement of finitely many open coordinate discs

For finitely many charts of a Hausdorff space whose targets contain the closed unit disc, the
interior of the complement of the open coordinate discs is the complement of the closed ones.
Also: the inverse of a continuous bijection of a compact set onto a subset of a Hausdorff space
is continuous.
-/

open Set

namespace RiemannSurfaceHoles

/-- The interior of the complement of finitely many open coordinate unit discs of a Hausdorff
space is the complement of the closed coordinate discs. -/
theorem interior_compl_image_ball {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (e : ι → OpenPartialHomeomorph X ℂ) (he : ∀ i, Metric.closedBall 0 1 ⊆ (e i).target) :
    interior {x | ∀ i, x ∉ (e i).symm '' Metric.ball (0 : ℂ) 1} =
      {x | ∀ i, x ∉ (e i).symm '' Metric.closedBall (0 : ℂ) 1} := by
  have hK : IsClosed (⋃ i, (e i).symm '' Metric.closedBall (0 : ℂ) 1) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      ((e i).continuousOn_symm.mono (he i))).isClosed
  have hcompl : {x | ∀ i, x ∉ (e i).symm '' Metric.closedBall (0 : ℂ) 1} =
      (⋃ i, (e i).symm '' Metric.closedBall (0 : ℂ) 1)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
  refine Subset.antisymm ?_ ?_
  · rintro x hx i ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ = 1 := by
      refine le_antisymm (by simpa using hw) (not_lt.1 fun hlt => ?_)
      exact interior_subset hx i ⟨w, by simpa using hlt, rfl⟩
    have hcont : Filter.Tendsto (fun r : ℝ => (e i).symm ((r : ℂ) * w)) (nhdsWithin 1 (Iio 1))
        (nhds ((e i).symm w)) := by
      have h1 : Filter.Tendsto (fun r : ℝ => (r : ℂ) * w) (nhds 1) (nhds w) := by
        have h2 : Continuous fun r : ℝ => (r : ℂ) * w :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using h2.tendsto 1
      exact (((e i).continuousAt_symm (he i hw)).tendsto.comp h1).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0, hr1⟩ := ((hcont.eventually (mem_interior_iff_mem_nhds.1 hx)).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    refine hr i ⟨(r : ℂ) * w, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hw1, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  · rw [hcompl]
    refine interior_maximal ?_ hK.isOpen_compl
    rintro y hy i ⟨w, hw, rfl⟩
    exact hy (mem_iUnion.2 ⟨i, w, Metric.ball_subset_closedBall hw, rfl⟩)

/-- The complement of finitely many open coordinate unit discs is closed. -/
theorem isClosed_compl_image_ball {X ι : Type*} [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X ℂ) (he : ∀ i, Metric.closedBall 0 1 ⊆ (e i).target) :
    IsClosed {x | ∀ i, x ∉ (e i).symm '' Metric.ball (0 : ℂ) 1} := by
  have h : {x | ∀ i, x ∉ (e i).symm '' Metric.ball (0 : ℂ) 1} =
      ⋂ i, ((e i).symm '' Metric.ball (0 : ℂ) 1)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
  rw [h]
  exact isClosed_iInter fun i => ((e i).isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans (he i))).isClosed_compl

/-- The inverse of a continuous bijection of a compact set onto a subset of a Hausdorff space is
continuous on that subset. -/
theorem continuousOn_of_invOn_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {g : Y → X} {s : Set X} {t : Set Y} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hb : BijOn f s t) (hinv : InvOn g f s t) : ContinuousOn g t := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (s ∩ C), ?_, ?_⟩
  · exact ((hs.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hyC, hyt⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hyt
      have hgx : g (f x) = x := hinv.1 hx
      exact ⟨⟨x, ⟨hx, by simpa [hgx] using hyC⟩, rfl⟩, hyt⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hyt⟩
      have hgx : g (f x) = x := hinv.1 hx
      exact ⟨by simpa [hgx] using hxC, hyt⟩

end RiemannSurfaceHoles
