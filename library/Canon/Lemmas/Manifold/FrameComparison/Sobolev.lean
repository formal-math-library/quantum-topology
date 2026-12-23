/-
Weak derivatives and Sobolev classes do not depend on the frame on a compact manifold.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameDeriv

/-!
# Sobolev classes and the choice of the frame

Let `e` and `e'` be two smooth frames on a Hausdorff manifold without boundary, and `A` the
matrix of `e'` in `e` (`Manifold.frameMatrix`).

* `Manifold.IsWeakFrameDeriv.of_frames`: on a σ-compact manifold, if a function has the weak
  derivatives `g j` along the fields `e j`, for the volume of `e`, then `∑ j, A i j • g j` is a
  weak derivative of it along `e' i`, for the volume of `e'`.
* `Manifold.MemFrameL2Sobolev.smul_of_contMDiff`: on a compact manifold the product of a smooth
  function and a function of class `L²_k` is of class `L²_k`.
* `Manifold.memFrameL2Sobolev_iff_of_frames`: on a compact manifold the Sobolev classes `L²_k` of
  the two frames are the same.
-/

open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e e' : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [DecidableEq ι] in
/-- **Weak derivatives in another frame.**  If the function `f` has the weak derivatives `g j`
along the fields of the smooth frame `e`, then `∑ j, A i j • g j`, with `A` the matrix of the
smooth frame `e'` in `e`, is a weak derivative of `f` along `e' i`, for the volume of `e'`. -/
theorem IsWeakFrameDeriv.of_frames [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {f : M → V}
    {g : ι → M → V} (hg : ∀ j, IsWeakFrameDeriv he j f (g j)) (i : ι) :
    IsWeakFrameDeriv he' i f fun x => ∑ j, frameMatrix he e' x i j • g j x := by
  classical
  intro w hw hc
  have ha : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => frameRatio he e' y * frameMatrix he e' y i j :=
    fun j => (contMDiff_frameRatio he he').mul (contMDiff_frameMatrix he he' i j)
  have hwa : ∀ j, ContMDiff I 𝓘(ℝ) ∞
      fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j) := fun j => hw.mul (ha j)
  have hca : ∀ j, HasCompactSupport
      fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j) := fun j => hc.mul_right
  have h := fun j => hg j _ (hwa j) (hca j)
  -- the two integrands, for the volume of `e`
  have e1 : ∀ x, frameRatio he e' x • w x • ∑ j, frameMatrix he e' x i j • g j x =
      ∑ j, (w x * (frameRatio he e' x * frameMatrix he e' x i j)) • g j x := by
    intro x
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have e2 : ∀ x, frameRatio he e' x •
      (frameDeriv e' i w x + frameDivergence he' i x * w x) • f x =
      ∑ j, (frameDeriv e j (fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j)) x +
        frameDivergence he j x * (w x * (frameRatio he e' x * frameMatrix he e' x i j))) •
          f x := by
    intro x
    rw [← Finset.sum_smul, sum_frameDeriv_mul_frameRatio_mul_frameMatrix he he' i hw x,
      ← frameRatio_mul_frameDivergence he he' i x, smul_smul]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [integrable_frameVolume_iff_frameRatio_smul he he']
    simp only [e1]
    exact integrable_finsetSum _ fun j _ => (h j).1
  · rw [integrable_frameVolume_iff_frameRatio_smul he he']
    simp only [e2]
    exact integrable_finsetSum _ fun j _ => (h j).2.1
  · rw [integral_frameVolume_eq_integral_frameRatio_smul he he',
      integral_frameVolume_eq_integral_frameRatio_smul he he']
    simp only [e1, e2]
    rw [integral_finsetSum _ fun j _ => (h j).1, integral_finsetSum _ fun j _ => (h j).2.1,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (h j).2.2

omit [DecidableEq ι] in
/-- On a compact manifold the product of a smooth function and a function of Sobolev class
`L²_k` is of class `L²_k`. -/
theorem MemFrameL2Sobolev.smul_of_contMDiff [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {k : ℕ} {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    {f : M → V} (h : MemFrameL2Sobolev he k f) : MemFrameL2Sobolev he k fun x => a x • f x := by
  have hL2 : ∀ {a : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ a → ∀ {f : M → V},
      MemLp f 2 (frameVolume e) → MemLp (fun x => a x • f x) 2 (frameVolume e) := by
    intro a ha f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuous.continuousOn
    refine hf.of_le_mul (c := C) (ha.continuous.aestronglyMeasurable.smul hf.1)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x (mem_univ x)) (norm_nonneg _)
  induction k generalizing a f with
  | zero => exact hL2 ha h
  | succ k ih =>
    have := isLocallyFiniteMeasure_frameVolume he
    have hf0 : MemFrameL2Sobolev he k f := MemFrameL2Sobolev.of_succ h
    obtain ⟨h0, g, hg⟩ := h
    have hloc : LocallyIntegrable f (frameVolume e) := h0.locallyIntegrable (by norm_num)
    refine ⟨hL2 ha h0, fun i x => a x • g i x + frameDeriv e i a x • f x, fun i => ⟨?_, ?_⟩⟩
    · exact (hg i).1.smul_left ha
        (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous ha
          (by simp)) hloc
    · exact (ih ha (hg i).2).add
        (ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) ha) hf0)

omit [DecidableEq ι] in
/-- On a compact manifold a function of Sobolev class `L²_k` for a smooth frame is of class
`L²_k` for every other smooth frame. -/
theorem MemFrameL2Sobolev.of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {k : ℕ} {f : M → V}
    (h : MemFrameL2Sobolev he k f) : MemFrameL2Sobolev he' k f := by
  classical
  have hL2 : ∀ {f : M → V}, MemLp f 2 (frameVolume e) → MemLp f 2 (frameVolume e') := by
    intro f hf
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (contMDiff_frameRatio he he').continuous.continuousOn
    refine hf.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    rw [frameVolume_eq_withDensity_frameRatio he he', ← withDensity_const]
    refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (mem_univ x)))
  induction k generalizing f with
  | zero => exact hL2 h
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    refine ⟨hL2 h0, fun i x => ∑ j, frameMatrix he e' x i j • g j x, fun i =>
      ⟨IsWeakFrameDeriv.of_frames he he' (fun j => (hg j).1) i, ih ?_⟩⟩
    exact MemFrameL2Sobolev.sum _ fun j _ =>
      (hg j).2.smul_of_contMDiff (contMDiff_frameMatrix he he' i j)

omit [DecidableEq ι] in
/-- **The Sobolev classes do not depend on the frame.**  On a compact Hausdorff manifold without
boundary, the Sobolev classes `L²_k` of two smooth frames are the same. -/
theorem memFrameL2Sobolev_iff_of_frames [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ)
    (f : M → V) : MemFrameL2Sobolev he k f ↔ MemFrameL2Sobolev he' k f :=
  ⟨fun h => h.of_frames he he', fun h => h.of_frames he' he⟩

end Manifold
