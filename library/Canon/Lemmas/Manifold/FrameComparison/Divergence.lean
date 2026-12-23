/-
The divergences of the fields of a frame, in terms of another frame.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The divergences of two frames

Let `e` and `e'` be two smooth frames on a Hausdorff, σ-compact manifold without boundary, let
`A` be the matrix of `e'` in `e` (`Manifold.frameMatrix`) and `ρ` the density of the volume of
`e'` with respect to the volume of `e` (`Manifold.frameRatio`).  The divergence of the field
`e' i = ∑ j, A i j • e j` for the volume of `e'` is given by the usual formula for the divergence
of a vector field with respect to a volume with a density
(`Manifold.frameRatio_mul_frameDivergence`):
`ρ * div' (e' i) = ∑ j, (e j (ρ * A i j) + div (e j) * (ρ * A i j))`.
The proof applies the divergence theorem to both frames.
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
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [DecidableEq ι] in
/-- The derivative of a function along a field of the family `e'`, in terms of the derivatives
along the fields of the frame `e`. -/
theorem frameDeriv_eq_sum_frameMatrix_smul (he : IsLocalFrameOn I E ∞ e univ)
    (e' : ι → (x : M) → TangentSpace I x) (i : ι) (f : M → V) (x : M) :
    frameDeriv e' i f x = ∑ j, frameMatrix he e' x i j • frameDeriv e j f x := by
  unfold frameDeriv
  conv_lhs => rw [← sum_frameMatrix_smul he e' i x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The sum, over the fields of the frame `e`, of the integrands of the divergence theorem for
the products of a smooth function `w` with the functions `ρ * A i j`. -/
theorem sum_frameDeriv_mul_frameRatio_mul_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (i : ι) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (x : M) :
    ∑ j, (frameDeriv e j (fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j)) x +
        frameDivergence he j x * (w x * (frameRatio he e' x * frameMatrix he e' x i j))) =
      frameRatio he e' x * frameDeriv e' i w x +
        w x * ∑ j, (frameDeriv e j (fun y => frameRatio he e' y * frameMatrix he e' y i j) x +
          frameDivergence he j x * (frameRatio he e' x * frameMatrix he e' x i j)) := by
  have ha : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => frameRatio he e' y * frameMatrix he e' y i j :=
    fun j => (contMDiff_frameRatio he he').mul (contMDiff_frameMatrix he he' i j)
  rw [frameDeriv_eq_sum_frameMatrix_smul he e' i w x, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frameDeriv_mul_of_contMDiff hw (ha j) j x, smul_eq_mul]
  ring

/-- **The divergence of the fields of a frame, in terms of another frame.**  With `A` the matrix
of the smooth frame `e'` in the smooth frame `e` and `ρ` the density of the volume of `e'` with
respect to the volume of `e`, the divergence of `e' i` for the volume of `e'` satisfies
`ρ * div' (e' i) = ∑ j, (e j (ρ * A i j) + div (e j) * (ρ * A i j))`. -/
theorem frameRatio_mul_frameDivergence [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (i : ι) (x : M) :
    frameRatio he e' x * frameDivergence he' i x =
      ∑ j, (frameDeriv e j (fun y => frameRatio he e' y * frameMatrix he e' y i j) x +
        frameDivergence he j x * (frameRatio he e' x * frameMatrix he e' x i j)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have ha : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => frameRatio he e' y * frameMatrix he e' y i j :=
    fun j => (contMDiff_frameRatio he he').mul (contMDiff_frameMatrix he he' i j)
  set G : M → ℝ := fun y =>
    ∑ j, (frameDeriv e j (fun y => frameRatio he e' y * frameMatrix he e' y i j) y +
      frameDivergence he j y * (frameRatio he e' y * frameMatrix he e' y i j)) with hG
  set D : M → ℝ := fun y => frameRatio he e' y * frameDivergence he' i y with hD
  have hGc : Continuous G := continuous_finsetSum _ fun j _ =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous (ha j)
      (by simp)).add ((continuous_frameDivergence he j).mul (ha j).continuous)
  have hDc : Continuous D :=
    (contMDiff_frameRatio he he').continuous.mul (continuous_frameDivergence he' i)
  suffices h : D = G from congrFun h x
  rw [← hDc.ae_eq_iff_eq (frameVolume e) hGc]
  have key : ∀ᵐ y ∂frameVolume e, (G - D) y = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I (hGc.sub hDc).locallyIntegrable
      fun w hw hc => ?_
    have hw1 : ContMDiff I 𝓘(ℝ) 1 w := hw.of_le (by simp)
    -- the divergence theorem for the frame `e'`
    have h1 := integral_frameDeriv_add_frameDivergence_smul he' i hw1 hc
    have h1i := integrable_frameDeriv_add_frameDivergence_smul he' i hw1 hc
    rw [integral_frameVolume_eq_integral_frameRatio_smul he he'] at h1
    rw [integrable_frameVolume_iff_frameRatio_smul he he'] at h1i
    -- the divergence theorem for the frame `e`
    have hwa : ∀ j, ContMDiff I 𝓘(ℝ) 1
        fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j) :=
      fun j => (hw.mul (ha j)).of_le (by simp)
    have hca : ∀ j, HasCompactSupport
        fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j) :=
      fun j => hc.mul_right
    have h2 := fun j => integral_frameDeriv_add_frameDivergence_smul he j (hwa j) (hca j)
    have h2i := fun j => integrable_frameDeriv_add_frameDivergence_smul he j (hwa j) (hca j)
    have hpt : ∀ y, w y • (G - D) y =
        (∑ j, (frameDeriv e j (fun y => w y * (frameRatio he e' y * frameMatrix he e' y i j)) y +
          frameDivergence he j y • (w y * (frameRatio he e' y * frameMatrix he e' y i j)))) -
        frameRatio he e' y • (frameDeriv e' i w y + frameDivergence he' i y • w y) := by
      intro y
      simp only [smul_eq_mul]
      rw [sum_frameDeriv_mul_frameRatio_mul_frameMatrix he he' i hw y]
      simp only [Pi.sub_apply, hG, hD]
      ring
    simp only [hpt]
    rw [integral_sub (integrable_finsetSum _ fun j _ => h2i j) h1i,
      integral_finsetSum _ fun j _ => h2i j, h1, Finset.sum_eq_zero fun j _ => h2 j, sub_zero]
  filter_upwards [key] with y hy
  exact (sub_eq_zero.1 hy).symm

end Manifold
