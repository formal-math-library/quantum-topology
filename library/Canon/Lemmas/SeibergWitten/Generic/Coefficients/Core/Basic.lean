/-
Smooth fields of linear maps and divergences.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra.Basic
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac.Basic

/-!
# Smooth fields of linear maps and divergences

* `Manifold.contMDiff_clm_of_apply`: a field of linear maps on a finite-dimensional space is smooth
  if its values on every vector are.
* `Manifold.contMDiff_frameDivergence`: the divergences of a smooth frame are smooth.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A field of linear maps on a finite-dimensional space is smooth if its values on every vector
are. -/
theorem contMDiff_clm_of_apply {n : WithTop ℕ∞} {F : M → V →L[ℝ] W}
    (h : ∀ v, ContMDiff I 𝓘(ℝ, W) n fun x => F x v) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) n F := by
  set b := finBasis ℝ V
  have hF : F = fun x => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (F x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hF]
  exact ContMDiff.sum fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ V W (b.coord j).toContinuousLinearMap).contMDiff.comp (h _)

variable [IsManifold I ∞ M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The divergences of a smooth frame are smooth. -/
theorem contMDiff_frameDivergence [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (frameDivergence he i) :=
  ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j

end Manifold
