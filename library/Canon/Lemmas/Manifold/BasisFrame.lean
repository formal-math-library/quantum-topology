/-
The frame of constant fields on a vector space.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel

/-!
# Constant frames of a vector space

A basis of a vector space is a frame of constant fields. Its volume is a multiple of any Haar
measure.

## Main definition

* `Manifold.basisFrame`: the frame.

## Main results

* `Manifold.isLocalFrameOn_basisFrame`, `Manifold.frameDeriv_basisFrame`,
  `Manifold.exists_frameVolume_basisFrame`: its basic properties.
-/

open MeasureTheory Module
open scoped ContDiff ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The constant fields along a basis of a vector space. -/
def basisFrame (b : Basis ι ℝ E) (i : ι) (x : E) : TangentSpace 𝓘(ℝ, E) x := b i

/-- The constant fields along a basis are a frame. -/
theorem isLocalFrameOn_basisFrame (b : Basis ι ℝ E) :
    IsLocalFrameOn 𝓘(ℝ, E) E ∞ (basisFrame b) Set.univ where
  linearIndependent _ := b.linearIndependent
  generating _ := b.span_eq.ge
  contMDiffOn _ := (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn

/-- The derivatives along the frame are the derivatives along the basis. -/
theorem frameDeriv_basisFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Basis ι ℝ E) (i : ι) (f : E → V) (x : E) :
    frameDeriv (basisFrame b) i f x = fderiv ℝ f x (b i) := by
  rw [frameDeriv, mfderiv_eq_fderiv]
  rfl

/-- The volume of the frame is a multiple of any Haar measure. -/
theorem exists_frameVolume_basisFrame [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (b : Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ frameVolume (basisFrame b) = c • μ := by
  refine ⟨(μ (parallelepiped b))⁻¹, ENNReal.inv_ne_zero.2 ?_, ENNReal.inv_ne_top.2 ?_,
    frameVolume_vectorSpace_const μ b⟩
  · exact b.parallelepiped.isCompact.measure_ne_top
  · exact (Measure.measure_pos_of_nonempty_interior μ b.parallelepiped.interior_nonempty).ne'

end Manifold
