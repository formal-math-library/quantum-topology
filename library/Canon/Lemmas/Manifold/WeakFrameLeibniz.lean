/-
The Leibniz rule for weak derivatives along a frame: products with smooth real functions.
-/
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Canon.Manifold.FrameSobolev

/-!
# The Leibniz rule for weak derivatives along a frame

If `g` is a weak derivative of `f` along the frame field `e i` (`Manifold.IsWeakFrameDeriv`) and
`a` is a smooth real function, then `a • g + (e i a) • f` is a weak derivative of `a • f`: test
the function `f` against `w * a` for a test function `w`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

variable {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f g : M → V}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
omit [BoundarylessManifold I M] in
/-- The Leibniz rule for the derivative along a frame field of a product of two smooth real
functions. -/
theorem frameDeriv_mul_of_contMDiff {w a : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (i : ι) (x : M) :
    frameDeriv e i (fun y => w y * a y) x =
      w x * frameDeriv e i a x + frameDeriv e i w x * a x := by
  have hw' : MDifferentiableAt I 𝓘(ℝ) w x := hw.mdifferentiableAt (by simp)
  have ha' : MDifferentiableAt I 𝓘(ℝ) a x := ha.mdifferentiableAt (by simp)
  have h := (hw'.hasMFDerivAt.mul' ha'.hasMFDerivAt).mfderiv
  simp only [frameDeriv]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h

/-- The Leibniz rule for weak derivatives along a frame field: if `g` is a weak derivative of the
locally integrable function `f` and `a` is a smooth real function whose derivative along the
field is continuous, then `a • g + (e i a) • f` is a weak derivative of `a • f`. -/
theorem IsWeakFrameDeriv.smul_left [T2Space M] {a : M → ℝ} (h : IsWeakFrameDeriv he i f g)
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hda : Continuous (frameDeriv e i a))
    (hf : LocallyIntegrable f (frameVolume e)) :
    IsWeakFrameDeriv he i (fun x => a x • f x)
      (fun x => a x • g x + frameDeriv e i a x • f x) := by
  intro w hw hc
  have hwa : ContMDiff I 𝓘(ℝ) ∞ (fun x => w x * a x) := hw.mul ha
  have hca : HasCompactSupport (fun x => w x * a x) := hc.mul_right
  obtain ⟨h1, h2, h3⟩ := h _ hwa hca
  have h4 : Integrable (fun x => (w x * frameDeriv e i a x) • f x) (frameVolume e) :=
    hf.integrable_smul_left_of_hasCompactSupport (hw.continuous.mul hda) hc.mul_right
  have e1 : (fun x => w x • (a x • g x + frameDeriv e i a x • f x)) =
      fun x => (w x * a x) • g x + (w x * frameDeriv e i a x) • f x := by
    funext x
    rw [smul_add, smul_smul, smul_smul]
  have e2 : (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • a x • f x) =
      fun x => (frameDeriv e i (fun y => w y * a y) x
        + frameDivergence he i x * (w x * a x)) • f x - (w x * frameDeriv e i a x) • f x := by
    funext x
    rw [frameDeriv_mul_of_contMDiff hw ha, smul_smul, ← sub_smul]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact h1.add h4
  · rw [e2]
    exact h2.sub h4
  · rw [e1, e2, integral_add h1 h4, integral_sub h2 h4, h3]
    abel

end Manifold
