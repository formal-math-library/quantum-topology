/-
The divergence theorem for weak derivatives.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Manifold.FrameSobolev
import Canon.SeibergWitten.Spinor

/-!
# The divergence theorem for weak derivatives

* `Manifold.IsWeakFrameDeriv.integral_eq_neg_integral_frameDivergence_smul`: the divergence theorem
  for weak derivatives on a compact manifold.
-/

open scoped Manifold ContDiff
open Set Quaternion MeasureTheory Manifold

noncomputable section

namespace Manifold

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The divergence theorem for weak derivatives on a compact manifold.**  On a compact manifold
with a frame, a weak derivative `g` of `f` along the field `e i` is integrable, and its integral
is minus the integral of `(div e i) • f`: the constant function `1` is a test function. -/
theorem IsWeakFrameDeriv.integral_eq_neg_integral_frameDivergence_smul [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f g : M → V} (h : IsWeakFrameDeriv he i f g) :
    Integrable g (frameVolume e) ∧
      Integrable (fun x => frameDivergence he i x • f x) (frameVolume e) ∧
      ∫ x, g x ∂frameVolume e = -∫ x, frameDivergence he i x • f x ∂frameVolume e := by
  obtain ⟨h1, h2, h3⟩ := h (fun _ => 1) contMDiff_const (HasCompactSupport.of_compactSpace _)
  have hd : ∀ x, frameDeriv e i (fun _ : M => (1 : ℝ)) x = 0 := by
    intro x
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  simp only [one_smul, hd, zero_add, mul_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Compact

end Manifold
