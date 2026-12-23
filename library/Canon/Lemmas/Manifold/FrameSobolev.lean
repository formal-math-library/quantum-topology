/-
Linearity of weak derivatives along a frame.
-/
import Canon.Manifold.FrameSobolev

/-!
# Linearity of weak derivatives along a frame

The relation `Manifold.IsWeakFrameDeriv` is compatible with equality almost everywhere, with sums
and with multiplication by constants.  So the Sobolev classes `Manifold.MemFrameL2Sobolev` are
closed under sums and constant multiples and contain the zero function.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

variable {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f g f' g' : M → V}

/-- Being a weak derivative only depends on the two functions up to equality almost everywhere. -/
theorem IsWeakFrameDeriv.congr (h : IsWeakFrameDeriv he i f g)
    (hf : f =ᵐ[frameVolume e] f') (hg : g =ᵐ[frameVolume e] g') :
    IsWeakFrameDeriv he i f' g' := by
  intro w hw hc
  obtain ⟨h1, h2, h3⟩ := h w hw hc
  have e1 : (fun x => w x • g x) =ᵐ[frameVolume e] fun x => w x • g' x := by
    filter_upwards [hg] with x hx
    rw [hx]
  have e2 : (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f x)
      =ᵐ[frameVolume e] fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f' x := by
    filter_upwards [hf] with x hx
    rw [hx]
  exact ⟨h1.congr e1, h2.congr e2, by rw [← integral_congr_ae e1, ← integral_congr_ae e2, h3]⟩

/-- The zero function is a weak derivative of the zero function. -/
theorem isWeakFrameDeriv_zero (he : IsLocalFrameOn I E ∞ e univ) (i : ι) :
    IsWeakFrameDeriv he i (fun _ => (0 : V)) (fun _ => (0 : V)) := by
  intro w _ _
  simp

/-- Weak derivatives are additive. -/
theorem IsWeakFrameDeriv.add (h : IsWeakFrameDeriv he i f g) (h' : IsWeakFrameDeriv he i f' g') :
    IsWeakFrameDeriv he i (fun x => f x + f' x) (fun x => g x + g' x) := by
  intro w hw hc
  obtain ⟨h1, h2, h3⟩ := h w hw hc
  obtain ⟨h1', h2', h3'⟩ := h' w hw hc
  simp only [smul_add]
  refine ⟨h1.add h1', h2.add h2', ?_⟩
  rw [integral_add h1 h1', integral_add h2 h2', h3, h3', neg_add]

/-- Weak derivatives commute with multiplication by a constant. -/
theorem IsWeakFrameDeriv.const_smul (h : IsWeakFrameDeriv he i f g) (c : ℝ) :
    IsWeakFrameDeriv he i (fun x => c • f x) (fun x => c • g x) := by
  intro w hw hc
  obtain ⟨h1, h2, h3⟩ := h w hw hc
  simp only [smul_comm _ c]
  refine ⟨h1.smul c, h2.smul c, ?_⟩
  rw [integral_smul, integral_smul, h3, smul_neg]

/-- The zero function is of Sobolev class `L²_k`, for every `k`. -/
theorem memFrameL2Sobolev_zero (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    MemFrameL2Sobolev he k (fun _ => (0 : V)) := by
  induction k with
  | zero => exact MemLp.zero
  | succ k ih => exact ⟨MemLp.zero, fun _ _ => 0, fun i => ⟨isWeakFrameDeriv_zero he i, ih⟩⟩

/-- The sum of two functions of Sobolev class `L²_k` is of class `L²_k`. -/
theorem MemFrameL2Sobolev.add {k : ℕ} (h : MemFrameL2Sobolev he k f)
    (h' : MemFrameL2Sobolev he k f') : MemFrameL2Sobolev he k (fun x => f x + f' x) := by
  induction k generalizing f f' with
  | zero => exact MemLp.add h h'
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    obtain ⟨h0', g', hg'⟩ := h'
    exact ⟨h0.add h0', fun i x => g i x + g' i x,
      fun i => ⟨(hg i).1.add (hg' i).1, ih (hg i).2 (hg' i).2⟩⟩

/-- A constant multiple of a function of Sobolev class `L²_k` is of class `L²_k`. -/
theorem MemFrameL2Sobolev.const_smul {k : ℕ} (h : MemFrameL2Sobolev he k f) (c : ℝ) :
    MemFrameL2Sobolev he k (fun x => c • f x) := by
  induction k generalizing f with
  | zero => exact MemLp.const_smul h c
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    exact ⟨h0.const_smul c, fun i x => c • g i x,
      fun i => ⟨(hg i).1.const_smul c, ih (hg i).2⟩⟩

end Manifold
