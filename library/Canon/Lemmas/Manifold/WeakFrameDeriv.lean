/-
Uniqueness of weak derivatives along a frame, and their behaviour under continuous linear maps.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import Canon.Manifold.FrameSobolev
import Canon.Lemmas.Manifold.FrameSobolev

/-!
# Uniqueness of weak derivatives along a frame

On a Hausdorff, sigma-compact manifold a weak derivative along a frame field
(`Manifold.IsWeakFrameDeriv`) is locally integrable and is determined almost everywhere by the
function.  Continuous linear maps carry weak derivatives to weak derivatives, and Sobolev classes
(`Manifold.MemFrameL2Sobolev`) to Sobolev classes; the Sobolev classes decrease with the order and
only depend on the function up to equality almost everywhere, and every weak derivative of a
function of class `L²_(k+1)` is of class `L²_k`.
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
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']

variable {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f g g' : M → V}

/-- A weak derivative along a frame field is locally integrable for the volume of the frame. -/
theorem IsWeakFrameDeriv.locallyIntegrable [T2Space M] (h : IsWeakFrameDeriv he i f g) :
    LocallyIntegrable g (frameVolume e) := by
  intro x
  obtain ⟨w⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp w.eventuallyEq_one
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  have h1 := (h w w.contMDiff w.hasCompactSupport).1
  refine h1.integrableOn.congr_fun (fun y hy => ?_) hUo.measurableSet
  simp only
  rw [hU y hy, Pi.one_apply, one_smul]

/-- Two weak derivatives of one function along a frame field agree almost everywhere. -/
theorem IsWeakFrameDeriv.ae_eq [T2Space M] [SigmaCompactSpace M]
    (h : IsWeakFrameDeriv he i f g) (h' : IsWeakFrameDeriv he i f g') :
    g =ᵐ[frameVolume e] g' := by
  have key : ∀ᵐ x ∂frameVolume e, (g - g') x = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (h.locallyIntegrable.sub h'.locallyIntegrable) fun w hw hc => ?_
    obtain ⟨h1, -, h3⟩ := h w hw hc
    obtain ⟨h1', -, h3'⟩ := h' w hw hc
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub h1 h1', h3, h3', sub_self]
  filter_upwards [key] with x hx
  exact sub_eq_zero.mp hx

/-- A continuous linear map carries weak derivatives to weak derivatives. -/
theorem IsWeakFrameDeriv.clm_comp (h : IsWeakFrameDeriv he i f g) (L : V →L[ℝ] V') :
    IsWeakFrameDeriv he i (fun x => L (f x)) (fun x => L (g x)) := by
  intro w hw hc
  obtain ⟨h1, h2, h3⟩ := h w hw hc
  simp only [← map_smul]
  refine ⟨L.integrable_comp h1, L.integrable_comp h2, ?_⟩
  rw [L.integral_comp_comm h1, L.integral_comp_comm h2, h3, map_neg]

/-- Membership in a Sobolev class only depends on the function up to equality almost
everywhere. -/
theorem MemFrameL2Sobolev.congr_ae {k : ℕ} {f f' : M → V} (h : MemFrameL2Sobolev he k f)
    (hf : f =ᵐ[frameVolume e] f') : MemFrameL2Sobolev he k f' := by
  cases k with
  | zero => exact MemLp.ae_eq hf h
  | succ k =>
    obtain ⟨h0, g, hg⟩ := h
    exact ⟨MemLp.ae_eq hf h0, g, fun i => ⟨(hg i).1.congr hf (ae_eq_refl _), (hg i).2⟩⟩

/-- A continuous linear map carries functions of class `L²_k` to functions of class `L²_k`. -/
theorem MemFrameL2Sobolev.clm_comp {k : ℕ} {f : M → V} (h : MemFrameL2Sobolev he k f)
    (L : V →L[ℝ] V') : MemFrameL2Sobolev he k fun x => L (f x) := by
  induction k generalizing f with
  | zero => exact L.comp_memLp' h
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    exact ⟨L.comp_memLp' h0, fun i x => L (g i x), fun i => ⟨(hg i).1.clm_comp L, ih (hg i).2⟩⟩

/-- A function of class `L²_{k+1}` is of class `L²_k`. -/
theorem MemFrameL2Sobolev.of_succ {k : ℕ} {f : M → V} (h : MemFrameL2Sobolev he (k + 1) f) :
    MemFrameL2Sobolev he k f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := h
    exact ⟨h0, g, fun i => ⟨(hg i).1, ih (hg i).2⟩⟩

/-- A function of class `L²_k` is square integrable. -/
theorem MemFrameL2Sobolev.memLp {k : ℕ} {f : M → V} (h : MemFrameL2Sobolev he k f) :
    MemLp f 2 (frameVolume e) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- Every weak derivative of a function of class `L²_(k+1)` is of class `L²_k`. -/
theorem MemFrameL2Sobolev.of_isWeakFrameDeriv [T2Space M] [SigmaCompactSpace M] {k : ℕ}
    {f g : M → V} (h : MemFrameL2Sobolev he (k + 1) f) (hg : IsWeakFrameDeriv he i f g) :
    MemFrameL2Sobolev he k g := by
  obtain ⟨-, g', hg'⟩ := h
  exact (hg' i).2.congr_ae ((hg' i).1.ae_eq hg)

end Manifold
