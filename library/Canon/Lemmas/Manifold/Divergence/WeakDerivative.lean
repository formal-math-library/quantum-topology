/-
Classical derivatives along a frame are weak derivatives; smooth functions are of every Sobolev
class.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Manifold.FrameSobolev

/-!
# Classical derivatives are weak derivatives

On a Hausdorff, σ-compact manifold without boundary with a smooth frame `e`, the derivative
along `e i` of a continuously differentiable function is a weak derivative of it in the sense of
`Manifold.IsWeakFrameDeriv`: this is the divergence theorem for the frame, applied to the
product of the function with a test function.  On a compact manifold it follows that smooth
functions are of Sobolev class `L²_k` for every `k`.

## Main results

* `Manifold.isWeakFrameDeriv_frameDeriv`: the classical derivative is a weak derivative.
* `Manifold.memFrameL2Sobolev_of_contMDiff`: smooth functions on a compact manifold are of class
  `L²_k`.
-/

open MeasureTheory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] [IsManifold I ∞ M] in
/-- The Leibniz rule for the derivative along a vector field of the product of a real function
and a vector-valued function. -/
theorem frameDeriv_fun_smul (e : ι → (x : M) → TangentSpace I x) (i : ι) {w : M → ℝ} {f : M → V}
    {x : M} (hw : MDifferentiableAt I 𝓘(ℝ) w x) (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    frameDeriv e i (fun y => w y • f y) x =
      w x • frameDeriv e i f x + frameDeriv e i w x • f x := by
  have hwf : MDifferentiableAt I 𝓘(ℝ, V) (fun y => w y • f y) x := hw.smul hf
  have hU : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have h1 := hw.differentiableWithinAt_writtenInExtChartAt
  have h2 := hf.differentiableWithinAt_writtenInExtChartAt
  have h3 : writtenInExtChartAt I 𝓘(ℝ, V) x (fun y => w y • f y) =
      fun y => writtenInExtChartAt I 𝓘(ℝ) x w y • writtenInExtChartAt I 𝓘(ℝ, V) x f y := by
    funext y
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq]
  unfold frameDeriv
  rw [hwf.mfderiv, hw.mfderiv, hf.mfderiv, h3, fderivWithin_fun_smul hU h1 h2]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  rfl

/-- **Classical derivatives are weak derivatives.**  On a Hausdorff, σ-compact manifold without
boundary with a smooth frame, the derivative along a frame field of a continuously
differentiable function is a weak derivative of it, by the divergence theorem. -/
theorem isWeakFrameDeriv_frameDeriv [T2Space M] [SigmaCompactSpace M] [CompleteSpace V]
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) 1 f) :
    IsWeakFrameDeriv he i f (frameDeriv e i f) := by
  intro w hw hc
  have := isLocallyFiniteMeasure_frameVolume he
  have hw1 : ContMDiff I 𝓘(ℝ) 1 w := hw.of_le (by simp)
  have hei := (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
  have hdf : Continuous (frameDeriv e i f) := continuous_frameDeriv hei hf le_rfl
  have hdw : Continuous (frameDeriv e i w) := continuous_frameDeriv hei hw1 le_rfl
  have h1 : Integrable (fun x => w x • frameDeriv e i f x) (frameVolume e) :=
    (hw.continuous.smul hdf).integrable_of_hasCompactSupport hc.smul_right
  have h2 : Integrable (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f x)
      (frameVolume e) := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hdw.add ((continuous_frameDivergence he i).mul hw.continuous)).smul hf.continuous) ?_
    exact HasCompactSupport.smul_right ((hasCompactSupport_frameDeriv e i hc).add hc.mul_left)
  refine ⟨h1, h2, ?_⟩
  have hdiv := integral_frameDeriv_add_frameDivergence_smul he i (h := fun y => w y • f y)
    (hw1.smul hf) (hc.smul_right (f' := f))
  have hpt : ∀ x, frameDeriv e i (fun y => w y • f y) x + frameDivergence he i x • (w x • f x) =
      w x • frameDeriv e i f x + (frameDeriv e i w x + frameDivergence he i x * w x) • f x := by
    intro x
    rw [frameDeriv_fun_smul e i (hw1.mdifferentiableAt one_ne_zero)
      (hf.mdifferentiableAt one_ne_zero), add_smul, mul_smul]
    abel
  simp_rw [hpt] at hdiv
  rw [integral_add h1 h2] at hdiv
  exact eq_neg_of_add_eq_zero_left hdiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] in
/-- The derivative of a smooth function along a smooth vector field is a smooth function. -/
theorem contMDiff_frameDeriv {i : ι}
    (hei : ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M)) {w : M → V}
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i w) := by
  have h1 : ContMDiff I (𝓘(ℝ, V)).tangent ∞
      fun x => tangentMap I 𝓘(ℝ, V) w (⟨x, e i x⟩ : TangentBundle I M) :=
    (hw.contMDiff_tangentMap (m := ∞) (by simp)).comp hei
  have h2 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, V)) (n := ∞)).comp h1
  rw [← modelWithCornersSelf_prod] at h2
  exact (ContinuousLinearMap.snd ℝ V V).contMDiff.comp h2

/-- **Smooth functions are of every Sobolev class.**  On a compact Hausdorff manifold without
boundary with a smooth frame, every smooth function is of class `L²_k` for every `k`, its
classical derivatives along the frame being weak derivatives. -/
theorem memFrameL2Sobolev_of_contMDiff [T2Space M] [CompactSpace M] [CompleteSpace V]
    (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    MemFrameL2Sobolev he k f := by
  have := isLocallyFiniteMeasure_frameVolume he
  induction k generalizing f with
  | zero => exact hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  | succ k ih =>
    exact ⟨hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f),
      fun i => frameDeriv e i f, fun i => ⟨isWeakFrameDeriv_frameDeriv he i (hf.of_le (by simp)),
        ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)⟩⟩

/-- Integration by parts for a vector field given by its components in the frame: on a
Hausdorff, σ-compact manifold without boundary, the integral of `∑ i, (e i w) * c i` for a test
function `w` and continuously differentiable components `c i` is minus the integral of `w` times
the divergence `∑ i, (e i (c i) + (div e i) * c i)` of the field. -/
theorem integral_sum_frameDeriv_mul_eq_neg [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {c : M → ι → ℝ}
    (hc : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun x => c x i) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hcs : HasCompactSupport w) :
    Integrable (fun x => ∑ i, frameDeriv e i w x * c x i) (frameVolume e) ∧
      ∫ x, ∑ i, frameDeriv e i w x * c x i ∂frameVolume e =
        -∫ x, w x * ∑ i, (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i)
          ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hwk := fun i => isWeakFrameDeriv_frameDeriv he i (hc i) w hw hcs
  have h4 : ∀ i, Integrable (fun x => w x * (frameDivergence he i x * c x i)) (frameVolume e) :=
    fun i => (hw.continuous.mul ((continuous_frameDivergence he i).mul
      (hc i).continuous)).integrable_of_hasCompactSupport hcs.mul_right
  have e1 : ∀ i, (fun x => frameDeriv e i w x * c x i) = fun x =>
      (frameDeriv e i w x + frameDivergence he i x * w x) • c x i
        - w x * (frameDivergence he i x * c x i) := by
    intro i
    funext x
    simp only [smul_eq_mul]
    ring
  have e2 : ∀ i, (fun x => w x * (frameDeriv e i (fun y => c y i) x
      + frameDivergence he i x * c x i)) = fun x =>
      w x • frameDeriv e i (fun y => c y i) x + w x * (frameDivergence he i x * c x i) := by
    intro i
    funext x
    simp only [smul_eq_mul]
    ring
  have h5 : ∀ i, Integrable (fun x => frameDeriv e i w x * c x i) (frameVolume e) := by
    intro i
    rw [e1 i]
    exact (hwk i).2.1.sub (h4 i)
  have h7 : ∀ i, Integrable (fun x => w x * (frameDeriv e i (fun y => c y i) x
      + frameDivergence he i x * c x i)) (frameVolume e) := by
    intro i
    rw [e2 i]
    exact (hwk i).1.add (h4 i)
  have h6 : ∀ i, ∫ x, frameDeriv e i w x * c x i ∂frameVolume e =
      -∫ x, w x * (frameDeriv e i (fun y => c y i) x + frameDivergence he i x * c x i)
        ∂frameVolume e := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hwk i
    rw [e1 i, e2 i, integral_sub h2 (h4 i), integral_add h1 (h4 i), h3]
    ring
  refine ⟨integrable_finsetSum _ fun i _ => h5 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h5 i]
  simp_rw [h6, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => h7 i, Finset.sum_neg_distrib]

end Manifold
