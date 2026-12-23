/-
Identifications of open sets of two framed manifolds which carry one frame to the other.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.Divergence.Frame
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Identifications of open sets of framed manifolds

Let `j` be a partial homeomorphism between two manifolds with frames `e'` and `e`, smooth in both
directions, whose differential carries `e' i` to `e i`.  On its source and target everything built
from the frames agrees: derivatives along the frame, structure functions, divergences and the
volume.  So a manifold with a long neck is compared with the manifolds with cylindrical ends of
its pieces.

## Main definitions

* `Manifold.IsFrameIdentification`: such a partial homeomorphism.

## Main results

* `Manifold.IsFrameIdentification.frameDeriv_comp`: derivatives along the frames.
* `Manifold.IsFrameIdentification.structureFunction_eq`: structure functions.
* `Manifold.IsFrameIdentification.map_restrict`: the volumes.
-/

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Module Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I' x}

/-- A partial homeomorphism, smooth in both directions, which carries the frame `e'` to the frame
`e` on its source. -/
structure IsFrameIdentification (e' : ι → (x : N) → TangentSpace I' x)
    (e : ι → (x : M) → TangentSpace I x) (j : OpenPartialHomeomorph N M) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ j.symm j.target
  mfderiv_eq : ∀ x ∈ j.source, ∀ i, mfderiv I' I j x (e' i x) = e i (j x)

namespace IsFrameIdentification

variable {j : OpenPartialHomeomorph N M} {x : N}

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The identification is differentiable on its source. -/
theorem mdifferentiableAt (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source) :
    MDifferentiableAt I' I j x :=
  (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The inverse is differentiable on the target. -/
theorem mdifferentiableAt_symm (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source) :
    MDifferentiableAt I I' j.symm (j x) :=
  (hj.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (j.map_source hx))).mdifferentiableAt
    (by simp)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The differential of the inverse is a left inverse of the differential. -/
theorem mfderiv_symm_mfderiv (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source)
    (v : TangentSpace I' x) : mfderiv I I' j.symm (j x) (mfderiv I' I j x v) = v := by
  have h : j.symm ∘ j =ᶠ[𝓝 x] id := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    exact j.left_inv hy
  have h' := mfderiv_comp x (hj.mdifferentiableAt_symm hx) (hj.mdifferentiableAt hx)
  rw [h.mfderiv_eq, mfderiv_id] at h'
  exact (congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I' x => L v) h').symm

omit [IsManifold I ∞ M] in
/-- An open set of a framed manifold is identified with itself. -/
theorem ofSet {s : Set M} (hs : IsOpen s) :
    IsFrameIdentification e e (OpenPartialHomeomorph.ofSet s hs) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_eq x _ i := by
    show mfderiv I I id x (e i x) = e i x
    rw [mfderiv_id]
    rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The inverse of an identification is one. -/
theorem symm (hj : IsFrameIdentification e' e j) : IsFrameIdentification e e' j.symm where
  contMDiffOn := hj.contMDiffOn_symm
  contMDiffOn_symm := by simpa using hj.contMDiffOn
  mfderiv_eq y hy i := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    rw [← hj.mfderiv_eq x hx i, hj.mfderiv_symm_mfderiv hx, j.left_inv hx]

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The differential of an identification is invertible on the source. -/
theorem isInvertible_mfderiv (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source) :
    (mfderiv I' I j x).IsInvertible := by
  have hr : ∀ w : TangentSpace I (j x),
      mfderiv I' I j x (mfderiv I I' j.symm (j x) w) = w := fun w => by
    have h := hj.symm.mfderiv_symm_mfderiv (j.map_source hx) w
    rw [OpenPartialHomeomorph.symm_symm, j.left_inv hx] at h
    exact h
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := mfderiv I I' j.symm (j x))
    (ContinuousLinearMap.ext hr) (ContinuousLinearMap.ext (hj.mfderiv_symm_mfderiv hx))

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Derivatives along the frames agree. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source) (i : ι) {f : M → V}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (j x)) :
    frameDeriv e' i (f ∘ j) x = frameDeriv e i f (j x) := by
  unfold frameDeriv
  rw [mfderiv_comp x hf (hj.mdifferentiableAt hx)]
  exact congrArg (mfderiv I 𝓘(ℝ, V) f (j x)) (hj.mfderiv_eq x hx i)

section Structure

variable [Fintype ι] {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}

omit [Fintype ι] in
/-- The differential preserves coefficients in the frames. -/
theorem coeff_mfderiv (hj : IsFrameIdentification e' e j) (hx : x ∈ j.source) (k : ι)
    (v : TangentSpace I' x) : he.coeff k (j x) (mfderiv I' I j x v) = he'.coeff k x v := by
  classical
  set b' := he'.toBasisAt (mem_univ x)
  set b := he.toBasisAt (mem_univ (j x))
  have h : b.coord k ∘ₗ (mfderiv I' I j x : TangentSpace I' x →ₗ[ℝ] TangentSpace I (j x)) =
      b'.coord k := b'.ext fun i => by
    have h1 : mfderiv I' I j x (b' i) = b i := by
      rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe]
      exact hj.mfderiv_eq x hx i
    simp [LinearMap.comp_apply, h1, Finsupp.single_apply]
  have h2 := LinearMap.congr_fun h v
  simpa [IsLocalFrameOn.coeff, b, b'] using h2

omit [Fintype ι] in
/-- **Structure functions agree.** -/
theorem structureFunction_eq [CompleteSpace E] (hj : IsFrameIdentification e' e j)
    (hx : x ∈ j.source) (i k l : ι) :
    structureFunction he' i k l x = structureFunction he i k l (j x) := by
  have hpull : ∀ m, VectorField.mpullback I' I j (e m) =ᶠ[𝓝 x] e' m := fun m => by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [VectorField.mpullback_apply, ← hj.mfderiv_eq y hy m,
      (hj.isInvertible_mfderiv hy).inverse_apply_self]
  have hd : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, e m y⟩ : TangentBundle I M)) (j x) := fun m =>
    ((he.contMDiffAt isOpen_univ (mem_univ _) m).mdifferentiableAt (by simp))
  have : IsManifold I' (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h := VectorField.mpullback_mlieBracket (hd i) (hd k)
    (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [(hpull i).mlieBracket_vectorField_eq (hpull k), VectorField.mpullback_apply] at h
  unfold structureFunction
  rw [← hj.coeff_mfderiv (he := he) hx, ← h, (hj.isInvertible_mfderiv hx).self_apply_inverse]

/-- The divergences agree. -/
theorem frameDivergence_eq [CompleteSpace E] (hj : IsFrameIdentification e' e j)
    (hx : x ∈ j.source) (i : ι) : frameDivergence he' i x = frameDivergence he i (j x) := by
  simp only [frameDivergence, hj.structureFunction_eq (he := he) hx]

end Structure

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N] [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I' N]
  [Fintype ι] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Images of measurable subsets of the source are measurable. -/
theorem measurableSet_image (hj : IsFrameIdentification e' e j) {s : Set N}
    (hs : MeasurableSet s) (hsj : s ⊆ j.source) : MeasurableSet (j '' s) := by
  rw [j.image_eq_target_inter_inv_preimage hsj]
  have h := hj.contMDiffOn_symm.continuousOn.domRestrict.measurable hs
  convert j.open_target.measurableSet.subtype_image h using 1
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨y, hy⟩, hys, rfl⟩
  · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
    exact ⟨hz, hzs⟩

/-- The volume of a small subset of the source is that of its image. -/
theorem frameVolume_image_of_subset_chart (hj : IsFrameIdentification e' e j) {s : Set N}
    (hs : MeasurableSet s) (hsj : s ⊆ j.source) (x₀ : N) (y₀ : M)
    (hs₀ : s ⊆ (chartAt H' x₀).source) (hs₁ : j '' s ⊆ (chartAt H y₀).source) :
    frameVolume e (j '' s) = frameVolume e' s := by
  set c := extChartAt I' x₀
  have hsc : s ⊆ c.source := by rwa [extChartAt_source]
  have hopen := isOpen_extChartAt_target_of_boundaryless (I := I') x₀
  set t := c.target ∩ c.symm ⁻¹' s
  have ht : MeasurableSet t := measurableSet_extChartAt_target_inter_preimage x₀ hs
  have hts : c.symm '' t = s := by
    rw [show t = c '' s from (c.image_eq_target_inter_inv_preimage hsc).symm,
      c.symm_image_image_of_subset_source hsc]
  have himg : (j ∘ c.symm) '' t = j '' s := by rw [image_comp, hts]
  have hdiff : ∀ z ∈ t, MDifferentiableAt 𝓘(ℝ, E) I' c.symm z := fun z hz =>
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
      (hopen.mem_nhds hz.1)).mdifferentiableAt one_ne_zero
  have hdj : ∀ z ∈ t, MDifferentiableAt 𝓘(ℝ, E) I (j ∘ c.symm) z := fun z hz =>
    (hj.mdifferentiableAt (hsj hz.2)).comp z (hdiff z hz)
  rw [← himg, frameVolume_image_eq_lintegral (f := j ∘ c.symm) e y₀ ht (himg ▸ hj.measurableSet_image hs hsj)
    (fun z hz z' hz' h => c.symm.injOn hz.1 hz'.1 (j.injOn (hsj hz.2) (hsj hz'.2) h))
    (himg ▸ hs₁) hdj, frameVolume_apply_of_subset e' x₀ hs hs₀, chartVolume_apply e' x₀ hs]
  refine setLIntegral_congr_fun ht fun z hz => ?_
  have hcz : c.symm z ∈ c.source := c.map_target hz.1
  set T := tangentCoordChange I' (c.symm z) x₀ (c.symm z)
  set G : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I' c.symm z
  have hTG : T.comp G = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (c ∘ c.symm) (T.comp G) z :=
      hasFDerivAt_extChartAt_comp I' (hdiff z hz) hcz
    have h2 : c ∘ c.symm =ᶠ[𝓝 z] fun w => w := by
      filter_upwards [hopen.mem_nhds hz.1] with w hw
      exact c.right_inv hw
    exact h1.unique ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq h2)
  have hTinj : Function.Injective T := by
    have hl : Function.LeftInverse (tangentCoordChange I' x₀ (c.symm z) (c.symm z)) T := fun w =>
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (c.symm z), hcz⟩,
        mem_extChartAt_source (c.symm z)⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source (c.symm z)))
    exact hl.injective
  have hGT : ∀ w, G (T w) = w := fun w => hTinj (by
    exact congrArg (fun L : E →L[ℝ] E => L (T w)) hTG)
  have hchain : ∀ w, mfderiv 𝓘(ℝ, E) I (j ∘ c.symm) z w =
      mfderiv I' I j (c.symm z) (G w) := fun w => by
    rw [mfderiv_comp z (hj.mdifferentiableAt (hsj hz.2)) (hdiff z hz)]
    rfl
  refine abs_det_mul_chartDensity_eq e (hs₁ (mem_image_of_mem j hz.2)) (hdj z hz) ?_
    (fun i => T (e' i (c.symm z))) fun i => ?_
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hchain] at hw
    have h0 : G w = 0 := by
      exact ((hj.mfderiv_symm_mfderiv (hsj hz.2) (G w)).symm.trans
        (congrArg (mfderiv I I' j.symm (j (c.symm z))) hw)).trans (map_zero _)
    exact ((congrArg (fun L : E →L[ℝ] E => L w) hTG).symm.trans (congrArg T h0)).trans T.map_zero
  · exact ((hchain _).trans ((congrArg (mfderiv I' I j (c.symm z)) (hGT _)).trans
      (hj.mfderiv_eq _ (hsj hz.2) i))).symm

/-- **The volume of a subset of the source is that of its image.** -/
theorem frameVolume_image [SigmaCompactSpace N] (hj : IsFrameIdentification e' e j) {s : Set N}
    (hs : MeasurableSet s) (hsj : s ⊆ j.source) : frameVolume e (j '' s) = frameVolume e' s := by
  have : SecondCountableTopology H' := I'.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H' N
  set W : N × M → Set N := fun p =>
    (chartAt H' p.1).source ∩ (j.source ∩ j ⁻¹' (chartAt H p.2).source)
  have hW : ∀ p, IsOpen (W p) := fun p => (chartAt H' p.1).open_source.inter
    (j.continuousOn.isOpen_inter_preimage j.open_source (chartAt H p.2).open_source)
  obtain ⟨T, hT, hTW⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  have hsub : s ⊆ ⋃ p ∈ T, W p := fun x hx => by
    rw [hTW]
    exact mem_iUnion.2 ⟨(x, j x), mem_chart_source H' x, hsj hx, mem_chart_source H (j x)⟩
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp [subset_empty_iff.1 (hsub.trans (by simp))]
  obtain ⟨q, rfl⟩ := hT.exists_eq_range hTne
  set A := disjointed fun n => s ∩ W (q n)
  have hA : ∀ n, MeasurableSet (A n) :=
    MeasurableSet.disjointed fun n => hs.inter (hW (q n)).measurableSet
  have hAW : ∀ n, A n ⊆ s ∩ W (q n) := disjointed_subset _
  have hAu : ⋃ n, A n = s := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_left]
    simpa using hsub
  have hAj : ∀ n, A n ⊆ j.source := fun n => (hAW n).trans (inter_subset_left.trans hsj)
  rw [← hAu, image_iUnion, measure_iUnion ?_ fun n => hj.measurableSet_image (hA n) (hAj n),
    measure_iUnion (disjoint_disjointed _) hA]
  · exact tsum_congr fun n => hj.frameVolume_image_of_subset_chart (hA n) (hAj n) (q n).1 (q n).2
      (fun x hx => (hAW n hx).2.1) (by rintro _ ⟨x, hx, rfl⟩; exact (hAW n hx).2.2.2)
  · intro n m hnm
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact (disjoint_left.1 (disjoint_disjointed _ hnm) hx)
      (j.injOn (hAj m hy) (hAj n hx) hyx ▸ hy)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I' N]
  [Fintype ι] [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The identification is almost everywhere measurable on its source. -/
theorem aemeasurable (hj : IsFrameIdentification e' e j) (μ : Measure N) :
    AEMeasurable j (μ.restrict j.source) :=
  hj.contMDiffOn.continuousOn.aemeasurable j.open_source.measurableSet

/-- **The volumes agree.** -/
theorem map_restrict [SigmaCompactSpace N] (hj : IsFrameIdentification e' e j) :
    ((frameVolume e').restrict j.source).map j = (frameVolume e).restrict j.target := by
  ext t ht
  have hm : MeasurableSet (j.source ∩ j ⁻¹' t) := by
    have h := hj.contMDiffOn.continuousOn.domRestrict.measurable ht
    convert j.open_source.measurableSet.subtype_image h using 1
    ext y
    constructor
    · rintro ⟨hy, hys⟩
      exact ⟨⟨y, hy⟩, hys, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
      exact ⟨hz, hzs⟩
  rw [Measure.map_apply_of_aemeasurable (hj.aemeasurable _) ht, Measure.restrict_apply ht,
    Measure.restrict_apply' j.open_source.measurableSet, inter_comm,
    ← hj.frameVolume_image hm inter_subset_left]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    exact ⟨hxt, j.map_source hx⟩
  · rintro ⟨hyt, hy⟩
    exact ⟨j.symm y, ⟨j.map_target hy, by rwa [mem_preimage, j.right_inv hy]⟩, j.right_inv hy⟩

end Volume

end IsFrameIdentification

end Manifold
