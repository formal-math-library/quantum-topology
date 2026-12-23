/-
The divergence theorem for a frame of vector fields on a manifold without boundary.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.Divergence.Euclidean

/-!
# The divergence theorem for a frame

Let `M` be a Hausdorff, σ-compact manifold without boundary with a smooth frame `e`, and let
`h` be a continuously differentiable function on `M` with compact support.  Then

`∫ (e i h + (div e i) • h) = 0`

for the volume `Manifold.frameVolume e` of the frame, where `div e i` is
`Manifold.frameDivergence he i`, the sum over `j` of the structure functions `c j i j`.  In a
chart this is the divergence theorem of the model space for the field `e i` read in the chart
and multiplied by the density of the volume; a partition of unity reduces the general case to
functions with support in a chart.

## Main results

* `Manifold.continuous_frameDivergence`: the divergence of a frame field is continuous.
* `Manifold.integral_chartVolume`: integrals for the volume of a frame, computed in a chart.
* `Manifold.integral_frameDeriv_add_frameDivergence_smul`: the divergence theorem.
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

omit [MeasurableSpace M] [BorelSpace M] in
/-- The divergence of a field of a smooth frame, read in a chart: the divergence for Lebesgue
measure of the field read in the chart and multiplied by the density of the volume of the frame,
divided by the density. -/
theorem frameDivergence_extChartAt_symm (he : IsLocalFrameOn I E ∞ e univ) (i : ι) (x₀ : M)
    {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    frameDivergence he i ((extChartAt I x₀).symm y) =
      LinearMap.trace ℝ E
        (fderiv ℝ (fun y' => (chartDensity e x₀ y').toReal • chartVectorField (e i) x₀ y') y :
          E →ₗ[ℝ] E) / (chartDensity e x₀ y).toReal := by
  rw [trace_fderiv_toReal_chartDensity_smul_chartVectorField he i x₀ hy,
    mul_div_cancel_left₀ _ (toReal_chartDensity_pos he x₀ hy).ne']

omit [MeasurableSpace M] [BorelSpace M] in
/-- The divergence of a field of a smooth frame is a continuous function. -/
theorem continuous_frameDivergence (he : IsLocalFrameOn I E ∞ e univ) (i : ι) :
    Continuous (frameDivergence he i) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  have h1 : ContinuousOn (fun y => LinearMap.trace ℝ E
      (fderiv ℝ (fun y' => (chartDensity e x₀ y').toReal • chartVectorField (e i) x₀ y') y :
        E →ₗ[ℝ] E) / (chartDensity e x₀ y).toReal) (extChartAt I x₀).target := by
    refine ContinuousOn.div ?_ (contDiffOn_toReal_chartDensity he x₀).continuousOn
      fun y hy => (toReal_chartDensity_pos he x₀ hy).ne'
    have hd := (contDiffOn_toReal_chartDensity_smul_chartVectorField he i x₀).continuousOn_fderiv_of_isOpen
      hT (by simp)
    have hlin : Continuous fun L : E →L[ℝ] E => LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) :=
      ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact hlin.comp_continuousOn hd
  have h2 : ContinuousOn (frameDivergence he i) (extChartAt I x₀).source := by
    have h3 := h1.comp (continuousOn_extChartAt x₀) fun x hx => (extChartAt I x₀).map_source hx
    refine h3.congr fun x hx => ?_
    simp only [Function.comp]
    rw [← frameDivergence_extChartAt_symm he i x₀ ((extChartAt I x₀).map_source hx),
      (extChartAt I x₀).left_inv hx]
  exact h2.continuousAt (extChartAt_source_mem_nhds x₀)

/-- The integral of a function for the chart volume of a smooth frame is the integral over the
image of the chart, for Lebesgue measure, of the function read in the chart times the
density. -/
theorem integral_chartVolume (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {F : M → V}
    (hF : AEStronglyMeasurable F (chartVolume e x₀)) :
    ∫ x, F x ∂chartVolume e x₀ =
      ∫ y in (extChartAt I x₀).target,
        (chartDensity e x₀ y).toReal • F ((extChartAt I x₀).symm y) ∂(finBasis ℝ E).addHaar := by
  have hT := measurableSet_extChartAt_target I x₀
  have hρ : AEMeasurable (chartDensity e x₀)
      (((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target) := by
    have hc : ContinuousOn (chartDensity e x₀) (extChartAt I x₀).target := by
      have h := ENNReal.continuous_ofReal.comp_continuousOn
        (contDiffOn_toReal_chartDensity he x₀).continuousOn
      refine h.congr fun y hy => ?_
      exact (ENNReal.ofReal_toReal (chartDensity_ne_top he x₀ hy)).symm
    exact hc.aemeasurable hT
  have hfin : ∀ᵐ y ∂(((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target),
      chartDensity e x₀ y < ⊤ :=
    (ae_restrict_iff' hT).2 (Filter.Eventually.of_forall fun y hy =>
      (chartDensity_ne_top he x₀ hy).lt_top)
  have hmap : chartVolume e x₀ = Measure.map (extChartAt I x₀).symm
      ((((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target).withDensity
        (chartDensity e x₀)) := rfl
  rw [hmap] at hF ⊢
  rw [integral_map (aemeasurable_extChartAt_symm x₀ _ _) hF,
    integral_withDensity_eq_integral_toReal_smul₀ hρ hfin]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] [IsManifold I ∞ M] in
/-- The derivative along a vector field of a function vanishes outside the support of the
function. -/
theorem frameDeriv_eq_zero_of_notMem_tsupport (e : ι → (x : M) → TangentSpace I x) (i : ι)
    {h : M → V} {x : M} (hx : x ∉ tsupport h) : frameDeriv e i h x = 0 := by
  have h0 : h =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  unfold frameDeriv
  rw [h0.mfderiv_eq, mfderiv_const]
  rfl

/-- **The divergence theorem in a chart.**  On a manifold without boundary with a smooth frame,
the integral of `e i h + (div e i) • h` for the volume of the frame vanishes for every
continuously differentiable function `h` with compact support in the domain of a chart. -/
theorem integral_frameDeriv_add_frameDivergence_smul_of_tsupport_subset
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) (x₀ : M) {h : M → V}
    (hh : ContMDiff I 𝓘(ℝ, V) 1 h) (hc : HasCompactSupport h)
    (hsub : tsupport h ⊆ (chartAt H x₀).source) :
    ∫ x, (frameDeriv e i h x + frameDivergence he i x • h x) ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hsub' : tsupport h ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hTo := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  -- the integrand is continuous and vanishes outside the support of `h`
  have hFcont : Continuous fun x => frameDeriv e i h x + frameDivergence he i x • h x :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hh le_rfl).add
      ((continuous_frameDivergence he i).smul hh.continuous)
  have hFsupp : ∀ x, x ∉ tsupport h →
      frameDeriv e i h x + frameDivergence he i x • h x = 0 := by
    intro x hx
    rw [frameDeriv_eq_zero_of_notMem_tsupport e i hx, image_eq_zero_of_notMem_tsupport hx,
      smul_zero, add_zero]
  have hFcs : HasCompactSupport fun x => frameDeriv e i h x + frameDivergence he i x • h x :=
    hc.mono' fun x hx => by
      by_contra hxn
      exact hx (hFsupp x hxn)
  -- the integral is an integral in the chart
  have ha : ∫ x, (frameDeriv e i h x + frameDivergence he i x • h x) ∂frameVolume e =
      ∫ x, (frameDeriv e i h x + frameDivergence he i x • h x) ∂chartVolume e x₀ := by
    rw [← frameVolume_restrict_chartAt_source e x₀]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => hFsupp x fun hx' => hx (hsub hx')).symm
  have hmeas : AEStronglyMeasurable
      (fun x => frameDeriv e i h x + frameDivergence he i x • h x) (chartVolume e x₀) := by
    rw [← frameVolume_restrict_chartAt_source e x₀]
    exact (hFcont.integrable_of_hasCompactSupport hFcs).aestronglyMeasurable.restrict
  have hb := integral_chartVolume he x₀ hmeas
  -- the function read in the chart, extended by zero
  have hKc : IsCompact (extChartAt I x₀ '' tsupport h) :=
    hc.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsub')
  have hKT : extChartAt I x₀ '' tsupport h ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hsub' hx)
  set g : E → V := (extChartAt I x₀).target.indicator (h ∘ (extChartAt I x₀).symm) with hg
  have hgK : Function.support g ⊆ extChartAt I x₀ '' tsupport h := by
    intro y hy
    have hyT : y ∈ (extChartAt I x₀).target := by
      by_contra hn
      exact hy (indicator_of_notMem hn _)
    have hy2 : h ((extChartAt I x₀).symm y) ≠ 0 := by
      rwa [hg, Function.mem_support, indicator_of_mem hyT] at hy
    exact ⟨(extChartAt I x₀).symm y, subset_tsupport h hy2, (extChartAt I x₀).right_inv hyT⟩
  have hgts : tsupport g ⊆ extChartAt I x₀ '' tsupport h := closure_minimal hgK hKc.isClosed
  have hgc : HasCompactSupport g := hKc.of_isClosed_subset (isClosed_tsupport g) hgts
  have hgeq : ∀ y ∈ (extChartAt I x₀).target, g =ᶠ[𝓝 y] h ∘ (extChartAt I x₀).symm :=
    fun y hy => by
      filter_upwards [hTo.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
  have hgdiff : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ (extChartAt I x₀).target
    · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 (h ∘ (extChartAt I x₀).symm) y :=
        hh.contMDiffAt.comp y ((contMDiffOn_extChartAt_symm (I := I) (n := 1) x₀).contMDiffAt
          (hTo.mem_nhds hy))
      exact (contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq (hgeq y hy)
    · have h0 : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun hyK => hy (hKT hyK)] with z hz
        by_contra hne
        exact hz (hgK hne)
      exact contDiffAt_const.congr_of_eventuallyEq h0
  -- the divergence theorem in the model space
  have hE := integral_fderiv_apply_add_trace_smul_eq_zero (finBasis ℝ E).addHaar hTo hgdiff hgc
    (hgts.trans hKT) ((contDiffOn_toReal_chartDensity_smul_chartVectorField he i x₀).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  have hc' : ∫ y in (extChartAt I x₀).target, (chartDensity e x₀ y).toReal •
        (frameDeriv e i h ((extChartAt I x₀).symm y) +
          frameDivergence he i ((extChartAt I x₀).symm y) • h ((extChartAt I x₀).symm y))
        ∂(finBasis ℝ E).addHaar =
      ∫ y, (fderiv ℝ g y ((chartDensity e x₀ y).toReal • chartVectorField (e i) x₀ y) +
        LinearMap.trace ℝ E
          (fderiv ℝ (fun y' => (chartDensity e x₀ y').toReal • chartVectorField (e i) x₀ y') y :
            E →ₗ[ℝ] E) • g y) ∂(finBasis ℝ E).addHaar := by
    have hz : ∀ y, y ∉ (extChartAt I x₀).target →
        fderiv ℝ g y ((chartDensity e x₀ y).toReal • chartVectorField (e i) x₀ y) +
          LinearMap.trace ℝ E
            (fderiv ℝ (fun y' => (chartDensity e x₀ y').toReal • chartVectorField (e i) x₀ y') y :
              E →ₗ[ℝ] E) • g y = 0 := by
      intro y hy
      have h0 : g =ᶠ[𝓝 y] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h' => hy (hKT (hgts h'))
      rw [h0.fderiv_eq, h0.eq_of_nhds]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine setIntegral_congr_fun hTo.measurableSet fun y hy => ?_
    rw [(hgeq y hy).fderiv_eq, (hgeq y hy).eq_of_nhds, map_smul,
      fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy (hh.mdifferentiableAt one_ne_zero),
      trace_fderiv_toReal_chartDensity_smul_chartVectorField he i x₀ hy, smul_add, mul_smul]
    rfl
  rw [ha, hb, hc', hE]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι] [IsManifold I ∞ M] in
/-- The derivative along a vector field of a finite sum of differentiable functions is the sum
of the derivatives. -/
theorem frameDeriv_finsetSum (e : ι → (x : M) → TangentSpace I x) (i : ι) {κ : Type*}
    (s : Finset κ) {f : κ → M → V} {x : M}
    (hf : ∀ k ∈ s, MDifferentiableAt I 𝓘(ℝ, V) (f k) x) :
    frameDeriv e i (fun x => ∑ k ∈ s, f k x) x = ∑ k ∈ s, frameDeriv e i (f k) x := by
  classical
  have key : MDifferentiableAt I 𝓘(ℝ, V) (fun x => ∑ k ∈ s, f k x) x ∧
      frameDeriv e i (fun x => ∑ k ∈ s, f k x) x = ∑ k ∈ s, frameDeriv e i (f k) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨mdifferentiableAt_const, ?_⟩
      unfold frameDeriv
      rw [mfderiv_const]
      rfl
    | insert k s hk ih =>
      obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hk' := hf k (Finset.mem_insert_self k s)
      simp only [Finset.sum_insert hk]
      refine ⟨hk'.add h1, ?_⟩
      rw [← h2]
      have h := (hk'.hasMFDerivAt.add h1.hasMFDerivAt).mfderiv
      exact congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x)) h
  exact key.2

/-- On a manifold with a smooth frame, the function `e i h + (div e i) • h` is integrable for
the volume of the frame when `h` is continuously differentiable with compact support. -/
theorem integrable_frameDeriv_add_frameDivergence_smul (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) {h : M → V} (hh : ContMDiff I 𝓘(ℝ, V) 1 h) (hc : HasCompactSupport h) :
    Integrable (fun x => frameDeriv e i h x + frameDivergence he i x • h x) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hh
      le_rfl).add ((continuous_frameDivergence he i).smul hh.continuous)
  · refine hc.mono' fun x hx => ?_
    by_contra hxn
    refine hx ?_
    simp only
    rw [frameDeriv_eq_zero_of_notMem_tsupport e i hxn, image_eq_zero_of_notMem_tsupport hxn,
      smul_zero, add_zero]

/-- **The divergence theorem for a frame.**  On a Hausdorff, σ-compact manifold without
boundary with a smooth frame `e`, the integral of `e i h + (div e i) • h` for the volume of the
frame vanishes for every continuously differentiable function `h` with compact support: minus
the divergence `Manifold.frameDivergence` is the zeroth order part of the formal adjoint of the
derivative along `e i`. -/
theorem integral_frameDeriv_add_frameDivergence_smul [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) {h : M → V}
    (hh : ContMDiff I 𝓘(ℝ, V) 1 h) (hc : HasCompactSupport h) :
    ∫ x, (frameDeriv e i h x + frameDivergence he i x • h x) ∂frameVolume e = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) (isClosed_tsupport h)
  have hfin : {k | (Function.support (ρ k) ∩ tsupport h).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hc
  have hsum : ∀ x, h x = ∑ k ∈ hfin.toFinset, ρ k x • h x := by
    intro x
    by_cases hx : x ∈ tsupport h
    · have h2 : ∑ᶠ k, ρ k x = ∑ k ∈ hfin.toFinset, ρ k x :=
        finsum_eq_sum_of_support_subset _ fun k hk => by
          simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact ⟨x, hk, hx⟩
      rw [← Finset.sum_smul, ← h2, ρ.sum_eq_one hx, one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hsmooth : ∀ k, ContMDiff I 𝓘(ℝ, V) 1 fun x => ρ k x • h x := fun k =>
    ((ρ k).contMDiff.of_le (by simp)).smul hh
  have hpiece : ∀ k, ∫ x, (frameDeriv e i (fun x => ρ k x • h x) x +
      frameDivergence he i x • (ρ k x • h x)) ∂frameVolume e = 0 := fun k =>
    integral_frameDeriv_add_frameDivergence_smul_of_tsupport_subset he i (k : M) (hsmooth k)
      hc.smul_left ((tsupport_smul_subset_left _ _).trans (hρ k))
  have hlin : ∀ x, frameDeriv e i h x + frameDivergence he i x • h x =
      ∑ k ∈ hfin.toFinset, (frameDeriv e i (fun x => ρ k x • h x) x +
        frameDivergence he i x • (ρ k x • h x)) := by
    intro x
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← hsum x,
      ← frameDeriv_finsetSum e i _ fun k _ => (hsmooth k).mdifferentiableAt one_ne_zero]
    congr 2
    exact funext hsum
  simp_rw [hlin]
  rw [integral_finsetSum _ fun k _ =>
    integrable_frameDeriv_add_frameDivergence_smul he i (hsmooth k) hc.smul_left]
  exact Finset.sum_eq_zero fun k _ => hpiece k

/-- The volume of a smooth frame on a manifold without boundary is positive on nonempty open
sets: in a chart its density with respect to Lebesgue measure is continuous and positive. -/
theorem isOpenPosMeasure_frameVolume (he : IsLocalFrameOn I E ∞ e univ) :
    (frameVolume e).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hTo := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  have hy₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hpos := toReal_chartDensity_pos he x₀ hy₀
  -- an open set around the image of `x₀` on which the density is bounded below
  have hS : IsOpen (((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ∩
      ((extChartAt I x₀).target ∩ (fun y => (chartDensity e x₀ y).toReal) ⁻¹'
        Ioi ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2))) :=
    ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hTo hU).inter
      ((contDiffOn_toReal_chartDensity he x₀).continuousOn.isOpen_inter_preimage hTo isOpen_Ioi)
  have hmem : extChartAt I x₀ x₀ ∈ ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ∩
      ((extChartAt I x₀).target ∩ (fun y => (chartDensity e x₀ y).toReal) ⁻¹'
        Ioi ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2)) := by
    refine ⟨⟨hy₀, ?_⟩, hy₀, ?_⟩
    · rw [mem_preimage, extChartAt_to_inv]
      exact hx₀
    · exact half_lt_self hpos
  refine ne_of_gt ?_
  calc (0 : ENNReal)
      < ENNReal.ofReal ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2) *
          (finBasis ℝ E).addHaar (((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ∩
            ((extChartAt I x₀).target ∩ (fun y => (chartDensity e x₀ y).toReal) ⁻¹'
              Ioi ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2))) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hpos)).ne'
          (hS.measure_pos _ ⟨_, hmem⟩).ne'
    _ = ∫⁻ _ in ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ∩
          ((extChartAt I x₀).target ∩ (fun y => (chartDensity e x₀ y).toReal) ⁻¹'
            Ioi ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2)),
          ENNReal.ofReal ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2)
          ∂(finBasis ℝ E).addHaar := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U) ∩
          ((extChartAt I x₀).target ∩ (fun y => (chartDensity e x₀ y).toReal) ⁻¹'
            Ioi ((chartDensity e x₀ (extChartAt I x₀ x₀)).toReal / 2)),
          chartDensity e x₀ y ∂(finBasis ℝ E).addHaar :=
        setLIntegral_mono' hS.measurableSet fun y hy =>
          (ENNReal.ofReal_le_iff_le_toReal (chartDensity_ne_top he x₀ hy.1.1)).2 (le_of_lt hy.2.2)
    _ ≤ ∫⁻ y in (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U,
          chartDensity e x₀ y ∂(finBasis ℝ E).addHaar := lintegral_mono_set inter_subset_left
    _ = chartVolume e x₀ U := (chartVolume_apply e x₀ hU.measurableSet).symm
    _ ≤ frameVolume e U := Measure.le_iff'.1 (le_iSup (fun x => chartVolume e x) x₀) U

end Manifold
