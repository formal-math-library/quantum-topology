/-
The signed count of preimages as an integral for the volume of a frame.
-/
import Canon.Lemmas.Analysis.JacobianDegree
import Canon.Lemmas.Manifold.Divergence.Frame

/-!
# Maps from a manifold with a frame to the model space

Let `F` be smooth on an open set `W` of a manifold with a frame `e`, with values in the model
vector space with a basis `b`; its Jacobian is the determinant in `b` of the derivatives of `F`
along the frame.  The critical values are null, and near a regular value over which `F` is proper
the integral of `g ∘ F` times the Jacobian is an integer times the integral of `g`: in a chart
around each preimage this is the degree of a map of the model space over a small ball.

## Main results

* `Manifold.exists_regular_value_frameDeriv`: every open set holds a regular value.
* `Manifold.exists_int_setIntegral_comp_mul_det`: the signed count of the preimages.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open MeasureTheory Module Set Filter Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  (b : Basis ι ℝ E) {F : M → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Jacobian in a chart is that of the map read in the chart times the determinant of the
frame read in the chart. -/
theorem det_frameDeriv_extChartAt_symm (c : M) {y : E} (hy : y ∈ (extChartAt I c).target)
    (hF : MDifferentiableAt I 𝓘(ℝ, E) F ((extChartAt I c).symm y)) :
    b.det (fun i => frameDeriv e i F ((extChartAt I c).symm y)) =
      (fderiv ℝ (F ∘ (extChartAt I c).symm) y).det *
        b.det (fun i => chartVectorField (e i) c y) := by
  have h : (fun i => frameDeriv e i F ((extChartAt I c).symm y)) =
      (fderiv ℝ (F ∘ (extChartAt I c).symm) y : E →ₗ[ℝ] E) ∘
        fun i => chartVectorField (e i) c y :=
    funext fun i => (fderiv_comp_extChartAt_symm_chartVectorField (e i) c hy hF).symm
  rw [h, Basis.det_comp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A map which is smooth on an open set is smooth in charts. -/
theorem contDiffOn_comp_extChartAt_symm_of_forall {W : Set M}
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E) ∞ F x) (c : M) :
    ContDiffOn ℝ ∞ (F ∘ (extChartAt I c).symm)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) := fun y hy =>
  (contMDiffAt_iff_contDiffAt.1 ((hF _ hy.2).comp y
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless c).mem_nhds hy.1)))).contDiffWithinAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The preimage of an open set in the image of a chart is open. -/
theorem isOpen_target_inter_preimage_symm {W : Set M} (hW : IsOpen W) (c : M) :
    IsOpen ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) :=
  (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target_of_boundaryless c) hW

variable (he : IsLocalFrameOn I E ∞ e univ)
include he

/-- The density of the volume of the frame in a chart: the inverse of a positive multiple of the
absolute value of its determinant in the basis. -/
theorem toReal_chartDensity_eq_inv_abs_det (c : M) {y : E} (hy : y ∈ (extChartAt I c).target) :
    (chartDensity e c y).toReal =
        (((finBasis ℝ E).addHaar.addHaarScalarFactor b.addHaar : ℝ) *
          |b.det (fun i => chartVectorField (e i) c y)|)⁻¹ ∧
      b.det (fun i => chartVectorField (e i) c y) ≠ 0 := by
  set μ := (finBasis ℝ E).addHaar
  set d := b.det (fun i => chartVectorField (e i) c y) with hd
  have hv : μ (parallelepiped fun i => chartVectorField (e i) c y) =
      (μ.addHaarScalarFactor b.addHaar : ℝ≥0∞) * ENNReal.ofReal |d| := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ b.addHaar]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.addHaar_parallelepiped]
  have hden : chartDensity e c y =
      ((μ.addHaarScalarFactor b.addHaar : ℝ≥0∞) * ENNReal.ofReal |d|)⁻¹ := by
    unfold chartDensity
    rw [← hv]
    congr 3
    funext i
    exact tangentCoordChange_apply_eq_chartVectorField (e i) c hy
  refine ⟨?_, fun h0 => chartDensity_ne_top he c hy ?_⟩
  · rw [hden, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  · rw [hden, h0]
    simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- The determinant of the frame read in a chart is continuous. -/
theorem continuousOn_det_chartVectorField (c : M) :
    ContinuousOn (fun y => b.det (fun i => chartVectorField (e i) c y))
      (extChartAt I c).target := by
  simp only [Basis.det_apply]
  refine Continuous.comp_continuousOn (g := Matrix.det) continuous_id.matrix_det ?_
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact ((b.coord i).continuous_of_finiteDimensional).comp_continuousOn
    (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he j) c).continuousOn

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Jacobian is continuous where the map is smooth. -/
theorem continuousOn_det_frameDeriv {W : Set M} (hW : IsOpen W)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E) ∞ F x) :
    ContinuousOn (fun x => b.det (fun i => frameDeriv e i F x)) W := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  set φ := extChartAt I x
  have hy : φ x ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨mem_extChartAt_target x, by simpa [φ] using hx⟩
  have hT := isOpen_target_inter_preimage_symm (I := I) hW x
  have hc : ContinuousAt (fun y => (fderiv ℝ (F ∘ φ.symm) y).det *
      b.det (fun i => chartVectorField (e i) x y)) (φ x) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      ((contDiffOn_comp_extChartAt_symm_of_forall hF x).continuousOn_fderiv_of_isOpen hT (by simp))).mul
      ((continuousOn_det_chartVectorField b he x).mono inter_subset_left)).continuousAt
        (hT.mem_nhds hy)
  refine (hc.comp (continuousAt_extChartAt x)).congr ?_
  filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds (mem_extChartAt_source x),
    hW.mem_nhds hx] with z hz hzW
  have h := det_frameDeriv_extChartAt_symm (e := e) b x (φ.map_source hz)
    (by rw [φ.left_inv hz]; exact (hF z hzW).mdifferentiableAt (by simp))
  rw [φ.left_inv hz] at h
  exact h.symm

/-- **Sard's theorem**: every non-empty open set holds a regular value. -/
theorem exists_regular_value_frameDeriv [SigmaCompactSpace M] {W : Set M} (hW : IsOpen W)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E) ∞ F x) {V : Set E} (hV : IsOpen V)
    (hne : V.Nonempty) :
    ∃ y ∈ V, ∀ x ∈ W, F x = y → b.det (fun i => frameDeriv e i F x) ≠ 0 := by
  obtain ⟨s, hsc, hs⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (extChartAt I x).source) fun x => extChartAt_source_mem_nhds (I := I) x
  set crit : M → Set E := fun c => {z ∈ (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W |
    (fderiv ℝ (F ∘ (extChartAt I c).symm) z).det = 0}
  have hnull : ∀ c, b.addHaar ((F ∘ (extChartAt I c).symm) '' crit c) = 0 := fun c =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero b.addHaar (fun z hz =>
      (((contDiffOn_comp_extChartAt_symm_of_forall hF c).contDiffAt
        ((isOpen_target_inter_preimage_symm hW c).mem_nhds hz.1)).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  have h0 : b.addHaar (⋃ c ∈ s, (F ∘ (extChartAt I c).symm) '' crit c) = 0 :=
    (measure_biUnion_null_iff hsc).2 fun c _ => hnull c
  obtain ⟨y, hyV, hy⟩ : ∃ y ∈ V, y ∉ ⋃ c ∈ s, (F ∘ (extChartAt I c).symm) '' crit c := by
    by_contra h
    push Not at h
    exact (hV.measure_pos b.addHaar hne).ne' (measure_mono_null h h0)
  refine ⟨y, hyV, fun x hx hxy hdet => hy ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hs ▸ mem_univ x : x ∈ ⋃ c ∈ s, (extChartAt I c).source)
  set φ := extChartAt I c
  have hinv : φ.symm (φ x) = x := φ.left_inv hxc
  have h := det_frameDeriv_extChartAt_symm (e := e) b c (φ.map_source hxc)
    (by rw [hinv]; exact (hF x hx).mdifferentiableAt (by simp))
  rw [hinv, hdet] at h
  refine mem_biUnion hc ⟨φ x, ⟨⟨φ.map_source hxc, show φ.symm (φ x) ∈ W by rwa [hinv]⟩,
    (mul_eq_zero.1 h.symm).resolve_right
      (toReal_chartDensity_eq_inv_abs_det b he c (φ.map_source hxc)).2⟩, ?_⟩
  rw [Function.comp_apply, hinv, hxy]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit he [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The preimages of a regular value are isolated. -/
theorem eventually_eq_of_det_frameDeriv_ne_zero {x : M}
    (hF : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ, E) ∞ F z)
    (hreg : b.det (fun i => frameDeriv e i F x) ≠ 0) :
    ∀ᶠ z in 𝓝 x, F z = F x → z = x := by
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 hF
  set φ := extChartAt I x
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hinv : φ.symm (φ x) = x := φ.left_inv hxs
  have hy : φ x ∈ φ.target ∩ φ.symm ⁻¹' W :=
    ⟨φ.map_source hxs, show φ.symm (φ x) ∈ W by rwa [hinv]⟩
  have h := det_frameDeriv_extChartAt_symm (e := e) b x hy.1
    (by rw [hinv]; exact (hW x hxW).mdifferentiableAt (by simp))
  rw [hinv] at h
  have hd : (fderiv ℝ (F ∘ φ.symm) (φ x)).det ≠ 0 := fun h0 => hreg (by rw [h, h0, zero_mul])
  have hs : HasStrictFDerivAt (F ∘ φ.symm)
      ((fderiv ℝ (F ∘ φ.symm) (φ x)).toContinuousLinearEquivOfDetNeZero hd : E →L[ℝ] E) (φ x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((contDiffOn_comp_extChartAt_symm_of_forall hW x).contDiffAt
      ((isOpen_target_inter_preimage_symm hWo x).mem_nhds hy)).hasStrictFDerivAt (by simp)
  filter_upwards [(continuousAt_extChartAt x).eventually
      ((hs.toOpenPartialHomeomorph _).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source),
    (isOpen_extChartAt_source (I := I) x).mem_nhds hxs] with z hz hzs hzx
  refine φ.injOn hzs hxs ((hs.toOpenPartialHomeomorph _).injOn hz
    hs.mem_toOpenPartialHomeomorph_source ?_)
  rw [hs.toOpenPartialHomeomorph_coe, Function.comp_apply, Function.comp_apply,
    φ.left_inv hzs, hinv, hzx]

omit [T2Space M] in
/-- The integral over a small neighbourhood of one regular preimage. -/
theorem exists_int_setIntegral_sheet {x : M} {N : Set M} (hN : IsOpen N) (hxN : x ∈ N)
    (hF : ∀ z ∈ N, ContMDiffAt I 𝓘(ℝ, E) ∞ F z) (hiso : ∀ z ∈ N, F z = F x → z = x) :
    ∃ S, IsOpen S ∧ x ∈ S ∧ S ⊆ N ∧ ∃ r > (0 : ℝ), ∃ k : ℤ, ∀ g : E → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ ball (F x) r →
      ∫ z in S, g (F z) * b.det (fun i => frameDeriv e i F z) ∂frameVolume e =
        k * ∫ w, g w ∂b.addHaar := by
  set φ := extChartAt I x with hφ
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  have hinv : φ.symm (φ x) = x := φ.left_inv hxs
  have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' N) := isOpen_target_inter_preimage_symm hN x
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hT (φ x)
    ⟨φ.map_source hxs, show φ.symm (φ x) ∈ N by rwa [hinv]⟩
  set f : E → E := fun z => F (φ.symm z) - F x with hf
  have hfs : ContDiffOn ℝ ∞ f (ball (φ x) ε) :=
    ((contDiffOn_comp_extChartAt_symm_of_forall hF x).mono hball).sub contDiffOn_const
  set K := closedBall (φ x) (ε / 2) with hK
  have hKball : closedBall (φ x) (ε / 2) ⊆ ball (φ x) ε := closedBall_subset_ball (by linarith)
  have hne : ∀ z ∈ ball (φ x) ε, z ≠ φ x → f z ≠ 0 := by
    intro z hz hzne h0
    refine hzne ?_
    have := hiso _ (hball hz).2 (sub_eq_zero.1 h0)
    rw [← φ.right_inv (hball hz).1, this]
  set S : Set M := φ.source ∩ φ ⁻¹' ball (φ x) (3 * ε / 4) with hS
  have hSo : IsOpen S := isOpen_extChartAt_preimage' x isOpen_ball
  have hsub : ball (φ x) (3 * ε / 4) ⊆ ball (φ x) ε := ball_subset_ball (by linarith)
  have hSN : S ⊆ N := fun z hz => by
    have := (hball (hsub hz.2)).2
    rwa [mem_preimage, φ.left_inv hz.1] at this
  obtain ⟨r, hr, hbig⟩ : ∃ r > (0 : ℝ), ∀ z ∈ ball (φ x) (3 * ε / 4), z ∉ K → r ≤ ‖f z‖ := by
    set A := closedBall (φ x) (3 * ε / 4) \ ball (φ x) (ε / 2) with hA
    have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
    have hAsub : A ⊆ ball (φ x) ε := fun z hz =>
      closedBall_subset_ball (by linarith) hz.1
    have hmem : ∀ z ∈ ball (φ x) (3 * ε / 4), z ∉ K → z ∈ A := fun z hz hzK =>
      ⟨ball_subset_closedBall hz, fun h => hzK (ball_subset_closedBall h)⟩
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz hzK => absurd (h ▸ hmem z hz hzK) (notMem_empty z)⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hAc.exists_isMinOn h (hfs.continuousOn.mono hAsub).norm
    exact ⟨‖f z₀‖, norm_pos_iff.2 (hne z₀ (hAsub hz₀) fun h0 =>
      hz₀.2 (h0 ▸ mem_ball_self (half_pos hε))), fun z hz hzK => hmin (hmem z hz hzK)⟩
  obtain ⟨k, hk⟩ := Degree.exists_int_setIntegral_det_fderiv_mul_comp (finBasis ℝ E).addHaar
    (isOpen_ball (x := φ x) (ε := 3 * ε / 4)) (isCompact_closedBall (φ x) (ε / 2))
    (closedBall_subset_ball (by linarith)) (hfs.mono hsub) hr hbig
  set d : E → ℝ := fun z => b.det (fun i => chartVectorField (e i) x z) with hd
  have hd0 : ∀ z ∈ ball (φ x) (3 * ε / 4), d z ≠ 0 := fun z hz =>
    (toReal_chartDensity_eq_inv_abs_det b he x (hball (hsub hz)).1).2
  obtain ⟨s, hs⟩ : ∃ s : ℤ, ∀ z ∈ ball (φ x) (3 * ε / 4), |d z|⁻¹ * d z = (s : ℝ) := by
    have hdc : ContinuousOn d (ball (φ x) (3 * ε / 4)) :=
      (continuousOn_det_chartVectorField b he x).mono fun z hz => (hball (hsub hz)).1
    have hq : ContinuousOn (fun z => |d z|⁻¹ * d z) (ball (φ x) (3 * ε / 4)) :=
      (hdc.abs.inv₀ fun z hz => abs_ne_zero.2 (hd0 z hz)).mul hdc
    rcases (convex_ball (φ x) (3 * ε / 4)).isPreconnected.eq_or_eq_neg_of_sq_eq hq
      (continuousOn_const (c := (1 : ℝ)))
      (fun z hz => by
        simp only [Pi.pow_apply, one_pow, mul_pow, inv_pow, sq_abs]
        exact inv_mul_cancel₀ (pow_ne_zero 2 (hd0 z hz)))
      (fun _ => one_ne_zero) with h | h
    · exact ⟨1, fun z hz => by simpa using h hz⟩
    · exact ⟨-1, fun z hz => by simpa using h hz⟩
  refine ⟨S, hSo, ⟨hxs, mem_ball_self (by linarith)⟩, hSN, r, hr, s * k, fun g hg hgs => ?_⟩
  set G : M → ℝ := fun z => g (F z) * b.det (fun i => frameDeriv e i F z) with hG
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall (F x) r).of_isClosed_subset (isClosed_tsupport g)
      (hgs.trans ball_subset_closedBall)
  have hGS : ContinuousOn G S :=
    (hg.continuous.comp_continuousOn fun z hz =>
      (hF z (hSN hz)).continuousAt.continuousWithinAt).mul
      ((continuousOn_det_frameDeriv b he hN hF).mono hSN)
  have hmeas : AEStronglyMeasurable (S.indicator G) (chartVolume e x) :=
    (aestronglyMeasurable_indicator_iff hSo.measurableSet).2
      (hGS.aestronglyMeasurable hSo.measurableSet)
  set ν := (finBasis ℝ E).addHaar
  set c : ℝ := (ν.addHaarScalarFactor b.addHaar : ℝ) with hc
  have hmemS : ∀ z ∈ φ.target, (φ.symm z ∈ S ↔ z ∈ ball (φ x) (3 * ε / 4)) := fun z hz => by
    simp [hS, φ.map_target hz, φ.right_inv hz]
  have hstep : ∫ z in S, G z ∂frameVolume e =
      ∫ z in ball (φ x) (3 * ε / 4),
        (c⁻¹ * s) * ((fderiv ℝ f z).det * g (f z + F x)) ∂ν := by
    rw [← inter_eq_left.2 (show S ⊆ (chartAt H x).source from fun z hz => by
        simpa [hφ, extChartAt_source] using hz.1), ← Measure.restrict_restrict hSo.measurableSet,
      frameVolume_restrict_chartAt_source, ← integral_indicator hSo.measurableSet,
      integral_chartVolume he x hmeas]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I x)
      (fun z hz => (hball (hsub hz)).1) (fun z hz => by
        rw [indicator_of_notMem fun h => hz.2 ((hmemS z hz.1).1 h), smul_zero])).trans ?_
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hzt := (hball (hsub hz)).1
    rw [indicator_of_mem ((hmemS z hzt).2 hz), smul_eq_mul,
      (toReal_chartDensity_eq_inv_abs_det b he x hzt).1, ← hs z hz]
    simp only [hG, hf, hd, sub_add_cancel]
    rw [det_frameDeriv_extChartAt_symm b x hzt
        ((hF _ (hball (hsub hz)).2).mdifferentiableAt (by simp)),
      show (fun z => F (φ.symm z) - F x) = fun z => (F ∘ φ.symm) z - F x from rfl,
      fderiv_sub_const, mul_inv]
    ring
  rw [hstep, integral_const_mul, hk (fun w => g (w + F x)) (hg.comp (contDiff_id.add
    contDiff_const)) (hgc.comp_homeomorph (Homeomorph.addRight (F x))) ?_,
    integral_add_right_eq_self g (F x)]
  · conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν b.addHaar, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul, ← hc]
    have hc0 : c ≠ 0 := by
      rw [hc]
      exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν b.addHaar).ne'
    push_cast
    field_simp
  · intro w hw
    have := hgs (tsupport_comp_subset_preimage g (continuous_id.add continuous_const) hw)
    simpa [mem_ball, dist_eq_norm] using this

/-- **The signed count of the preimages.**  Near a regular value `y` over a neighbourhood of
which `F : W → E` is proper, the integral of `g ∘ F` times the Jacobian is an integer, the same
for all `g`, times the integral of `g`. -/
theorem exists_int_setIntegral_comp_mul_det [SigmaCompactSpace M] {W : Set M} (hW : IsOpen W)
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E) ∞ F x) {C : Set E} {K : Set M} (hK : IsCompact K)
    (hKW : K ⊆ W) (hKC : ∀ x ∈ W, F x ∈ C → x ∈ K) {y : E} (hy : C ∈ 𝓝 y)
    (hreg : ∀ x ∈ W, F x = y → b.det (fun i => frameDeriv e i F x) ≠ 0) :
    ∃ V ∈ 𝓝 y, ∃ k : ℤ, ∀ g : E → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ V →
      ∫ x in W, g (F x) * b.det (fun i => frameDeriv e i F x) ∂frameVolume e =
        k * ∫ w, g w ∂b.addHaar := by
  classical
  have hFc : ContinuousOn F K := fun x hx => (hF x (hKW hx)).continuousAt.continuousWithinAt
  set P := K ∩ F ⁻¹' {y} with hP
  have hPc : IsCompact P := hK.of_isClosed_subset
    (hFc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  have hiso : ∀ x ∈ P, ∀ᶠ z in 𝓝 x, F z = F x → z = x := fun x hx =>
    eventually_eq_of_det_frameDeriv_ne_zero b
      (eventually_of_mem (hW.mem_nhds (hKW hx.1)) hF) (hreg x (hKW hx.1) hx.2)
  choose! N₀ hN₀ hN₀o hxN₀ using fun x hx => _root_.eventually_nhds_iff.1 (hiso x hx)
  have hPf : P.Finite := by
    refine hPc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx =>
      ⟨N₀ x, hN₀o x hx, Subset.antisymm (fun z hz => ?_)
        (singleton_subset_iff.2 ⟨hxN₀ x hx, hx⟩)⟩)
    exact hN₀ x hx z hz.1 (hz.2.2.trans hx.2.symm)
  obtain ⟨O, hO, hOd⟩ := hPf.t2_separation
  choose! S hSo hxS hSN r hr k hk using fun x hx =>
    exists_int_setIntegral_sheet (F := F) b he
      (((hN₀o x hx).inter (hO x).2).inter hW) ⟨⟨hxN₀ x hx, (hO x).1⟩, hKW hx.1⟩
      (fun z hz => hF z hz.2) (fun z hz => hN₀ x hx z hz.1.1)
  have hrest : IsCompact (F '' (K \ ⋃ x ∈ P, S x)) :=
    (hK.diff (isOpen_biUnion hSo)).image_of_continuousOn (hFc.mono sdiff_subset)
  have hgood : ∀ᶠ w in 𝓝 y, w ∉ F '' (K \ ⋃ x ∈ P, S x) ∧ (∀ x ∈ P, w ∈ ball y (r x)) ∧
      w ∈ C ∩ ball y 1 := by
    refine (hrest.isClosed.isOpen_compl.eventually_mem ?_).and
      (((eventually_all_finite hPf).2 fun x hx => ball_mem_nhds y (hr x hx)).and
        (inter_mem hy (ball_mem_nhds y one_pos)))
    rintro ⟨x, ⟨hxK, hxS'⟩, hxy⟩
    exact hxS' (mem_biUnion (show x ∈ P from ⟨hxK, hxy⟩) (hxS x ⟨hxK, hxy⟩))
  refine ⟨_, hgood, ∑ x ∈ hPf.toFinset, k x, fun g hg hgV => ?_⟩
  set G : M → ℝ := fun x => g (F x) * b.det (fun i => frameDeriv e i F x) with hG
  have hG0 : ∀ x ∈ W, x ∉ K → G x = 0 := fun x hx hxK => by
    simp only [hG]
    rw [image_eq_zero_of_notMem_tsupport fun h => hxK (hKC x hx (hgV h).2.2.1), zero_mul]
  have hGc : ContinuousOn G W :=
    (hg.continuous.comp_continuousOn fun x hx => (hF x hx).continuousAt.continuousWithinAt).mul
      (continuousOn_det_frameDeriv b he hW hF)
  have hind := Degree.continuous_indicator_of_eq_zero hW hK.isClosed hKW hGc hG0
  have := isLocallyFiniteMeasure_frameVolume he
  have hsupp : ∀ x, W.indicator G x ≠ 0 → x ∈ ⋃ z ∈ hPf.toFinset, S z := by
    intro x hx
    have hxW : x ∈ W := by
      by_contra h
      exact hx (indicator_of_notMem h G)
    rw [indicator_of_mem hxW] at hx
    by_contra h
    have hxK : x ∈ K := by
      by_contra hxK
      exact hx (hG0 x hxW hxK)
    refine (hgV (subset_tsupport g (left_ne_zero_of_mul hx))).1 ⟨x, ⟨hxK, ?_⟩, rfl⟩
    simpa using h
  have hint : Integrable (W.indicator G) (frameVolume e) :=
    hind.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => by
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW, hG0 x hxW hx]
      · exact indicator_of_notMem hxW G)
  rw [← integral_indicator hW.measurableSet,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ z ∈ hPf.toFinset, S z)
      (fun x hx => not_not.1 fun h => hx (hsupp x h)),
    integral_biUnion_finset _ (fun x hx => (hSo x (hPf.mem_toFinset.1 hx)).measurableSet)
      (fun x hx z hz hxz => ((hOd (hPf.mem_toFinset.1 hx) (hPf.mem_toFinset.1 hz) hxz).mono
        (fun w hw => (hSN x (hPf.mem_toFinset.1 hx) hw).1.2)
        (fun w hw => (hSN z (hPf.mem_toFinset.1 hz) hw).1.2)))
      (fun x _ => hint.integrableOn)]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := hPf.mem_toFinset.1 hx
  rw [setIntegral_congr_fun (hSo x hx').measurableSet
    (fun z hz => indicator_of_mem (hSN x hx' hz).2 G)]
  refine hk x hx' g hg fun w hw => ?_
  rw [show F x = y from hx'.2]
  exact (hgV hw).2.1 x hx'

end Manifold

end
