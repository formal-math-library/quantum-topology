/-
The functions and the volume of a metric under a diffeomorphism of bounded distortion between open
sets.
-/
import Canon.Lemmas.Riemannian.Coordinate.DensityComparison
import Canon.Lemmas.Riemannian.Cutoff.Gradient
import Canon.Lemmas.Riemannian.Entropy.Sobolev
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Global.Integral

/-!
# Comparable metrics on open sets

Let the partial homeomorphism `Φ` be smooth on its domain and let the pullback of `h` by it be at
least `c g`, or at most `c g`, there.

* `Riemannian.Global.gradInner_comp_le`: `|df|²_h ≤ |d(f ∘ Φ)|²_g / c` in the first case.
* `Riemannian.Global.smul_restrict_volumeMeasure_le`, `map_restrict_volumeMeasure_le`: the
  volumes compare with the factor `c^(n/2)`.
* `Riemannian.Global.mul_setIntegral_source_le`, `setIntegral_target_le`: so do the integrals of
  continuous nonnegative functions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian.Global

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph M N} {c : ℝ}

/-- The pullback of a metric by the derivative of a map, as a field of forms. -/
noncomputable def comapForm
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x)) (f : M → N) (x : M) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) f x
  let H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := h.inner (f x)
  H.bilinearComp A A

omit [IsManifold (𝓡 n) ∞ M] in
/-- A metric is nonnegative on every vector. -/
theorem inner_apply_self_nonneg (x : N) (v : TangentSpace (𝓡 n) x) : 0 ≤ h.inner x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h.pos x v hv).le

omit [IsManifold (𝓡 n) ∞ M] in
/-- The value of the pullback form. -/
theorem comapForm_apply (f : M → N) (x : M) (v w : TangentSpace (𝓡 n) x) :
    comapForm h f x v w =
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := rfl

/-- A lower bound of the pullback form bounds differentials on the target. -/
theorem gradInner_comp_le (hc : 0 < c) (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hle : ∀ x ∈ Φ.source, ∀ v, c * g.inner x v v ≤ comapForm h Φ x v v) {x : M}
    (hx : x ∈ Φ.source) {f : M → ℝ} {f' : N → ℝ} (hf' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f' (Φ x))
    (hf : f =ᶠ[𝓝 x] f' ∘ Φ) : gradInner h f' f' (Φ x) ≤ gradInner g f f x / c := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he_def
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x) with he'_def
  have hy : chartPt x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hl : e.symm (chartPt x) = x := e.left_inv (mem_chart_source _ x)
  set ψ := e' ∘ Φ ∘ e.symm with hψ
  have hψx : ψ (chartPt x) = chartPt (Φ x) := by
    simp only [hψ, Function.comp_apply, hl]
    rfl
  obtain ⟨hψs, hψp⟩ := pullsBackNear_chartMetric_comap (comapForm h Φ) h.inner (f := Φ)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (Φ x)) hy
    (by rw [hl]; exact mem_chart_source _ _) Φ.open_source (by rw [hl]; exact hx) hΦ
    fun z _ v w => rfl
  have hev : f ∘ e.symm =ᶠ[𝓝 (chartPt x)] (f' ∘ e'.symm) ∘ ψ := by
    have hP : ∀ᶠ z in 𝓝 (e.symm (chartPt x)), f z = f' (Φ z) ∧ Φ z ∈ e'.source := by
      rw [hl]
      exact hf.and ((Φ.continuousAt hx).preimage_mem_nhds
        (e'.open_source.mem_nhds (mem_chart_source _ _)))
    filter_upwards [(e.symm.continuousAt hy).eventually hP] with z hz
    simp only [hψ, Function.comp_apply]
    rw [hz.1, e'.left_inv hz.2]
  have hd : DifferentiableAt ℝ (f' ∘ e'.symm) (ψ (chartPt x)) := by
    rw [hψx]
    exact (contDiffAt_comp_symm (WithTop.coe_le_coe.2 le_top) (chart_mem_atlas _ (Φ x))
      (mem_chart_source _ (Φ x)) hf').differentiableAt one_ne_zero
  have hg := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hlow : ∀ v, c * chartG g x (chartPt x) v v ≤
      chartG h (Φ x) (chartPt (Φ x)) (fderiv ℝ ψ (chartPt x) v) (fderiv ℝ ψ (chartPt x) v) := by
    intro v
    rw [← hψx, chartG, chartG, ← hψp.self_of_nhds v v]
    exact hle _ (by rw [hl]; exact hx) _
  have hinj : Function.Injective (fderiv ℝ ψ (chartPt x)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h0 => ?_
    have h1 := hlow v
    rw [hv, map_zero] at h1
    exact (mul_pos hc (hg.pos _ hy v h0)).not_ge h1
  have hsurj : Function.Surjective (fderiv ℝ ψ (chartPt x)) :=
    LinearMap.surjective_of_injective
      (f := (fderiv ℝ ψ (chartPt x)).toLinearMap) hinj
  have hchain : fderiv ℝ (f ∘ e.symm) (chartPt x) =
      (fderiv ℝ (f' ∘ e'.symm) (ψ (chartPt x))).comp (fderiv ℝ ψ (chartPt x)) := by
    rw [hev.fderiv_eq, fderiv_comp _ hd (hψs.differentiableAt (by simp))]
  have hP := gradInner_self_nonneg g f x
  rw [gradInner, show gradInner g f f x / c = √(gradInner g f f x / c) ^ 2 from
    (Real.sq_sqrt (div_nonneg hP hc.le)).symm]
  refine Coord.gradInner_self_le_sq_of_abs_fderiv_le
    (isMetricOn_chartMetric h (chart_mem_atlas _ (Φ x)))
    (e'.map_source (mem_chart_source _ _)) fun w => ?_
  obtain ⟨v, rfl⟩ := hsurj w
  have h1 : fderiv ℝ (f' ∘ e'.symm) (chartPt (Φ x)) (fderiv ℝ ψ (chartPt x) v) =
      fderiv ℝ (f ∘ e.symm) (chartPt x) v := by
    rw [hchain, hψx]
    rfl
  have h2 := Coord.fderiv_sq_le_gradInner_mul hg hy (f ∘ e.symm) v
  show |fderiv ℝ (f' ∘ e'.symm) (chartPt (Φ x)) (fderiv ℝ ψ (chartPt x) v)| ≤
    √(gradInner g f f x / c) * √(chartG h (Φ x) (chartPt (Φ x)) (fderiv ℝ ψ (chartPt x) v)
      (fderiv ℝ ψ (chartPt x) v))
  rw [h1, ← Real.sqrt_mul (div_nonneg hP hc.le), ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (h2.trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (hlow v) hP

/-- If `P ≥ c g` then the density of `P` is at least `c^(n/2)` times that of `g`. -/
theorem ofReal_mul_gramDensity_le {G : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ}
    {U : Set (Coord.Space n)} {y : Coord.Space n}
    {P : Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} (hG : IsMetricOn G U) (hy : y ∈ U)
    (hP : ∀ v w, P v w = P w v) (hc : 0 ≤ c) (hle : ∀ v, c * G y v v ≤ P v v) :
    ENNReal.ofReal (√c ^ n) * gramDensity (G y) ≤ gramDensity P := by
  rw [gramDensity, gramDensity, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show √c ^ n = √(c ^ n) by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg c) n), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt hc],
    ← Real.sqrt_mul (pow_nonneg hc n)]
  exact Real.sqrt_le_sqrt (Coord.pow_mul_det_gram_le hG hy hP hc hle)

/-- If `0 ≤ P ≤ c g` then the density of `P` is at most `c^(n/2)` times that of `g`. -/
theorem gramDensity_le_ofReal_mul {G : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ}
    {U : Set (Coord.Space n)} {y : Coord.Space n}
    {P : Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} (hG : IsMetricOn G U) (hy : y ∈ U)
    (hP : ∀ v w, P v w = P w v) (hc : 0 ≤ c) (h0 : ∀ v, 0 ≤ P v v)
    (hle : ∀ v, P v v ≤ c * G y v v) :
    gramDensity P ≤ ENNReal.ofReal (√c ^ n) * gramDensity (G y) := by
  rw [gramDensity, gramDensity, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show √c ^ n = √(c ^ n) by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg c) n), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt hc],
    ← Real.sqrt_mul (pow_nonneg hc n)]
  exact Real.sqrt_le_sqrt (Coord.det_le_pow_mul_det_gram hG hy hP h0 hle)

omit [IsManifold (𝓡 n) ∞ N] [IsManifold (𝓡 n) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace M] in
/-- Measures compare if they compare inside each set of a finite measurable cover. -/
theorem measure_le_of_cover [MeasurableSpace M] {μ ν : Measure M} {ι : Type*} [Fintype ι]
    {s : ι → Set M} (hs : ∀ i, MeasurableSet (s i)) (hcover : ⋃ i, s i = univ)
    (hle : ∀ i A, MeasurableSet A → A ⊆ s i → μ A ≤ ν A) : μ ≤ ν := by
  classical
  have key : ∀ t : Finset ι, ∀ A, MeasurableSet A → A ⊆ ⋃ i ∈ t, s i → μ A ≤ ν A := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro A _ hA
      rw [show A = ∅ by simpa [subset_empty_iff] using hA]
      simp
    | @insert a t _ ih =>
      intro A hA hsub
      rw [← measure_inter_add_sdiff A (hs a), ← measure_inter_add_sdiff (μ := ν) A (hs a)]
      refine add_le_add (hle a _ (hA.inter (hs a)) inter_subset_right)
        (ih _ (hA.diff (hs a)) fun x hx => ?_)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub hx.1)
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact absurd hxi hx.2
      · exact mem_iUnion₂.2 ⟨i, hi, hxi⟩
  exact Measure.le_iff.2 fun A hA => key Finset.univ A hA (by simp [hcover])

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- The volume of the image of a small Borel set is the integral of the pullback density. -/
theorem volumeMeasure_image_eq_lintegral (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) N) {B : Set M} (hB : MeasurableSet B)
    (hBe : B ⊆ e.source) (hBΦ : B ⊆ Φ.source) (hBe' : MapsTo Φ B e'.source)
    (hΦB : MeasurableSet (Φ '' B)) :
    Riemannian.volumeMeasure h (Φ '' B) =
      ∫⁻ y in e '' B, gramDensity (chartMetric (comapForm h Φ) e y) := by
  set W := e.target ∩ e.symm ⁻¹' Φ.source
  have hW : IsOpen W := e.isOpen_inter_preimage_symm Φ.open_source
  have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
  have hP : MeasurableSet (e '' B) := by
    rw [e.image_eq_target_inter_inv_preimage hBe, inter_comm]
    exact measurableSet_symm_preimage_inter_target hB e
  have hPW : e '' B ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨e.map_source (hBe hx), show e.symm (e x) ∈ Φ.source by
      rw [e.left_inv (hBe hx)]; exact hBΦ hx⟩
  have hG : ∀ y ∈ W, ∀ a b, h.inner ((Φ ∘ e.symm) y) (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ e.symm) y a)
      (mfderiv (𝓡 n) (𝓡 n) (Φ ∘ e.symm) y b) = chartMetric (comapForm h Φ) e y a b :=
    fun y hy a b => by
      rw [mfderiv_comp y
        ((hΦ.contMDiffAt (Φ.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp))
        ((hsymm.contMDiffAt (e.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp))]
      rfl
  obtain ⟨-, hint⟩ := lintegral_gramDensity_eq_of_subset (g := h) hW
    (hΦ.comp (hsymm.mono inter_subset_left) fun y hy => hy.2) hG he' hP hPW
    (Φ.injOn.comp (e.symm.injOn.mono (hPW.trans inter_subset_left)) fun y hy => (hPW hy).2)
    (by
      rintro _ ⟨x, hx, rfl⟩
      show Φ (e.symm (e x)) ∈ e'.source
      rw [e.left_inv (hBe hx)]
      exact hBe' hx)
  have himg : e' '' (Φ '' B) = (e' ∘ (Φ ∘ e.symm)) '' (e '' B) := by
    rw [image_comp, image_comp]
    congr 2
    exact (e.toPartialEquiv.symm_image_image_of_subset_source hBe).symm
  rw [volumeMeasure_apply_of_subset_source he' hΦB (by
    rintro _ ⟨x, hx, rfl⟩
    exact hBe' hx), himg, ← hint]

variable [CompactSpace M] [CompactSpace N]

/-- A bound of the transported volume measure reduces to small pieces. -/
theorem map_restrict_volumeMeasure_comparison
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → Set M), (∀ i, MeasurableSet (s i)) ∧
      (⋃ i, s i) = univ ∧ ∀ i A, MeasurableSet A → A ⊆ s i →
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∃ P : Set (EuclideanSpace ℝ (Fin n)),
          MeasurableSet P ∧ P ⊆ e.target ∩ e.symm ⁻¹' Φ.source ∧
          ((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm A =
            ∫⁻ y in P, gramDensity (chartMetric (comapForm h Φ) e y) ∧
          (Riemannian.volumeMeasure g).restrict Φ.source A =
            ∫⁻ y in P, gramDensity (chartMetric g.inner e y) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : M => (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    (fun c => (chartAt _ c).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  obtain ⟨t', ht'⟩ := isCompact_univ.elim_finite_subcover
    (fun c : N => (chartAt (EuclideanSpace ℝ (Fin n)) c).source)
    (fun c => (chartAt _ c).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  set k := Fintype.equivFin (t × t')
  set s : Fin (Fintype.card (t × t')) → Set M := fun i =>
    (chartAt (EuclideanSpace ℝ (Fin n)) ((k.symm i).1 : M)).source ∩ (Φ.sourceᶜ ∪
      (Φ.source ∩ Φ ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) ((k.symm i).2 : N)).source))
    with hs
  refine ⟨_, inferInstance, s, fun i => (chartAt _ _).open_source.measurableSet.inter
    (Φ.open_source.measurableSet.compl.union
      (Φ.isOpen_inter_preimage (chartAt _ _).open_source).measurableSet),
    eq_univ_of_forall fun x => mem_iUnion.2 ?_, fun i A hA hAs => ?_⟩
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨c', hc', hxc'⟩ := mem_iUnion₂.1 (ht' (mem_univ (Φ x)))
    refine ⟨k (⟨c, hc⟩, ⟨c', hc'⟩), ?_⟩
    simp only [hs, Equiv.symm_apply_apply, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
    exact ⟨hxc, (em (x ∈ Φ.source)).symm.imp id fun hx => ⟨hx, hxc'⟩⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) ((k.symm i).1 : M)
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) ((k.symm i).2 : N)
  set B := A ∩ Φ.source
  have hBe : B ⊆ e.source := fun x hx => (hAs hx.1).1
  have hBe' : MapsTo Φ B e'.source := fun x hx =>
    ((hAs hx.1).2.resolve_left (not_not.2 hx.2)).2
  have hB : MeasurableSet B := hA.inter Φ.open_source.measurableSet
  have himg : Φ '' B = Φ.symm ⁻¹' A ∩ Φ.target := by
    rw [Φ.image_eq_target_inter_inv_preimage inter_subset_right, inter_comm]
    ext y
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Φ.map_target h.2⟩, h.2⟩⟩
  have hΦB : MeasurableSet (Φ '' B) := by
    rw [himg]
    have hr : Measurable (Φ.target.domRestrict Φ.symm) :=
      Φ.continuousOn_symm.domRestrict.measurable
    have := Φ.open_target.measurableSet.subtype_image (hr hA)
    convert! this using 1
    ext y
    simp [and_comm]
  refine ⟨e, chart_mem_atlas _ _, e '' B, ?_, ?_, ?_, ?_⟩
  · rw [e.image_eq_target_inter_inv_preimage hBe, inter_comm]
    exact measurableSet_symm_preimage_inter_target hB e
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨e.map_source (hBe hx), show e.symm (e x) ∈ Φ.source by
      rw [e.left_inv (hBe hx)]; exact hx.2⟩
  · rw [Measure.map_apply_of_aemeasurable
      (Φ.continuousOn_symm.aemeasurable Φ.open_target.measurableSet) hA,
      Measure.restrict_apply' Φ.open_target.measurableSet, ← himg]
    exact volumeMeasure_image_eq_lintegral hΦ (chart_mem_atlas _ _) (chart_mem_atlas _ _) hB hBe
      inter_subset_right hBe' hΦB
  · rw [Measure.restrict_apply hA,
      volumeMeasure_apply_of_subset_source (chart_mem_atlas _ _) hB hBe]
    simp only [chartVolumeDensity_eq]
    rfl

/-- A lower bound of the pullback form bounds the transported volume measure from below. -/
theorem smul_restrict_volumeMeasure_le (hc : 0 ≤ c) (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hle : ∀ x ∈ Φ.source, ∀ v, c * g.inner x v v ≤ comapForm h Φ x v v) :
    ENNReal.ofReal (√c ^ n) • (Riemannian.volumeMeasure g).restrict Φ.source ≤
      ((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm := by
  obtain ⟨ι, _, s, hs, hcover, hloc⟩ :=
    map_restrict_volumeMeasure_comparison (g := g) (h := h) hΦ
  refine measure_le_of_cover hs hcover fun i A hA hAs => ?_
  obtain ⟨e, he, P, hP, hPW, h1, h2⟩ := hloc i A hA hAs
  rw [Measure.smul_apply, smul_eq_mul, h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hP fun y hy => ?_
  refine ofReal_mul_gramDensity_le (c := c) (G := chartMetric g.inner e)
    (P := chartMetric (comapForm h Φ) e y) (isMetricOn_chartMetric g he) (hPW hy).1
    (fun v w => ?_) hc fun v => ?_
  · exact h.symm (Φ (e.symm y)) _ _
  · exact hle (e.symm y) (hPW hy).2 (mfderiv (𝓡 n) (𝓡 n) e.symm y v)

/-- An upper bound of the pullback form bounds the transported volume measure from above. -/
theorem map_restrict_volumeMeasure_le (hc : 0 ≤ c) (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hle : ∀ x ∈ Φ.source, ∀ v, comapForm h Φ x v v ≤ c * g.inner x v v) :
    ((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm ≤
      ENNReal.ofReal (√c ^ n) • (Riemannian.volumeMeasure g).restrict Φ.source := by
  obtain ⟨ι, _, s, hs, hcover, hloc⟩ :=
    map_restrict_volumeMeasure_comparison (g := g) (h := h) hΦ
  refine measure_le_of_cover hs hcover fun i A hA hAs => ?_
  obtain ⟨e, he, P, hP, hPW, h1, h2⟩ := hloc i A hA hAs
  rw [Measure.smul_apply, smul_eq_mul, h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hP fun y hy => ?_
  refine gramDensity_le_ofReal_mul (c := c) (G := chartMetric g.inner e)
    (P := chartMetric (comapForm h Φ) e y) (isMetricOn_chartMetric g he) (hPW hy).1
    (fun v w => ?_) hc (fun v => ?_) fun v => ?_
  · exact h.symm (Φ (e.symm y)) _ _
  · exact inner_apply_self_nonneg (Φ (e.symm y))
      (mfderiv (𝓡 n) (𝓡 n) Φ (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v))
  · exact hle (e.symm y) (hPW hy).2 (mfderiv (𝓡 n) (𝓡 n) e.symm y v)

variable [T2Space M] [T2Space N]

omit [T2Space M] in
/-- A lower bound of the pullback form bounds transported integrals from below. -/
theorem mul_setIntegral_source_le (hc : 0 ≤ c) (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hle : ∀ x ∈ Φ.source, ∀ v, c * g.inner x v v ≤ comapForm h Φ x v v) {F : M → ℝ}
    (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x) :
    √c ^ n * ∫ x in Φ.source, F x ∂(Riemannian.volumeMeasure g) ≤
      ∫ y in Φ.target, F (Φ.symm y) ∂(Riemannian.volumeMeasure h) := by
  have : IsFiniteMeasure (Riemannian.volumeMeasure h) := isFiniteMeasure_volumeMeasure h
  have hν : Integrable F (((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace F)
  rw [← integral_map (Φ.continuousOn_symm.aemeasurable Φ.open_target.measurableSet)
      hF.aestronglyMeasurable]
  refine le_trans (le_of_eq ?_) (integral_mono_measure (smul_restrict_volumeMeasure_le hc hΦ hle)
    (Eventually.of_forall h0) hν)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

omit [T2Space N] in
/-- An upper bound of the pullback form bounds transported integrals from above. -/
theorem setIntegral_target_le (hc : 0 ≤ c) (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hle : ∀ x ∈ Φ.source, ∀ v, comapForm h Φ x v v ≤ c * g.inner x v v) {F : M → ℝ}
    (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x) :
    ∫ y in Φ.target, F (Φ.symm y) ∂(Riemannian.volumeMeasure h) ≤
      √c ^ n * ∫ x in Φ.source, F x ∂(Riemannian.volumeMeasure g) := by
  have hI : Integrable F ((Riemannian.volumeMeasure g).restrict Φ.source) :=
    (integrable_of_continuous g hF).restrict
  rw [← integral_map (Φ.continuousOn_symm.aemeasurable Φ.open_target.measurableSet)
      hF.aestronglyMeasurable]
  refine (integral_mono_measure (map_restrict_volumeMeasure_le hc hΦ hle)
    (Eventually.of_forall h0) (hI.smul_measure ENNReal.ofReal_ne_top)).trans (le_of_eq ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end Riemannian.Global
