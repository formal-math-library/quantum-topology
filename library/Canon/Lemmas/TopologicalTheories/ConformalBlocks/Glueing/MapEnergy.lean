/-
The energy of a form carried along the collapse of a glueing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearExact
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy
import Canon.Lemmas.Bordism.GlueingComparison

/-!
# Energy along the collapse

A map of compact Riemann surfaces which is complex differentiable at the points of a compact set
and maps it one to one onto its image changes variables in the integrals of densities supported
there.  So a real closed form supported away from the two points of a glueing keeps its energy
under the collapse, when the collapse is holomorphic over the support.

## Main results

* `FarTopology.ConformalBlocks.integralForm_eq_of_bijOn`: the change of variables.
* `FarTopology.ConformalBlocks.formEnergy_eq_of_collapse`: energy along the collapse.
-/

open Set Filter AlgebraicTopology BordismB MeasureTheory StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

section Integral

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]

omit [RiemannSurface X] [CompactSpace X] [RiemannSurface Y] [CompactSpace Y] in
/-- The term of a partition of unity in the integral of a density supported in a compact set
splits by a partition pulled back along a map continuous on the set. -/
theorem setIntegral_cutoff_eq_sum (C : Cutoffs X) (C' : Cutoffs Y) {g : X → Y} {K : Set X}
    (hK : IsCompact K) (hg : ContinuousOn g K) {D : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D)
    (hD0 : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ K → D e z = 0) (j : Fin C.num) :
    ∫ z in (C.chart j).1.target, C.fn j ((C.chart j).1.symm z) * D (C.chart j) z =
      ∑ i, ∫ z in (C.chart j).1 '' (tsupport (C.fn j) ∩ K ∩ g ⁻¹' tsupport (C'.fn i)),
        C.fn j ((C.chart j).1.symm z) * C'.fn i (g ((C.chart j).1.symm z)) * D (C.chart j) z := by
  set e := C.chart j
  have hse : tsupport (C.fn j) ∩ K ⊆ e.1.source := fun x hx => C.tsupport_subset j hx.1
  have hAc : IsCompact (tsupport (C.fn j) ∩ K) :=
    hK.inter_left (isClosed_tsupport _)
  set Z := e.1 '' (tsupport (C.fn j) ∩ K)
  have hZ : IsCompact Z := hAc.image_of_continuousOn (e.1.continuousOn.mono hse)
  have hZt : Z ⊆ e.1.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.1.map_source (hse hx)
  have hmaps : MapsTo e.1.symm Z (tsupport (C.fn j) ∩ K) := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [e.1.left_inv (hse hx)]
  have hint : ∀ i, IntegrableOn
      (fun z => C.fn j (e.1.symm z) * C'.fn i (g (e.1.symm z)) * D e z) Z := fun i =>
    ((hD e e).1.integrableOn_compact_subset hZt hZ).continuousOn_mul
      (((C.smooth j).continuous.comp_continuousOn (e.1.continuousOn_symm.mono hZt)).mul
        ((C'.smooth i).continuous.comp_continuousOn
          (hg.comp (e.1.continuousOn_symm.mono hZt) fun z hz => (hmaps hz).2))) hZ
  calc ∫ z in e.1.target, C.fn j (e.1.symm z) * D e z
      = ∫ z in Z, C.fn j (e.1.symm z) * D e z := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.1.open_target.measurableSet hZt
          fun z hz => ?_
        by_cases h : e.1.symm z ∈ tsupport (C.fn j)
        · rw [hD0 e z hz.1 fun h' => hz.2 ⟨_, ⟨h, h'⟩, e.1.right_inv hz.1⟩, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
    _ = ∫ z in Z, ∑ i, C.fn j (e.1.symm z) * C'.fn i (g (e.1.symm z)) * D e z := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, C'.sum_eq_one, mul_one]
    _ = ∑ i, ∫ z in Z, C.fn j (e.1.symm z) * C'.fn i (g (e.1.symm z)) * D e z :=
        integral_finsetSum _ fun i _ => hint i
    _ = _ := Finset.sum_congr rfl fun i _ => by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hZ.isClosed.measurableSet
          (image_mono inter_subset_left) fun z hz => ?_
        by_cases h : g (e.1.symm z) ∈ tsupport (C'.fn i)
        · exact absurd ⟨_, ⟨hmaps hz.1, h⟩, e.1.right_inv (hZt hz.1)⟩ hz.2
        · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_mul]

/-- **Change of variables for densities.**  A map complex differentiable at the points of a
compact set and one to one from it onto a set carrying the support of a density preserves the
integral of the density. -/
theorem integralForm_eq_of_bijOn {f : Y → X} {s : Set Y} {K : Set X} (hs : IsCompact s)
    (hbij : BijOn f s K) (hd : ∀ y ∈ s, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    {D : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D)
    (hD0 : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ K → D e z = 0)
    {D' : atlas ℂ Y → ℂ → ℂ} (hD' : IsDensity D')
    (hD'0 : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∉ s → D' e z = 0)
    (hpull : ∀ (e : atlas ℂ X) (e' : atlas ℂ Y), ∀ z ∈ e'.1.target, e'.1.symm z ∈ s →
      f (e'.1.symm z) ∈ e.1.source →
      D' e' z = D e (e.1 (f (e'.1.symm z))) *
        Complex.normSq (deriv (fun w => e.1 (f (e'.1.symm w))) z)) :
    integralForm D' = integralForm D := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C : Cutoffs Y, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  have hfc : ContinuousOn f s := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hK : IsCompact K := hbij.image_eq ▸ hs.image_of_continuousOn hfc
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hK0 : K = ∅ := by
      rw [← hbij.image_eq, eq_empty_of_isEmpty s, image_empty]
    subst hK0
    simp only [hC, hC', Cutoffs.integral]
    refine Eq.trans (Finset.sum_eq_zero fun j _ => setIntegral_eq_zero_of_forall_eq_zero
      fun z _ => hY.elim ((C'.chart j).1.symm z))
      (Finset.sum_eq_zero fun j _ => setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_).symm
    rw [hD0 _ z hz (notMem_empty _), mul_zero]
  set σ := Function.invFunOn f s
  have hσ : ∀ y ∈ s, σ (f y) = y := hbij.injOn.leftInvOn_invFunOn
  have hσc : ContinuousOn σ K := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (t ∩ s),
      ((hs.inter_left ht).image_of_continuousOn (hfc.mono inter_subset_right)).isClosed, ?_⟩
    ext x
    refine ⟨fun ⟨hx, hxK⟩ => ?_, fun ⟨hx, hxK⟩ => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hbij.surjOn hxK
      exact ⟨⟨y, ⟨hσ y hy ▸ hx, hy⟩, rfl⟩, hxK⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨?_, hxK⟩
      rw [mem_preimage, hσ y hy.2]
      exact hy.1
  rw [hC, hC', Cutoffs.integral, Cutoffs.integral,
    Finset.sum_congr rfl fun j _ => setIntegral_cutoff_eq_sum C C' hK hσc hD hD0 j,
    Finset.sum_congr rfl fun i _ => setIntegral_cutoff_eq_sum C' C hs hfc hD' hD'0 i,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  set e := C.chart j
  set e' := C'.chart i
  set A := tsupport (C'.fn i) ∩ s ∩ f ⁻¹' tsupport (C.fn j) with hA
  set T : ℂ → ℂ := fun w => e.1 (f (e'.1.symm w))
  have hAe' : A ⊆ e'.1.source := fun y hy => C'.tsupport_subset i hy.1.1
  have hAe : ∀ y ∈ A, f y ∈ e.1.source := fun y hy => C.tsupport_subset j hy.2
  have himage : T '' (e'.1 '' A) =
      e.1 '' (tsupport (C.fn j) ∩ K ∩ σ ⁻¹' tsupport (C'.fn i)) := by
    rw [← image_comp]
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨f y, ⟨⟨hy.2, hbij.mapsTo hy.1.2⟩, ?_⟩, by simp [T, e'.1.left_inv (hAe' hy)]⟩
      rw [mem_preimage, hσ y hy.1.2]
      exact hy.1.1
    · rintro ⟨x, ⟨⟨hx, hxK⟩, hxσ⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hbij.surjOn hxK
      have hyA : y ∈ A := ⟨⟨hσ y hy ▸ hxσ, hy⟩, hx⟩
      exact ⟨y, hyA, by simp [T, e'.1.left_inv (hAe' hyA)]⟩
  have hAc : IsCompact A := by
    have hts : IsCompact (tsupport (C'.fn i) ∩ s) := hs.inter_left (isClosed_tsupport _)
    exact hts.of_isClosed_subset ((hfc.mono inter_subset_right).preimage_isClosed_of_isClosed
      hts.isClosed (isClosed_tsupport _)) inter_subset_left
  have hder : ∀ z ∈ e'.1 '' A, DifferentiableAt ℂ T z := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e'.1.symm (e'.1 y) :=
      mdifferentiableAt_atlas_symm e'.2 (e'.1.map_source (hAe' hy))
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (e'.1.symm (e'.1 y)) := by
      rw [e'.1.left_inv (hAe' hy)]
      exact hd y hy.1.2
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.1 ((f ∘ e'.1.symm) (e'.1 y)) := by
      rw [Function.comp_apply, e'.1.left_inv (hAe' hy)]
      exact mdifferentiableAt_atlas e.2 (hAe y hy)
    exact mdifferentiableAt_iff_differentiableAt.1 (h3.comp (e'.1 y) (h2.comp (e'.1 y) h1))
  rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume
    ((hAc.image_of_continuousOn (e'.1.continuousOn.mono hAe')).isClosed.measurableSet)
    (fun z hz => ((hder z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) ?_]
  · refine setIntegral_congr_fun
      (hAc.image_of_continuousOn (e'.1.continuousOn.mono hAe')).isClosed.measurableSet
      fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := hz
    have hl := e'.1.left_inv (hAe' hy)
    simp only [T, det_fderiv, (wirtinger_of_differentiableAt (hder _ (mem_image_of_mem _ hy))).1,
      (wirtinger_of_differentiableAt (hder _ (mem_image_of_mem _ hy))).2, map_zero, sub_zero,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul, hl, e.1.left_inv (hAe y hy),
      hσ y hy.1.2]
    rw [hpull e e' _ (e'.1.map_source (hAe' hy)) (hl.symm ▸ hy.1.2) (hl.symm ▸ hAe y hy), hl]
    ring
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    simp only [T, e'.1.left_inv (hAe' hy), e'.1.left_inv (hAe' hy')] at h
    rw [hbij.injOn hy.1.2 hy'.1.2 (e.1.injOn (hAe y hy) (hAe y' hy') h)]

end Integral

section Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X]

omit [RiemannSurface X] in
/-- Two coefficients of one real covector in a chart are equal. -/
theorem HasRegularCharts.eq_of_re_mul_eq (hC : HasRegularCharts X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X) {y : X} (hy : y ∈ e.source) {a b : ℂ}
    (h : ∀ v, (a * coordinateDifferential e y v).re = (b * coordinateDifferential e y v).re) :
    a = b := by
  obtain ⟨v, hv⟩ := (hC e he y hy).2 1
  obtain ⟨w, hw⟩ := (hC e he y hy).2 Complex.I
  have h1 := h v
  have h2 := h w
  rw [hv] at h1
  rw [hw] at h2
  exact Complex.ext (by simpa using h1) (by simpa using h2)

end Chart

section Collapse

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- The preimage under the collapse of a compact set which avoids the two points is compact. -/
theorem isCompact_preimage_collapse (G : S.Glueing p q g S') {K : Set S.surface.carrier}
    (hK : IsCompact K) (hpK : (p : S.surface.carrier) ∉ K) (hqK : (q : S.surface.carrier) ∉ K) :
    IsCompact (G.collapse ⁻¹' K) := by
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier)
  have hpre : n ⁻¹' (n '' K) = K := by
    refine subset_antisymm (fun x ⟨y, hy, he⟩ => ?_) (subset_preimage_image _ _)
    rcases (pinchMap_eq_iff _ _ y x).1 he with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hy, absurd hy hpK, absurd hy hqK]
  have hquot : Topology.IsQuotientMap n := isQuotientMap_quotient_mk'
  have hcl : IsClosed (n '' K) := by
    rw [← hquot.isClosed_preimage, hpre]
    exact hK.isClosed
  refine (show IsClosed (G.collapse ⁻¹' K) from ?_).isCompact
  rw [← hpre]
  exact hcl.preimage G.continuous_pinch

/-- Energy is carried along the collapse where it is holomorphic. -/
theorem formEnergy_eq_of_collapse (G : S.Glueing p q g S') (C : ComplexStructure S.surface)
    (C' : ComplexStructure S'.surface) {K : Set S.surface.carrier} (hK : IsCompact K)
    (hpK : (p : S.surface.carrier) ∉ K) (hqK : (q : S.surface.carrier) ∉ K)
    (hol : ∀ y, G.collapse y ∈ K →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) (M' := C.Curve) G.collapse y)
    {η : CovectorField S.surface.carrier} (hsupp : ∀ x ∉ K, η x = 0)
    {η' : CovectorField S'.surface.carrier}
    (hη' : ∀ y ∉ range G.seam, η' y = (η (G.collapse y)).comp (mfderiv (𝓡 2) (𝓡 2) G.collapse y))
    (hseam : ∀ y ∈ range G.seam, η' y = 0)
    {a : atlas ℂ C.Curve → ℂ → ℂ} (ha : a ∈ realClosedForms C.Curve)
    (haη : ∀ e : atlas ℂ C.Curve, ∀ x : S.surface.carrier, x ∈ e.1.source → ∀ v,
      η x v = (2 * (a e (e.1 x) *
        coordinateDifferential (X := S.surface.carrier) e.1 x v).re : ℝ))
    {a' : atlas ℂ C'.Curve → ℂ → ℂ} (ha' : a' ∈ realClosedForms C'.Curve)
    (haη' : ∀ e : atlas ℂ C'.Curve, ∀ y : S'.surface.carrier, y ∈ e.1.source → ∀ v,
      η' y v = (2 * (a' e (e.1 y) *
        coordinateDifferential (X := S'.surface.carrier) e.1 y v).re : ℝ)) :
    formEnergy a' = formEnergy a := by
  set c := G.collapse
  have hdens : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
      {b : atlas ℂ Z → ℂ → ℂ}, b ∈ realClosedForms Z →
      IsDensity fun e z => (Complex.normSq (b e z) : ℂ) := fun hb => by
    simpa only [Complex.normSq_conj] using isDensity_normSq_of_mem (conj_mem_zeroOneForms hb)
  have hns : ∀ y, c y ∈ K → y ∉ range G.seam := fun y hy hs => by
    rw [show c y = _ from (G.mem_range_seam_iff y).1 hs] at hy
    exact hpK hy
  have hzero : ∀ (e : atlas ℂ C'.Curve) (y : S'.surface.carrier), y ∈ e.1.source → c y ∉ K →
      a' e (e.1 y) = 0 := fun e y hy hyK => by
    let := C'.chartedSpace
    have := C'.isRiemannSurface
    have h0 : η' y = 0 := by
      by_cases hys : y ∈ range G.seam
      · exact hseam y hys
      · rw [hη' y hys, hsupp _ hyK]
        rfl
    refine C'.hasRegularCharts.eq_of_re_mul_eq e.2 hy fun v => ?_
    have h := haη' e y hy v
    rw [h0, zero_apply] at h
    have h2 := Complex.ofReal_eq_zero.1 h.symm
    rw [zero_mul, Complex.zero_re]
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hsc : IsCompact (X := C'.Curve) (c ⁻¹' K) := isCompact_preimage_collapse G hK hpK hqK
  refine congrArg Complex.re (integralForm_eq_of_bijOn (X := C.Curve) (Y := C'.Curve) (f := c)
    (s := c ⁻¹' K) hsc ⟨fun _ h => h, fun y hy y' hy' h =>
      G.bijOn_collapse.injOn (hns y hy) (hns y' hy') h, fun x hx => ?_⟩ hol (hdens ha) ?_
    (hdens ha') ?_ ?_)
  · obtain ⟨y, -, rfl⟩ := G.bijOn_collapse.surjOn (a := x) fun h => by
      rcases h with rfl | h
      exacts [hpK hx, hqK (mem_singleton_iff.1 h ▸ hx)]
    exact ⟨y, hx, rfl⟩
  · intro e z hz hzK
    have : a e z = 0 := by
      let := C.chartedSpace
      have := C.isRiemannSurface
      refine C.hasRegularCharts.eq_of_re_mul_eq e.2 (e.1.map_target hz) fun v => ?_
      have h := haη e _ (e.1.map_target hz) v
      rw [hsupp _ hzK, e.1.right_inv hz, zero_apply] at h
      have h2 := Complex.ofReal_eq_zero.1 h.symm
      rw [zero_mul, Complex.zero_re]
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    simp [this]
  · intro e z hz hzK
    have := hzero e _ (e.1.map_target hz) hzK
    rw [e.1.right_inv hz] at this
    simp [this]
  · intro e e' z hz hzK hze
    set T : ℂ → ℂ := fun w => e.1 (c (e'.1.symm w))
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := C'.Curve) e'.1.symm z :=
      mdifferentiableAt_atlas_symm e'.2 hz
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) e.1 (c (e'.1.symm z)) :=
      mdifferentiableAt_atlas e.2 hze
    have hT : DifferentiableAt ℂ T z :=
      mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (M' := C.Curve)
        (g := (e.1 : C.Curve → ℂ)) z h2 (MDifferentiableAt.comp (M' := C'.Curve) (M'' := C.Curve)
          z (hol _ hzK) h1))
    let := C.chartedSpace
    have := C.isRiemannSurface
    let := C'.chartedSpace
    have := C'.isRiemannSurface
    set y : S'.surface.carrier := e'.1.symm z
    have hy : y ∈ e'.1.source := e'.1.map_target hz
    have hyz : e'.1 y = z := e'.1.right_inv hz
    have hTd : DifferentiableAt ℝ (((fun u => e.1 (c u)) : S'.surface.carrier → ℂ) ∘ e'.1.symm)
        (e'.1 y) := hyz ▸ hT.restrictScalars ℝ
    have hkey : a' e' z = a e (e.1 (c y)) * deriv T z := by
      refine C'.hasRegularCharts.eq_of_re_mul_eq e'.2 hy fun v => ?_
      have hw := mfderiv_eq_wirtinger C'.hasRegularCharts
        (IsManifold.subset_maximalAtlas e'.2) hy hTd v
      replace hw : coordinateDifferential (X := S'.surface.carrier) (fun u => e.1 (c u)) y v =
          deriv T z * coordinateDifferential (X := S'.surface.carrier) e'.1 y v := hw.trans <| by
        show wirtinger T (e'.1 y) * _ + wirtingerBar T (e'.1 y) * _ = _
        rw [hyz, (wirtinger_of_differentiableAt hT).1, (wirtinger_of_differentiableAt hT).2,
          zero_mul, add_zero]
        rfl
      have hcomp := mfderiv_comp_apply y (g := (e.1 : S.surface.carrier → ℂ)) (f := c)
        (C.hasRegularCharts _ e.2 _ hze).1
        ((G.contMDiffAt_collapse (hns y hzK)).mdifferentiableAt (by simp)) v
      have h := (haη' e' y hy v).symm.trans ((congrArg (fun L => L v) (hη' y (hns y hzK))).trans
        (haη e (c y) hze (mfderiv (𝓡 2) (𝓡 2) c y v)))
      rw [hyz] at h
      have h2 := Complex.ofReal_inj.1 h
      rw [show coordinateDifferential (X := S.surface.carrier) e.1 (c y)
          (mfderiv (𝓡 2) (𝓡 2) c y v) = deriv T z *
          coordinateDifferential (X := S'.surface.carrier) e'.1 y v from
        hcomp.symm.trans hw, ← mul_assoc] at h2
      exact mul_left_cancel₀ two_ne_zero h2
    simp only [hkey, Complex.normSq_mul, Complex.ofReal_mul]

end Collapse

end FarTopology.ConformalBlocks

end
