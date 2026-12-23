/-
The change in time of the integral of the slices of a form on a cylinder.
-/
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stokes' theorem on a cylinder over a closed manifold

For a form `σ` on `M × ℝ` whose slices have top degree, the integrals of the slices at two times
differ by the integral over the time between them of the integrals over `M` of `dσ` with the time
direction inserted.

## Main definitions and results

* `Manifold.cylinderInsertion`: a form on the cylinder at one time with the time direction
  inserted.
* `Manifold.intervalIntegral_integral_eq_sub`: the fundamental theorem of calculus under the
  integral over a compact manifold.
* `Manifold.intervalIntegral_integral_extDeriv_cylinder`: Stokes' theorem on the cylinder.
-/

open Set Filter MeasureTheory Module Function
open scoped Manifold ContDiff Topology Interval

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A form on the cylinder at the time `t`, the time direction inserted. -/
def cylinderInsertion {q : ℕ}
    (σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ) (t : ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin q]→L[ℝ] ℝ from
    timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from σ (x, t))

variable [I.Boundaryless] {q : ℕ}
  {σ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The inserted form in a chart is the inserted form of the reading in the product chart. -/
theorem formInChartB_cylinderInsertion (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (t : ℝ) :
    formInChartB I x₀ (cylinderInsertion σ t) z =
      timeInsertion E q (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ (z, t)) := by
  ext v
  rw [timeInsertion_apply, formInChartB_cylinder σ x₀ hz 0 t]
  refine congrArg (σ ((extChartAt I x₀).symm z, t)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    rw [map_zero]
  · simp only [Fin.cons_succ]
    rfl

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The reading of a smooth form on the cylinder in a product chart. -/
theorem IsSmoothForm.contDiffOn_cylinder (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (x₀ : M) :
    ContDiffOn ℝ ∞ (formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ)
      ((extChartAt I x₀).target ×ˢ univ) := by
  have h := hσ (x₀, (0 : ℝ))
  rwa [extChartAt_cylinder_target] at h

omit [FiniteDimensional ℝ E] in
/-- The inserted form is smooth. -/
theorem IsSmoothForm.cylinderInsertion (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (t : ℝ) :
    IsSmoothForm I (Manifold.cylinderInsertion σ t) := fun x₀ =>
  ((timeInsertion E q).contDiff.comp_contDiffOn ((hσ.contDiffOn_cylinder x₀).comp
    (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun _ hz => ⟨hz, mem_univ _⟩)).congr
      fun _ hz => formInChartB_cylinderInsertion x₀ hz t

omit [FiniteDimensional ℝ E] in
/-- The derivative in time of a slice is the inserted differential plus the differential of the
inserted form. -/
theorem hasDerivAt_slice (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) (t : ℝ) (v : Fin (q + 1) → E) :
    HasDerivAt (fun s => formInChartB I x₀ (pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ) z v)
      (formInChartB I x₀ (Manifold.cylinderInsertion (extDeriv (I.prod 𝓘(ℝ)) σ) t) z v +
        formInChartB I x₀ (extDeriv I (Manifold.cylinderInsertion σ t)) z v) t := by
  set w : E × ℝ → (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ := formInChartB (I.prod 𝓘(ℝ)) (x₀, (0 : ℝ)) σ
    with hw
  have hopen : IsOpen ((extChartAt I x₀).target ×ˢ (univ : Set ℝ)) :=
    (isOpen_extChartAt_target x₀).prod isOpen_univ
  have hwd : DifferentiableAt ℝ w (z, t) :=
    ((hσ.contDiffOn_cylinder x₀).differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨hz, mem_univ t⟩)
  set v' : Fin (q + 1) → E × ℝ := fun i => (v i, 0) with hv'
  have hslice : ∀ s, formInChartB I x₀ (pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ) z v =
      w (z, s) v' := fun s => by
    rw [hw, formInChartB_cylinder σ x₀ hz 0 s]
    exact pullback_slice_apply σ s _ _
  simp only [hslice]
  have h1 : HasDerivAt (fun s => w (z, s) v') (fderiv ℝ (fun y => w y v') (z, t) (0, 1)) t :=
    (((ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ v').hasFDerivAt.comp _
      hwd.hasFDerivAt).differentiableAt.hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  refine h1.congr_deriv ?_
  have hd : formInChartB I x₀ (Manifold.cylinderInsertion (extDeriv (I.prod 𝓘(ℝ)) σ) t) z v =
      _root_.extDeriv w (z, t) (Fin.cons (0, 1) v') := by
    rw [formInChartB_cylinderInsertion x₀ hz t, timeInsertion_apply]
    have h := formInChart_extDeriv hσ (x₀, (0 : ℝ)) (z := ((z, t) : E × ℝ))
      (by rw [extChartAt_cylinder_target]; exact ⟨hz, mem_univ t⟩)
    rw [h, ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ]
  set g : E → E [⋀^Fin q]→L[ℝ] ℝ := fun y => timeInsertion E q (w (y, t)) with hg
  have hgd : HasFDerivAt g
      ((timeInsertion E q).comp ((fderiv ℝ w (z, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))) z :=
    have hl : HasFDerivAt (fun y : E => ((y, t) : E × ℝ)) (ContinuousLinearMap.inl ℝ E ℝ) z :=
      hasFDerivAt_prodMk_left z t
    (timeInsertion E q).hasFDerivAt.comp z
      (HasFDerivAt.comp (g := w) z hwd.hasFDerivAt hl)
  have he : formInChartB I x₀ (extDeriv I (Manifold.cylinderInsertion σ t)) z v =
      _root_.extDeriv g z v := by
    rw [formInChart_extDeriv (hσ.cylinderInsertion t) x₀ hz,
      ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ]
    exact congrArg (fun (φ : E [⋀^Fin (q + 1)]→L[ℝ] ℝ) => φ v)
      (Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem
        ((isOpen_extChartAt_target x₀).mem_nhds hz) fun y hy =>
          formInChartB_cylinderInsertion x₀ hy t))
  rw [hd, he, extDeriv_apply_cons_time hwd v' (0, 1), _root_.extDeriv_apply hgd.differentiableAt]
  have hsum : ∀ i : Fin (q + 1), fderiv ℝ (fun y => g y (i.removeNth v)) z (v i) =
      fderiv ℝ (fun y => w y (Fin.cons (0, 1) (i.removeNth v'))) (z, t) (v' i) := fun i => by
    have h2 := (ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ
      (Fin.cons (0, 1) (i.removeNth v') : Fin (q + 1) → E × ℝ)).hasFDerivAt.comp (z, t)
      hwd.hasFDerivAt
    have h3 := (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).hasFDerivAt.comp z hgd
    rw [show (fun y => g y (i.removeNth v)) =
        ⇑(ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)) ∘ g from rfl, h3.fderiv,
      show (fun y => w y (Fin.cons (0, 1) (i.removeNth v'))) =
        ⇑(ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ
          (Fin.cons (0, 1) (i.removeNth v') : Fin (q + 1) → E × ℝ)) ∘ w from rfl, h2.fderiv]
    rfl
  rw [Finset.sum_congr rfl fun (i : Fin (q + 1)) _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (hsum i)]
  simp

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] in
/-- **The fundamental theorem of calculus under the integral** over a compact manifold. -/
theorem intervalIntegral_integral_eq_sub (o : Orientation I M) {n : ℕ} (hn : n = finrank ℝ E)
    {β β' : ℝ → (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ} (a b : ℝ)
    (hβ : ∀ c t, ∀ z ∈ (extChartAt I c).target, ∀ v : Fin n → E,
      HasDerivAt (fun s => formInChartB I c (β s) z v) (formInChartB I c (β' t) z v) t)
    (hc : ∀ c, ∀ v : Fin n → E, ContinuousOn (fun p : ℝ × E => formInChartB I c (β' p.1) p.2 v)
      (univ ×ˢ (extChartAt I c).target))
    (hs : ∀ t, ContinuousInCharts I (β t)) :
    ∫ t in a..b, integral I o (β' t) = integral I o (β b) - integral I o (β a) := by
  subst hn
  simp only [integral_eq_sum_chartTerm]
  set S := (finite_partition_ne_zero (chartPartition I M).1.toPartitionOfUnity).toFinset
  set ρ := (chartPartition I M).1
  set μ := (finBasis ℝ E).addHaar
  -- the weight of a chart and the value on its frame
  let k : M → E → ℝ := fun c z => ρ c ((extChartAt I c).symm z) *
    frameSign (o.toFun ((extChartAt I c).symm z)) (chartFrame I c ((extChartAt I c).symm z))
  let val : (ℝ → (x : M) → TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ) → M → ℝ → E → ℝ :=
    fun γ c t z => γ t ((extChartAt I c).symm z) (chartFrame I c ((extChartAt I c).symm z))
  have hval : ∀ γ c t z, val γ c t z = formInChartB I c (γ t) z (finBasis ℝ E) := fun _ _ _ _ => rfl
  show ∫ t in a..b, ∑ c ∈ S, ∫ z in (extChartAt I c).target, k c z • val β' c t z ∂μ =
    (∑ c ∈ S, ∫ z in (extChartAt I c).target, k c z • val β c b z ∂μ) -
      ∑ c ∈ S, ∫ z in (extChartAt I c).target, k c z • val β c a z ∂μ
  -- the compact part of each chart
  let K : M → Set E := fun c => extChartAt I c '' tsupport (ρ c)
  have hsub : ∀ c, tsupport (ρ c) ⊆ (extChartAt I c).source := fun c =>
    chartPartition_isSubordinate I c
  have hK : ∀ c, IsCompact (K c) := fun c => ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((continuousOn_extChartAt c).mono (hsub c))
  have hKt : ∀ c, K c ⊆ (extChartAt I c).target := fun c => by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I c).map_source (hsub c hy)
  have hzero : ∀ c, ∀ z ∈ (extChartAt I c).target, z ∉ K c → k c z = 0 := fun c z hz hzK => by
    have : ρ c ((extChartAt I c).symm z) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hzK ⟨_, h, (extChartAt I c).right_inv hz⟩
    simp only [k, this, zero_mul]
  have hkc : ∀ c, ContinuousOn (k c) (K c) := fun c => by
    have hsymm : ContinuousOn (extChartAt I c).symm (K c) :=
      (continuousOn_extChartAt_symm c).mono (hKt c)
    refine ((ρ c).contMDiff.continuous.comp_continuousOn hsymm).mul ?_
    refine ContinuousOn.comp (g := fun y => frameSign (o.toFun y) (chartFrame I c y))
      (fun y hy => ContinuousAt.continuousWithinAt ?_) hsymm
        fun z hz => (extChartAt I c).map_target (hKt c hz)
    exact continuousAt_const.congr
      ((frameSign_chartFrame_eventuallyEq I o hy).mono fun _ h => h.symm)
  have hres : ∀ c (g : E → ℝ), ∫ z in (extChartAt I c).target, k c z • g z ∂μ =
      ∫ z in K c, k c z • g z ∂μ := fun c g =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I c) (hKt c)
      fun z hz => by simp [hzero c z hz.1 hz.2]
  simp only [hres]
  have hjoint : ∀ c, ContinuousOn (fun p : ℝ × E => k c p.2 • val β' c p.1 p.2)
      ([[a, b]] ×ˢ K c) := fun c =>
    ((hkc c).comp continuousOn_snd fun p hp => hp.2).smul
      ((hc c (finBasis ℝ E)).mono (prod_mono (subset_univ _) (hKt c)))
  have hint : ∀ c, Integrable (uncurry fun t z => k c z • val β' c t z)
      ((volume.restrict (Ι a b)).prod (μ.restrict (K c))) := fun c => by
    rw [Measure.prod_restrict]
    exact ((hjoint c).integrableOn_compact (isCompact_uIcc.prod (hK c))).mono_set
      (prod_mono uIoc_subset_uIcc le_rfl)
  have hswap : ∀ c, ∫ t in a..b, ∫ z in K c, k c z • val β' c t z ∂μ =
      (∫ z in K c, k c z • val β c b z ∂μ) - ∫ z in K c, k c z • val β c a z ∂μ := fun c => by
    have hbc : ∀ t, IntegrableOn (fun z => k c z • val β c t z) (K c) μ := fun t => by
      refine ((hkc c).smul ?_).integrableOn_compact (hK c)
      exact ((hs t c (finBasis ℝ E)).comp (continuousOn_extChartAt_symm c)
        (extChartAt I c).mapsTo_symm).mono (hKt c)
    rw [intervalIntegral_integral_swap (hint c), ← integral_sub (hbc b) (hbc a)]
    refine setIntegral_congr_fun (hK c).measurableSet fun z hz => ?_
    simp only [smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, ← mul_sub]
    refine congrArg (k c z * ·) ?_
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hβ c t z (hKt c hz) (finBasis ℝ E)) ?_
    exact ((hc c (finBasis ℝ E)).comp_continuous (continuous_id.prodMk continuous_const)
      fun t => ⟨mem_univ t, hKt c hz⟩).intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum, Finset.sum_congr rfl fun c _ => hswap c,
    Finset.sum_sub_distrib]
  intro c _
  rw [intervalIntegrable_iff]
  exact (hint c).integral_prod_left

/-- **Stokes' theorem on the cylinder over a closed manifold.** -/
theorem intervalIntegral_integral_extDeriv_cylinder (o : Orientation I M)
    (hq : q + 1 = finrank ℝ E) (hσ : IsSmoothForm (I.prod 𝓘(ℝ)) σ) (a b : ℝ) :
    ∫ t in a..b, integral I o (Manifold.cylinderInsertion (extDeriv (I.prod 𝓘(ℝ)) σ) t) =
      integral I o (pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, b)) σ) -
        integral I o (pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, a)) σ) := by
  set β' : ℝ → (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ := fun t x =>
    Manifold.cylinderInsertion (extDeriv (I.prod 𝓘(ℝ)) σ) t x +
      extDeriv I (Manifold.cylinderInsertion σ t) x
  have hsplit : ∀ t, integral I o (β' t) =
      integral I o (Manifold.cylinderInsertion (extDeriv (I.prod 𝓘(ℝ)) σ) t) := fun t => by
    rw [integral_add_of_continuousInCharts I o
      (hσ.extDeriv.cylinderInsertion t).continuousInCharts
      ((hσ.cylinderInsertion t).extDeriv).continuousInCharts hq,
      integral_extDeriv_eq_zero o hq (hσ.cylinderInsertion t), add_zero]
  refine Eq.trans (intervalIntegral.integral_congr fun t _ => (hsplit t).symm)
    (intervalIntegral_integral_eq_sub o hq (β' := β')
      (β := fun s => pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ) a b
      (fun c t z hz v => hasDerivAt_slice hσ c hz t v) (fun c v => ?_)
      fun t => (hσ.pullback (contMDiff_slice t)).continuousInCharts)
  -- the derivative of a slice is continuous in time and place
  have hw := hσ.contDiffOn_cylinder c
  have hopen : IsOpen ((extChartAt I c).target ×ˢ (univ : Set ℝ)) :=
    (isOpen_extChartAt_target c).prod isOpen_univ
  set v' : Fin (q + 1) → E × ℝ := fun i => (v i, 0)
  have h1 : ContDiffOn ℝ ∞ (fun y => formInChartB (I.prod 𝓘(ℝ)) (c, (0 : ℝ)) σ y v')
      ((extChartAt I c).target ×ˢ univ) :=
    (ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ v').contDiff.comp_contDiffOn hw
  have h2 : ContinuousOn (fun p : ℝ × E => fderiv ℝ
      (fun y => formInChartB (I.prod 𝓘(ℝ)) (c, (0 : ℝ)) σ y v') (p.2, p.1) ((0 : E), (1 : ℝ)))
      (univ ×ˢ (extChartAt I c).target) :=
    (((h1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hopen le_rfl).comp
      (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ⟨hp.2, mem_univ _⟩).clm_apply
        continuousOn_const
  refine h2.congr fun p hp => ?_
  have hd := hasDerivAt_slice hσ c hp.2 p.1 v
  have hwd : DifferentiableAt ℝ (fun y => formInChartB (I.prod 𝓘(ℝ)) (c, (0 : ℝ)) σ y v')
      (p.2, p.1) := (h1.differentiableOn (by simp)).differentiableAt
        (hopen.mem_nhds ⟨hp.2, mem_univ _⟩)
  have h3 := hwd.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_const p.1 p.2).prodMk (hasDerivAt_id p.1))
  refine hd.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  show formInChartB I c (pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, s)) σ) p.2 v =
    formInChartB (I.prod 𝓘(ℝ)) (c, (0 : ℝ)) σ (p.2, s) v'
  rw [formInChartB_cylinder σ c hp.2 0 s]
  exact pullback_slice_apply σ s _ _

end Manifold

end
