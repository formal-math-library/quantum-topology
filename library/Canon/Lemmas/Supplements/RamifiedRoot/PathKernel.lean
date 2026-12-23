/-
The Bergman kernel of a Riemann surface along paths.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.Supplements.RamifiedRoot.Bidifferential

/-!
# The Bergman kernel along paths

Along two disjoint paths the kernel is continuous.  Along one path the double pole of the kernel and
that of a form `du` without zeros cancel, and leave a continuous function.

## Main results

* `Supplements.RamifiedRoot.continuousAt_formAlong_formAlong`: the kernel along two paths.
* `Supplements.RamifiedRoot.exists_tendsto_kernel_sub`: the regularised kernel along one path.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion StableMappingClass.Moduli
open FurtherTheory.RiemannRelations (formOf formOf_self formOf_eq_chartCoeff isCovariant_formOf
  contDiffAt_chart)
open scoped Topology Manifold ContDiff

namespace Supplements.RamifiedRoot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {γ δ : ℝ → X}

/-- A form along a path may be read in any chart. -/
theorem formAlong_eq_formOf (η : X → ℂ) (hγ : Continuous γ) {t : ℝ} {e : atlas ℂ X}
    (he : γ t ∈ e.1.source) (hd : DifferentiableAt ℝ (fun s => e.1 (γ s)) t) :
    formAlong η γ t = formOf η e (e.1 (γ t)) * deriv (fun s => e.1 (γ s)) t := by
  rw [← FurtherTheory.RiemannRelations.formAlong_eq (isCovariant_formOf η) hγ he hd]
  exact congrArg (· * _) (formOf_self η (γ t)).symm

/-- A form in two points along two paths, in charts. -/
theorem formAlong_formAlong_eq (K : X → X → ℂ) (hγ : Continuous γ) (hδ : Continuous δ) {a b : ℝ}
    {e e' : atlas ℂ X} (he : γ a ∈ e.1.source) (he' : δ b ∈ e'.1.source)
    (hd : DifferentiableAt ℝ (fun s => e.1 (γ s)) a)
    (hd' : DifferentiableAt ℝ (fun s => e'.1 (δ s)) b) :
    formAlong (fun q => formAlong (K q) δ b) γ a =
      kernelCoeff K e e' (e.1 (γ a)) (e'.1 (δ b)) * deriv (fun s => e'.1 (δ s)) b *
        deriv (fun s => e.1 (γ s)) a := by
  rw [formAlong_eq_formOf _ hγ he hd, funext fun q => formAlong_eq_formOf (K q) hδ he' hd',
    formOf_mul_const]
  rfl

omit [RiemannSurface X] in
/-- Next to each parameter a path of class `C¹` is differentiable in one chart. -/
theorem eventually_chart (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, γ s ∈ (chartMem (γ t)).1.source ∧
      DifferentiableAt ℝ (fun s => (chartMem (γ t)).1 (γ s)) s := by
  filter_upwards [(contDiffAt_chart hγ t).eventually (by simp),
    hγ.continuous.continuousAt.eventually
      ((chartAt ℂ (γ t)).open_source.mem_nhds (mem_chart_source ℂ (γ t)))] with s h1 h2
  exact ⟨h2, h1.differentiableAt one_ne_zero⟩

omit [RiemannSurface X] in
/-- The derivative in the chart is continuous. -/
theorem continuousAt_deriv_chart (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    ContinuousAt (deriv fun s => (chartMem (γ t)).1 (γ s)) t :=
  (((contDiffAt_chart hγ t).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
    (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun _ => fderiv_apply_one_eq_deriv)

/-- A form that is analytic at a point, read in the chart there. -/
theorem analyticAt_formOf {η : X → ℂ} {p : X}
    (h : AnalyticAt ℂ (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)) :
    AnalyticAt ℂ (formOf η (chartMem p)) ((chartMem p).1 p) := by
  refine h.congr ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
  exact (formOf_eq_chartCoeff η hz).symm

/-- Along a path a form is continuous where it is analytic. -/
theorem continuousAt_formAlong {η : X → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {t : ℝ}
    (h : AnalyticAt ℂ (chartCoeff η (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t))) :
    ContinuousAt (formAlong η γ) t := by
  refine ((ContinuousAt.comp (g := formOf η (chartMem (γ t)))
    (f := fun s => (chartMem (γ t)).1 (γ s)) (analyticAt_formOf h).continuousAt
      (contDiffAt_chart hγ t).continuousAt).mul (continuousAt_deriv_chart hγ t)).congr ?_
  filter_upwards [eventually_chart hγ t] with s hs
  exact (formAlong_eq_formOf η hγ.continuous hs.1 hs.2).symm

/-- The same along a part of the path. -/
theorem continuousOn_formAlong {η : X → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {s : Set ℝ}
    (h : ∀ t ∈ s, AnalyticAt ℂ (chartCoeff η (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t))) :
    ContinuousOn (formAlong η γ) s := fun t ht =>
  (continuousAt_formAlong hγ (h t ht)).continuousWithinAt

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {hAB : IsMarking A B}
  {K : X → X → ℂ}

/-- Where two paths do not meet the kernel is continuous along them. -/
theorem continuousAt_formAlong_formAlong (hK : IsNormalised hAB K)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) {a b : ℝ}
    (hab : γ a ≠ δ b) :
    ContinuousAt (fun x : ℝ × ℝ => formAlong (fun q => formAlong (K q) δ x.2) γ x.1) (a, b) := by
  set e := chartMem (γ a)
  set e' := chartMem (δ b)
  have hs : γ a ∈ e.1.source := mem_chart_source ℂ (γ a)
  have hs' : δ b ∈ e'.1.source := mem_chart_source ℂ (δ b)
  have c1 : ∀ {f : ℝ → ℂ}, ContinuousAt f a → ContinuousAt (fun x : ℝ × ℝ => f x.1) (a, b) :=
    fun hf => hf.comp (f := Prod.fst) continuousAt_fst
  have c2 : ∀ {f : ℝ → ℂ}, ContinuousAt f b → ContinuousAt (fun x : ℝ × ℝ => f x.2) (a, b) :=
    fun hf => hf.comp (f := Prod.snd) continuousAt_snd
  have h1 : ContinuousAt (fun x : ℝ × ℝ => kernelCoeff K e e' (e.1 (γ x.1)) (e'.1 (δ x.2)))
      (a, b) := by
    refine ContinuousAt.comp (g := Function.uncurry (kernelCoeff K e e'))
      (f := fun x : ℝ × ℝ => (e.1 (γ x.1), e'.1 (δ x.2))) (continuousAt_kernelCoeff hK
        (e.1.map_source hs) (e'.1.map_source hs') ?_)
        ((c1 (contDiffAt_chart hγ a).continuousAt).prodMk (c2 (contDiffAt_chart hδ b).continuousAt))
    rwa [e.1.left_inv hs, e'.1.left_inv hs']
  refine ((h1.mul (c2 (continuousAt_deriv_chart hδ b))).mul
    (c1 (continuousAt_deriv_chart hγ a))).congr ?_
  filter_upwards [(eventually_chart hγ a).prod_nhds (eventually_chart hδ b)] with x hx
  exact (formAlong_formAlong_eq K hγ.continuous hδ.continuous hx.1.1 hx.2.1 hx.1.2 hx.2.2).symm

omit [CompactSpace X] [ConnectedSpace X] in
/-- Near a point of a path where a form is analytic it has a primitive, whose differences along the
path are the integrals. -/
theorem exists_primitive {η : X → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {s : Set ℝ}
    (hs : s.OrdConnected) (hc : ContinuousOn (formAlong η γ) s) {t : ℝ}
    (h : AnalyticAt ℂ (chartCoeff η (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t))) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U ((chartMem (γ t)).1 (γ t)) ∧
      deriv U =ᶠ[𝓝 ((chartMem (γ t)).1 (γ t))] formOf η (chartMem (γ t)) ∧
      ∀ᶠ x : ℝ × ℝ in 𝓝 (t, t), x.1 ∈ s → x.2 ∈ s → ∫ r in x.2..x.1, formAlong η γ r =
        U ((chartMem (γ t)).1 (γ x.1)) - U ((chartMem (γ t)).1 (γ x.2)) := by
  set e := chartMem (γ t)
  obtain ⟨r, hr, h1⟩ :=
    Metric.eventually_nhds_iff_ball.1 (analyticAt_formOf h).eventually_analyticAt
  obtain ⟨U, hU⟩ := DifferentiableOn.isExactOn_ball (f := formOf η e) (c := e.1 (γ t)) (r := r)
    fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt
  have hb : ball (e.1 (γ t)) r ∈ 𝓝 (e.1 (γ t)) := ball_mem_nhds _ hr
  refine ⟨U, DifferentiableOn.analyticAt (fun z hz =>
    (hU z hz).differentiableAt.differentiableWithinAt) hb, ?_, ?_⟩
  · filter_upwards [hb] with z hz
    exact (hU z hz).deriv
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_chart hγ t).and
    ((contDiffAt_chart hγ t).continuousAt.eventually hb))
  filter_upwards [prod_mem_nhds (ball_mem_nhds t hε) (ball_mem_nhds t hε)] with x hx hx1 hx2
  have h3 : uIcc x.2 x.1 ⊆ ball t ε := by
    rw [Real.ball_eq_Ioo] at hx ⊢
    exact ordConnected_Ioo.uIcc_subset hx.2 hx.1
  have h4 := hs.uIcc_subset hx2 hx1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => U (e.1 (γ s)))
    (fun s hs => ?_) ((hc.mono h4).intervalIntegrable)
  obtain ⟨h5, h6⟩ := h2 s (h3 hs)
  rw [formAlong_eq_formOf η hγ.continuous h5.1 h5.2]
  exact ((hU _ h6).scomp s h5.2.hasDerivAt).congr_deriv (mul_comm _ _)

/-- The double poles of the kernel and of the form `η` along a path cancel. -/
theorem exists_tendsto_kernel_sub {η : X → ℂ} (hK : IsNormalised hAB K)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hinj : InjOn γ (Icc 0 1))
    (hη : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff η (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧
      η (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong η γ t) (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ c, Tendsto (fun x : ℝ × ℝ => formAlong (fun q => formAlong (K q) γ x.2) γ x.1 -
      formAlong η γ x.1 * formAlong η γ x.2 / (∫ r in x.2..x.1, formAlong η γ r) ^ 2)
      (𝓝[(Icc 0 1).offDiag] (a, b)) (𝓝 c) := by
  have hc := continuousOn_formAlong hγ fun t ht => (hη t ht).1
  have c1 : ∀ {f : ℝ → ℂ}, ContinuousAt f a → ContinuousAt (fun x : ℝ × ℝ => f x.1) (a, b) :=
    fun hf => hf.comp (f := Prod.fst) continuousAt_fst
  have c2 : ∀ {f : ℝ → ℂ}, ContinuousAt f b → ContinuousAt (fun x : ℝ × ℝ => f x.2) (a, b) :=
    fun hf => hf.comp (f := Prod.snd) continuousAt_snd
  rcases eq_or_ne a b with rfl | hab
  · set e := chartMem (γ a)
    have hs : γ a ∈ e.1.source := mem_chart_source ℂ (γ a)
    obtain ⟨U, hU, hU', hUI⟩ := exists_primitive hγ ordConnected_Icc hc (hη a ha).1
    obtain ⟨ρ, hρ, E, hE, hE1⟩ := exists_continuousOn_kernelCoeff hK (e := e) (e.1.map_source hs)
    obtain ⟨ρ', hρ', E', hE', hE1'⟩ := exists_continuousOn_doublePole hU (by
      rw [hU'.self_of_nhds]
      exact (formOf_self η (γ a)).trans_ne (hη a ha).2)
    set y : ℝ → ℂ := fun s => e.1 (γ s)
    have hy : ContinuousAt y a := (contDiffAt_chart hγ a).continuousAt
    have hyy : ContinuousAt (fun x : ℝ × ℝ => (y x.1, y x.2)) (a, a) := (c1 hy).prodMk (c2 hy)
    have hv : ContinuousAt (deriv y) a := continuousAt_deriv_chart hγ a
    have hR : ContinuousAt (fun x : ℝ × ℝ => (E (y x.1) (y x.2) - E' (y x.1) (y x.2)) *
        deriv y x.2 * deriv y x.1) (a, a) :=
      (((ContinuousAt.comp (g := Function.uncurry E) (f := fun x : ℝ × ℝ => (y x.1, y x.2))
        (hE.continuousAt (prod_mem_nhds (ball_mem_nhds _ hρ) (ball_mem_nhds _ hρ))) hyy).sub
        (ContinuousAt.comp (g := Function.uncurry E') (f := fun x : ℝ × ℝ => (y x.1, y x.2))
        (hE'.continuousAt (prod_mem_nhds (ball_mem_nhds _ hρ') (ball_mem_nhds _ hρ'))) hyy)).mul
          (c2 hv)).mul (c1 hv)
    refine ⟨_, (hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    have h1 : ∀ᶠ s in 𝓝 a, (γ s ∈ e.1.source ∧ DifferentiableAt ℝ y s) ∧
        y s ∈ ball (y a) ρ ∧ y s ∈ ball (y a) ρ' ∧ deriv U (y s) = formOf η e (y s) :=
      (eventually_chart hγ a).and ((hy.eventually (ball_mem_nhds _ hρ)).and
        ((hy.eventually (ball_mem_nhds _ hρ')).and (hy.eventually hU')))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hUI,
      mem_nhdsWithin_of_mem_nhds (h1.prod_nhds h1)] with x hx h2 ⟨h3, h4⟩
    have hne : y x.1 ≠ y x.2 := fun h => hx.2.2 (hinj hx.1 hx.2.1 (e.1.injOn h3.1.1 h4.1.1 h))
    rw [formAlong_formAlong_eq K hγ.continuous hγ.continuous h3.1.1 h4.1.1 h3.1.2 h4.1.2,
      formAlong_eq_formOf η hγ.continuous h3.1.1 h3.1.2,
      formAlong_eq_formOf η hγ.continuous h4.1.1 h4.1.2, h2 hx.1 hx.2.1,
      hE1 _ h3.2.1 _ h4.2.1 hne]
    have h5 := hE1' _ h3.2.2.1 _ h4.2.2.1 hne
    rw [h3.2.2.2, h4.2.2.2] at h5
    linear_combination (deriv y x.1 * deriv y x.2) * h5
  · have hF := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := 0) (b := 1) (f := formAlong η γ) (by
        rw [uIcc_of_le zero_le_one]
        exact hc.integrableOn_Icc)
    rw [uIcc_of_le zero_le_one] at hF
    have hi : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable (formAlong η γ) MeasureTheory.volume 0 t :=
      fun t ht => (hc.mono (by
        rw [uIcc_of_le ht.1]
        exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    set F : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, formAlong η γ t
    have h1 : ContinuousWithinAt (fun x : ℝ × ℝ => F x.1) (Icc 0 1).offDiag (a, b) :=
      ContinuousWithinAt.comp (g := F) (f := Prod.fst) (t := Icc 0 1) (hF a ha)
        continuousWithinAt_fst fun x hx => hx.1
    have h2 : ContinuousWithinAt (fun x : ℝ × ℝ => F x.2) (Icc 0 1).offDiag (a, b) :=
      ContinuousWithinAt.comp (g := F) (f := Prod.snd) (t := Icc 0 1) (hF b hb)
        continuousWithinAt_snd fun x hx => hx.2.1
    refine ⟨_, Tendsto.congr' ?_ ((continuousAt_formAlong_formAlong hK hγ hγ
      (hinj.ne ha hb hab)).continuousWithinAt.sub (((c1 (continuousAt_formAlong hγ (hη a ha).1)).mul
        (c2 (continuousAt_formAlong hγ (hη b hb).1))).continuousWithinAt.div ((h1.sub h2).pow 2)
          (pow_ne_zero 2 (sub_ne_zero.2 (hu.ne ha hb hab)))))⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← intervalIntegral.integral_interval_sub_left (hi x.1 hx.1) (hi x.2 hx.2.1)]
    rfl

end Supplements.RamifiedRoot
