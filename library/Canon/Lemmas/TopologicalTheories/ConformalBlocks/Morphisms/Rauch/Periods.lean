/-
The derivative of the periods of a family of holomorphic forms along a motion.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Trace
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Variation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath

/-!
# The derivative of periods along a motion

Along a motion of a smooth path of pointed curves the variation of a smooth family of holomorphic
forms is holomorphic off the points, has at them the principal parts of `d (f ℓ)`, and its periods
on the loops off the points are the derivatives of those of the family.

## Main results

* `FarTopology.ConformalBlocks.isHolomorphicFormOn_formVariation`: holomorphy off the points.
* `FarTopology.ConformalBlocks.hasDerivAt_pathIntegral_family`: the derivative of the periods.
* `FarTopology.ConformalBlocks.exists_isFormExpansion_formVariation`: the principal parts.
-/

open Set Filter StableMappingClass.Moduli BordismB LaurentSeries
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A function continuously differentiable near a segment of constant time is differentiated under
the integral. -/
theorem hasDerivAt_intervalIntegral_of_contDiffAt {J : ℝ × ℝ → ℂ} {t : ℝ}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (t, s), ContDiffAt ℝ 1 J p) :
    HasDerivAt (fun τ => ∫ s in (0 : ℝ)..1, J (τ, s))
      (∫ s in (0 : ℝ)..1, fderiv ℝ J (t, s) (1, 0)) t := by
  have h1 : ∀ᶠ p in 𝓝ˢ (({t} : Set ℝ) ×ˢ Icc (0 : ℝ) 1), ContDiffAt ℝ 1 J p := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨τ, s⟩ ⟨rfl, hs⟩
    exact hJ s hs
  rw [isCompact_singleton.nhdsSet_prod_eq isCompact_Icc, nhdsSet_singleton] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hP
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, Q s := subset_of_mem_nhdsSet hQ
  have hd : ∀ τ ∈ Metric.closedBall t δ, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 J (τ, s) :=
    fun τ hτ s hs => hPQ (hball hτ) (hIcc s hs)
  have hcd : ∀ p ∈ Metric.closedBall t δ ×ˢ Icc (0 : ℝ) 1,
      ContinuousAt (fun p => fderiv ℝ J p (1, 0)) p := fun p hp =>
    (((hd p.1 hp.1 p.2 hp.2).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      continuousAt_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t δ).prod isCompact_Icc).exists_bound_of_continuousOn
    fun p hp => (hcd p hp).continuousWithinAt
  have hsl : ∀ τ ∈ Metric.closedBall t δ, ContinuousOn (fun s => J (τ, s)) (Icc 0 1) :=
    fun τ hτ s hs => ((hd τ hτ s hs).continuousAt.comp
      (Continuous.prodMk_right τ).continuousAt).continuousWithinAt
  have huI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := huI ▸ uIoc_subset_uIcc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ s => J (τ, s)) (F' := fun τ s => fderiv ℝ J (τ, s) (1, 0)) (bound := fun _ => C)
    (s := Metric.ball t δ) (Metric.ball_mem_nhds t hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds t hδ] with τ hτ
    exact ((hsl τ (Metric.ball_subset_closedBall hτ)).mono hoc).aestronglyMeasurable
      measurableSet_uIoc
  · exact (huI ▸ hsl t (Metric.mem_closedBall_self hδ.le)).intervalIntegrable
  · refine ((ContinuousOn.mono (fun s hs => ?_) hoc)).aestronglyMeasurable measurableSet_uIoc
    exact ((hcd (t, s) ⟨Metric.mem_closedBall_self hδ.le, hs⟩).comp
      (Continuous.prodMk_right t).continuousAt).continuousWithinAt
  · exact .of_forall fun s hs τ hτ => hC (τ, s) ⟨Metric.ball_subset_closedBall hτ, hoc hs⟩
  · exact intervalIntegrable_const
  · exact .of_forall fun s hs τ hτ =>
      ((hd τ (Metric.ball_subset_closedBall hτ) s (hoc hs)).differentiableAt one_ne_zero
        ).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s))

variable {T : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve T m} {t : ℝ}
  {Ω : ℝ → CovectorField T.surface.carrier}

/-- A smooth family of forms on the velocity of a smooth path is smooth near its time. -/
theorem IsSmoothFormFamilyNear.contDiffAt_velocity {γ : ℝ → T.surface.carrier} {s₀ : ℝ}
    (hΩ : IsSmoothFormFamilyNear Ω t (γ s₀)) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    ∀ᶠ p in 𝓝 (t, s₀), ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Ω q.1 (γ q.2) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ q.2 (1 : ℝ))) p := by
  obtain ⟨U, hU, hA⟩ := hΩ
  obtain ⟨U', hU'U, hU'o, hU'c⟩ := mem_nhds_iff.1 hU
  set φ := extChartAt (𝓡 2) (γ s₀) with hφ
  set I := γ ⁻¹' φ.source
  have hI : IsOpen I := (isOpen_extChartAt_source (γ s₀)).preimage hγ.continuous
  have hg : ContDiffOn ℝ ∞ (φ ∘ γ) I := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (x := γ s₀)).comp hγ.contMDiffOn fun s hs => by
      simpa [φ, I, extChartAt_source] using hs)
  set O := (univ ×ˢ I) ∩ (fun q : ℝ × ℝ => (q.1, φ (γ q.2))) ⁻¹' U'
  have hO : IsOpen O := (continuousOn_fst.prodMk (hg.continuousOn.comp continuousOn_snd
    fun p hp => hp.2)).isOpen_inter_preimage (isOpen_univ.prod hI) hU'o
  have hmem : (t, s₀) ∈ O := ⟨⟨trivial, mem_extChartAt_source (γ s₀)⟩, hU'c⟩
  have hJ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (Ω q.1 (φ.symm (φ (γ q.2)))).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (φ (γ q.2)))
        (deriv (φ ∘ γ) q.2)) O :=
    ((hA.mono hU'U).comp (contDiffOn_fst.prodMk (hg.comp contDiffOn_snd fun p hp => hp.1.2))
      fun p hp => hp.2).clm_apply
      ((hg.deriv_of_isOpen hI (by simp)).comp contDiffOn_snd fun p hp => hp.1.2)
  refine eventually_of_mem (hO.mem_nhds hmem) fun p hp => ?_
  refine ((hJ.contDiffAt (hO.mem_nhds hp)).of_le (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hp] with q ⟨⟨_, hq⟩, _⟩
  have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (φ (γ q.2)) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) (γ s₀)).contMDiffAt
      ((isOpen_extChartAt_target (γ s₀)).mem_nhds (φ.map_source hq))).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (φ ∘ γ) q.2 :=
    ((hg.differentiableOn (by simp)).differentiableAt (hI.mem_nhds hq)).mdifferentiableAt
  have hev : γ =ᶠ[𝓝 q.2] φ.symm ∘ (φ ∘ γ) := by
    filter_upwards [hI.mem_nhds hq] with s hs using (φ.left_inv hs).symm
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ q.2 (1 : ℝ) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (φ (γ q.2)) (deriv (φ ∘ γ) q.2) := by
    rw [hev.mfderiv_eq]
    refine (mfderiv_comp_apply (g := φ.symm) (f := φ ∘ γ) q.2 hd1 hd2 (1 : ℝ)).trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (φ (γ q.2)))
      (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := φ ∘ γ) (x := q.2))
  show Ω q.1 (γ q.2) _ = Ω q.1 (φ.symm (φ (γ q.2))) _
  rw [φ.left_inv hq, e]
  rfl

/-- The periods of a smooth family of forms are continuous at the times near its time. -/
theorem IsSmoothFormFamilyAt.eventually_continuousAt_pathIntegral (hΩ : IsSmoothFormFamilyAt Ω t)
    {γ : ℝ → T.surface.carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    ∀ᶠ τ in 𝓝 t, ContinuousAt (fun τ => pathIntegral (Ω τ) γ) τ := by
  have h := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun τ s => ∀ᶠ q in 𝓝 (τ, s), ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => Ω q.1 (γ q.2) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ q.2 (1 : ℝ))) q)
    (x₀ := t) fun s _ => eventually_eventually_nhds.2 ((hΩ (γ s)).contDiffAt_velocity hγ)
  filter_upwards [h] with τ hτ using (hasDerivAt_intervalIntegral_of_contDiffAt hτ).continuousAt

variable {V : ∀ y : T.surface.carrier, TangentSpace (𝓡 2) y}
  {ℓ : PointIndex T m → LaurentSeries ℂ}

/-- The points of a pointed curve as a closed set. -/
theorem isOpen_compl_points (c : PointedCurve T m) :
    IsOpen (range fun i => c.point i)ᶜ :=
  (finite_range _).isClosed.isOpen_compl

/-- Off the points the variation along a motion has, near each point, a holomorphic coefficient,
and the value of the forms on the field is differentiable. -/
theorem exists_coefficient_formVariation {y : T.surface.carrier}
    (hΩ : IsHolomorphicFamilyNear c Ω t y)
    (hV : PointedCurve.IsMotion c t V ℓ) {e : OpenPartialHomeomorph T.surface.carrier ℂ}
    (hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (c t).complexStructure.Curve)
    (hes : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) (hy : y ∈ e.source)
    (hyc : y ∉ range fun i => (c t).point i) :
    ∃ (W : Set ℂ) (g : ℂ → ℂ), IsOpen W ∧ e y ∈ W ∧ W ⊆ e.target ∧ DifferentiableOn ℂ g W ∧
      ∀ w ∈ W, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => Ω t x (V x)) (e.symm w) ∧
        ∀ u, formVariation Ω t V (e.symm w) u = g w * coordinateDifferential e (e.symm w) u := by
  obtain ⟨z, hz, P, hP, hVP⟩ := hV.1 y hyc
  obtain ⟨W, h, f, hW, hyW, hWt, hh, hf, -, hmain⟩ :=
    exists_formVariation_coefficient hΩ hz hem hes hy
  obtain ⟨P', hP'P, hP'o, hP'y⟩ := mem_nhds_iff.1 hP
  set v : ℂ → ℂ := fun s => PointedCurve.flowSpeed z t V (e.symm s)
  set W' := W ∩ (e.target ∩ e.symm ⁻¹' P')
  have hW' : IsOpen W' := hW.inter (e.isOpen_inter_preimage_symm hP'o)
  have hv : DifferentiableOn ℂ v W' := fun w hw => by
    refine (mdifferentiableAt_iff_differentiableAt.1 ?_).differentiableWithinAt
    exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := (c t).complexStructure.Curve) w
      (g := PointedCurve.flowSpeed z t V) (f := e.symm) (hVP (e.symm w) (hP'P hw.2.2))
      (((contMDiffOn_symm_of_mem_maximalAtlas hem).contMDiffAt
        (e.open_target.mem_nhds hw.2.1)).mdifferentiableAt (by simp))
  refine ⟨W', fun w => h w + deriv (fun s => f s * v s) w, hW',
    ⟨hyW, e.map_source hy, show e.symm (e y) ∈ P' by rwa [e.left_inv hy]⟩, fun w hw => hWt hw.1,
    (hh.mono inter_subset_left).add (((hf.mono inter_subset_left).mul hv).deriv hW'),
    fun w hw => hmain V v w hw.1 (hv.differentiableAt (hW'.mem_nhds hw)) EventuallyEq.rfl⟩

/-- **The variation along a motion is holomorphic off the points.** -/
theorem isHolomorphicFormOn_formVariation
    (hΩ : ∀ y ∉ range fun i => (c t).point i, IsHolomorphicFamilyNear c Ω t y)
    (hV : PointedCurve.IsMotion c t V ℓ) :
    letI := (c t).complexStructure.chartedSpace
    IsHolomorphicFormOn (formVariation Ω t V) (range fun i => (c t).point i)ᶜ := by
  let := (c t).complexStructure.chartedSpace
  intro e he
  have hes := PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve (c t).complexStructure he
  have hb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y) := fun y hy =>
    bijective_coordinateDifferential_of_preservesAt
      ((c t).complexStructure.preservesAt_of_mem_maximalAtlas he hy
        ((hes.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)))
  refine ⟨fun w => formVariation Ω t V (e.symm w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w (1 : ℂ)),
    ?_, fun y hy u => ?_⟩
  · rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
    obtain ⟨W, g, hW, hyW, hWt, hg, hmain⟩ :=
      exists_coefficient_formVariation (hΩ y hyc) hV he hes hy hyc
    refine ((hg.differentiableAt (hW.mem_nhds hyW)).congr_of_eventuallyEq
      (eventually_of_mem (hW.mem_nhds hyW) fun w hw => ?_)).differentiableWithinAt
    rw [(hmain w hw).2]
    exact (congrArg (g w * ·)
      ((mfderiv_symm_coordinateDifferential hes hb (hWt hw)).1 (1 : ℂ))).trans (mul_one _)
  · obtain ⟨W, g, -, hyW, -, -, hmain⟩ :=
      exists_coefficient_formVariation (hΩ y hy.2) hV he hes hy.1 hy.2
    have h1 := (hmain (e y) hyW).2 u
    have h2 := (hmain (e y) hyW).2 (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm (e y) (1 : ℂ))
    have h3 := (mfderiv_symm_coordinateDifferential hes hb (e.map_source hy.1)).1 (1 : ℂ)
    rw [h3, mul_one] at h2
    rw [e.left_inv hy.1] at h1
    rw [h1, ← h2]

/-- **The derivative of the periods along a motion** on a loop off the points is the period of the
variation. -/
theorem hasDerivAt_pathIntegral_family
    (hΩ : ∀ y ∉ range fun i => (c t).point i, IsHolomorphicFamilyNear c Ω t y)
    (hV : PointedCurve.IsMotion c t V ℓ) {γ : ℝ → T.surface.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hper : Function.Periodic γ 1)
    (hr : range γ ⊆ (range fun i => (c t).point i)ᶜ) :
    HasDerivAt (fun τ => pathIntegral (Ω τ) γ) (pathIntegral (formVariation Ω t V) γ) t := by
  let := (c t).complexStructure.chartedSpace
  have := (c t).complexStructure.isRiemannSurface
  set J : ℝ × ℝ → ℂ := fun q => Ω q.1 (γ q.2) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ q.2 (1 : ℝ))
  have hJ : ∀ s, ∀ᶠ p in 𝓝 (t, s), ContDiffAt ℝ 1 J p := fun s =>
    (hΩ _ (hr (mem_range_self s))).1.contDiffAt_velocity hγ
  refine (hasDerivAt_intervalIntegral_of_contDiffAt fun s _ => hJ s).congr_deriv ?_
  have hdiff : ∀ y ∉ range fun i => (c t).point i, DifferentiableAt ℝ
      (fun τ => (Ω τ y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) t := by
    intro y hyc
    let χ : OpenPartialHomeomorph T.surface.carrier ℂ := chartAt ℂ y
    have hy : y ∈ χ.source := mem_chart_source ℂ y
    have hs := (c t).complexStructure.contMDiffOn_chart χ (chart_mem_atlas ℂ y)
    have hb : ∀ x ∈ χ.source, Function.Bijective (coordinateDifferential χ x) := fun x hx =>
      bijective_coordinateDifferential_of_preservesAt
        ((c t).complexStructure.preservesAt_chart χ (chart_mem_atlas ℂ y) x hx)
    have hsm := (hΩ y hyc).1
    rw [← χ.left_inv hy] at hsm
    obtain ⟨O, hO, hOm, hOt, hA⟩ := hsm.contDiffOn_coordinate hs hb (χ.map_source hy)
    let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := coordinateDifferential χ y
    have h := ((hA.contDiffAt (hO.mem_nhds hOm)).differentiableAt (by simp)).comp t
      (f := fun τ => (τ, χ y)) (differentiableAt_id.prodMk (differentiableAt_const _))
    refine (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ ℂ).flip d).differentiableAt
      |>.comp t h).congr_of_eventuallyEq (.of_forall fun τ => ContinuousLinearMap.ext fun u => ?_)
    have hu := (mfderiv_symm_coordinateDifferential hs hb (χ.map_source hy)).2
    show Ω τ y u =
      Ω τ (χ.symm (χ y)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) χ.symm (χ y) (coordinateDifferential χ y u))
    rw [χ.left_inv hy] at hu ⊢
    rw [hu]
  set g : T.surface.carrier → ℂ := fun x => Ω t x (V x)
  have hdt : ∀ s, fderiv ℝ J (t, s) (1, 0) =
      deriv (fun τ => (Ω τ (γ s) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) t
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ)) := by
    intro s
    have h1 := ((hJ s).self_of_nhds.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (f := fun τ => (τ, s)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    let v₀ : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ)
    exact h1.unique ((ContinuousLinearMap.apply ℝ ℂ v₀).hasFDerivAt.comp_hasDerivAt t
      (hdiff (γ s) (hr (mem_range_self s))).hasDerivAt)
  have hcD : Continuous fun s => formVariation Ω t V (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ)) :=
    (isHolomorphicFormOn_formVariation hΩ hV).continuous_velocity
      (c t).complexStructure.hasRegularCharts (c t).complexStructure.contMDiffOn_chart
      (isOpen_compl_points (c t)) hγ hr
  have hcJ : Continuous fun s => fderiv ℝ J (t, s) (1, 0) := continuous_iff_continuousAt.2 fun s =>
    ((((hJ s).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      continuousAt_const).comp (Continuous.prodMk_right t).continuousAt
  have hcg : Continuous fun s => coordinateDifferential g (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ)) := by
    refine (hcD.sub hcJ).congr fun s => ?_
    show _ - fderiv ℝ J (t, s) (1, 0) = _
    rw [hdt]
    exact add_sub_cancel_left _ _
  have hgd : ∀ s, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g (γ s) := by
    intro s
    let χ : OpenPartialHomeomorph T.surface.carrier ℂ := chartAt ℂ (γ s)
    have hs : γ s ∈ χ.source := mem_chart_source ℂ (γ s)
    obtain ⟨W, G, -, hyW, -, -, hmain⟩ := exists_coefficient_formVariation
      (hΩ _ (hr (mem_range_self s))) hV
      (IsManifold.chart_mem_maximalAtlas (M := (c t).complexStructure.Curve) (γ s))
      ((c t).complexStructure.contMDiffOn_chart χ (chart_mem_atlas ℂ (γ s))) hs
      (hr (mem_range_self s))
    have h := (hmain _ hyW).1
    have hl : χ.symm (χ (γ s)) = γ s := χ.left_inv hs
    exact hl ▸ h
  have h0 := pathIntegral_differential_loop hγ hper hgd hcg
  have hsplit : pathIntegral (formVariation Ω t V) γ =
      (∫ s in (0 : ℝ)..1, fderiv ℝ J (t, s) (1, 0)) +
        pathIntegral (fun y => coordinateDifferential g y) γ := by
    refine (intervalIntegral.integral_congr fun s _ => ?_).trans
      (intervalIntegral.integral_add (hcJ.intervalIntegrable 0 1) (hcg.intervalIntegrable 0 1))
    rw [hdt]
    rfl
  rw [hsplit, h0, add_zero]

/-- **The principal parts of the variation** at the points are those of `d (f ℓ)`. -/
theorem exists_isFormExpansion_formVariation (hc : PointedCurve.IsSmoothPath c)
    (i : PointIndex T m) (hΩ : IsHolomorphicFamilyNear c Ω t ((c t).point i))
    (hV : PointedCurve.IsMotion c t V ℓ)
    {F : LaurentSeries ℂ}
    (hF : IsFormExpansion (Ω t) ((c t).insertion.coord i) F) :
    ∃ d, IsFormExpansion (formVariation Ω t V) ((c t).insertion.coord i) d ∧
      ∀ k < 0, d.coeff k = ((k + 1 : ℤ) : ℂ) * (F * ℓ i).coeff (k + 1) := by
  let := (c t).complexStructure.chartedSpace
  have := (c t).complexStructure.isRiemannSurface
  set e : OpenPartialHomeomorph T.surface.carrier ℂ := (c t).insertion.coord i
  set x := (c t).point i
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (c t).complexStructure.Curve :=
    ((c t).insertion.2 i).1
  have hx : x ∈ e.source := ((c t).insertion.2 i).2.1
  have hex : e x = 0 := ((c t).insertion.2 i).2.2
  have hes := (c t).contMDiffOn_coord i
  obtain ⟨U, hU, hdom, hsm⟩ := hc.2 t i
  have hz : PointedCurve.IsCoordinateFamilyAt c (fun τ => (c τ).coord i) t x := by
    refine ⟨U, hU, hsm, fun τ y hy => ?_, bijective_coordinateDifferential_of_preservesAt
      ((c t).preservesAt_coord hx)⟩
    exact ((contMDiffOn_of_mem_maximalAtlas ((c τ).insertion.2 i).1).contMDiffAt
      (((c τ).insertion.coord i).open_source.mem_nhds (hdom (τ, y) hy))).mdifferentiableAt (by simp)
  obtain ⟨W, h, f, hW, hxW, hWt, hh, hf, hval, hmain⟩ :=
    exists_formVariation_coefficient hΩ hz hem hes hx
  rw [hex] at hxW
  have ht : Tendsto e (𝓝[≠] x) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hex ▸ (e.continuousAt hx).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hx), self_mem_nhdsWithin]
      with y hy (hyx : y ≠ x) h
    exact hyx (e.injOn hy hx (h.trans hex.symm))
  have hy : ∀ᶠ y in 𝓝[≠] x, y ∈ e.source ∧ e y ∈ W :=
    (eventually_nhdsWithin_of_eventually_nhds (e.open_source.mem_nhds hx)).and
      (ht.eventually (eventually_nhdsWithin_of_eventually_nhds (hW.mem_nhds hxW)))
  obtain ⟨ff, hff, -⟩ := exists_isExpansionAtZero_of_analyticAt (hf.analyticAt (hW.mem_nhds hxW))
  have hfexp : IsFormExpansion (Ω t) e ff := by
    refine ⟨f, hff, ?_⟩
    rw [symm_zero_eq hx hex]
    filter_upwards [hy] with y ⟨hys, hyW⟩ u
    have h := hval (e y) hyW u
    rwa [e.left_inv hys] at h
  obtain rfl := hF.unique (c t).complexStructure.hasRegularCharts hem (hex ▸ e.map_source hx) hfexp
  set v : ℂ → ℂ :=
    fun s => PointedCurve.flowSpeed (fun τ => (c τ).coord i) t V ((c t).coordInv i s)
  have hv : (ℓ i).IsExpansionAtZero v := hV.2 i
  obtain ⟨dd, hdd, hddc⟩ := (hff.mul_series hv).deriv_series
  obtain ⟨hc', hhc, hhc0⟩ := exists_isExpansionAtZero_of_analyticAt
    (hh.analyticAt (hW.mem_nhds hxW))
  refine ⟨hc' + dd, ⟨h + deriv (f * v), hhc.add_series hdd, ?_⟩, fun k hk => ?_⟩
  · rw [symm_zero_eq hx hex]
    filter_upwards [hy, ht.eventually hv.meromorphicAt.eventually_analyticAt]
      with y ⟨hys, hyW⟩ hyv u
    have h := (hmain V v (e y) hyW hyv.differentiableAt EventuallyEq.rfl).2
    rw [e.left_inv hys] at h
    exact h u
  · rw [HahnSeries.coeff_add, hhc0 k hk, zero_add, hddc]

end FarTopology.ConformalBlocks

end
