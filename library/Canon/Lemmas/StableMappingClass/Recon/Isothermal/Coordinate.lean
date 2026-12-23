/-
Isothermal coordinates of a metric on an oriented surface.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Coordinates
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Forms
import Canon.Lemmas.StableMappingClass.Recon.Structures.Metric
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Isothermal coordinates

The tangent plane at each point of an oriented surface is read in `ℂ` by the preferred chart and,
where this reverses the orientation, a conjugation.  A complex function is isothermal for a metric
at a point when its differential there is positive and induces a multiple of the metric.  A family
of metrics has isothermal coordinates near each point, continuous in the parameter with their
derivatives.

## Main definitions

* `StableMappingClass.Recon.orientedModel`: the reading of a tangent plane in `ℂ`.
* `StableMappingClass.Recon.IsIsothermalAt`: isothermal functions.
* `StableMappingClass.Recon.IsIsothermalChart`: isothermal coordinates.

## Main results

* `StableMappingClass.Recon.exists_isothermalChart_family`: the local coordinates.
-/

noncomputable section

open Complex Set Filter Topology Function
open StableMappingClass.Moduli (wirtinger wirtingerBar det_fderiv fderiv_apply_eq
  map_nhds_eq_of_normSq_lt)
open scoped ComplexConjugate Manifold ContDiff

namespace StableMappingClass.Recon

/-- The plane as the complex numbers. -/
def planeToComplex : Plane ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The sign of the orientation against the preferred chart at the point. -/
def chartSign (x : X) : ℝ :=
  o.sign ((Manifold.Orientation.euclidean 2).toFun (0 : Plane)) x

/-- The tangent plane read in `ℂ` so that the orientation is that of `ℂ`. -/
def orientedModel (x : X) : Plane ≃L[ℝ] ℂ :=
  if chartSign o x = 1 then planeToComplex else planeToComplex.trans conjCLE

/-- The determinant of a map of the planes read in `ℂ` at two points. -/
theorem det_model_comp {X' : Type*} [TopologicalSpace X'] [ChartedSpace Plane X']
    [IsManifold (𝓡 2) ∞ X'] {o' : Manifold.Orientation (𝓡 2) X'} (x : X) (x' : X')
    (S : Plane →L[ℝ] Plane) :
    (((orientedModel o x : Plane →L[ℝ] ℂ).comp S).comp
        ((orientedModel o' x').symm : ℂ →L[ℝ] Plane)).det =
      chartSign o x * chartSign o' x' * S.det := by
  set L : ℂ →L[ℝ] ℂ := ((planeToComplex : Plane →L[ℝ] ℂ).comp S).comp
    (planeToComplex.symm : ℂ →L[ℝ] Plane)
  have hL : L.det = S.det := LinearMap.det_conj (S : Plane →ₗ[ℝ] Plane) planeToComplex.toLinearEquiv
  have hJ : (conjCLE : ℂ →L[ℝ] ℂ).det = -1 := det_conjAe
  have hmul : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
    LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) B
  have hsign : chartSign o x = 1 ∨ chartSign o x = -1 := by
    unfold chartSign Manifold.Orientation.sign
    split_ifs <;> simp
  have hsign' : chartSign o' x' = 1 ∨ chartSign o' x' = -1 := by
    unfold chartSign Manifold.Orientation.sign
    split_ifs <;> simp
  rcases hsign with h | h <;> rcases hsign' with h' | h' <;>
    rw [orientedModel, orientedModel, h, h']
  · simp only [↓reduceIte, one_mul]
    exact hL
  · rw [if_pos rfl, if_neg (by norm_num)]
    change (L.comp (conjCLE : ℂ →L[ℝ] ℂ)).det = _
    rw [hmul, hJ, hL]; ring
  · rw [if_neg (by norm_num), if_pos rfl]
    change ((conjCLE : ℂ →L[ℝ] ℂ).comp L).det = _
    rw [hmul, hJ, hL]; ring
  · rw [if_neg (by norm_num)]
    change ((conjCLE : ℂ →L[ℝ] ℂ).comp (L.comp (conjCLE : ℂ →L[ℝ] ℂ))).det = _
    rw [hmul, hmul, hJ, hL]; ring

/-- The derivative of the inverse of the preferred chart at `x₀`, read in `ℂ` at both points. -/
def modelTransfer (x₀ : X) (z : Plane) : ℂ →L[ℝ] ℂ :=
  ((orientedModel o ((extChartAt (𝓡 2) x₀).symm z) : Plane →L[ℝ] ℂ).comp
    (planeDeriv (extChartAt (𝓡 2) x₀).symm z)).comp ((orientedModel o x₀).symm : ℂ →L[ℝ] Plane)

/-- Near `x₀` it is positive. -/
theorem eventually_det_modelTransfer_pos (x₀ : X) :
    ∀ᶠ z in 𝓝 (extChartAt (𝓡 2) x₀ x₀),
      z ∈ (extChartAt (𝓡 2) x₀).target ∧ 0 < (modelTransfer o x₀ z).det := by
  set φ := extChartAt (𝓡 2) x₀
  have hev : ∀ᶠ z in 𝓝 (φ x₀), 0 < chartSign o (φ.symm z) * chartSign o x₀ *
      (tangentCoordChange (𝓡 2) (φ.symm z) x₀ (φ.symm z)).det := by
    have h := o.eventually_sign_mul_det_pos
      ((Manifold.Orientation.euclidean 2).toFun (0 : Plane)) x₀
    rw [← extChartAt_to_inv (I := 𝓡 2) x₀] at h
    have hc : Tendsto φ.symm (𝓝 (φ x₀)) (𝓝 (φ.symm (φ x₀))) := continuousAt_extChartAt_symm x₀
    have h' := hc.eventually h
    simpa only [chartSign, φ, extChartAt_to_inv] using h'
  filter_upwards [hev, extChartAt_target_mem_nhds x₀] with z hz hzt
  refine ⟨hzt, ?_⟩
  set x := φ.symm z
  have hsrc : x ∈ (chartAt Plane x₀).source := extChartAt_source (𝓡 2) x₀ ▸ φ.map_target hzt
  have hA : planeDeriv φ x = tangentCoordChange (𝓡 2) x x₀ x :=
    mfderiv_chartAt_eq_tangentCoordChange hsrc
  have hcomp : (planeDeriv φ x).comp (planeDeriv φ.symm z) = ContinuousLinearMap.id ℝ Plane := by
    have h1 : planeDeriv (φ ∘ φ.symm) z = (planeDeriv φ x).comp (planeDeriv φ.symm z) :=
      mfderiv_comp z (mdifferentiableAt_extChartAt hsrc) (mdifferentiableAt_extChartAt_symm x₀ hzt)
    rw [← h1]
    have heq : φ ∘ φ.symm =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hzt] with w hw
      exact φ.right_inv hw
    exact heq.mfderiv_eq.trans mfderiv_id
  have hmul : (planeDeriv φ x).det * (planeDeriv φ.symm z).det = 1 := by
    have := congrArg ContinuousLinearMap.det hcomp
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
  rw [modelTransfer, det_model_comp]
  rw [← hA] at hz
  have hpos : 0 < (planeDeriv φ.symm z).det ^ 2 :=
    pow_two_pos_of_ne_zero (right_ne_zero_of_mul_eq_one hmul)
  nlinarith [mul_pos hz hpos]

/-- The metric at a point as a form on `ℂ`. -/
def orientedForm (g : MetricField X) (x : X) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (g x).bilinearComp ((orientedModel o x).symm : ℂ →L[ℝ] Plane)
    ((orientedModel o x).symm : ℂ →L[ℝ] Plane)

/-- The differential of a complex function at a point, read on `ℂ`. -/
def coordDeriv (F : X → ℂ) (x : X) : ℂ →L[ℝ] ℂ :=
  (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F x).comp ((orientedModel o x).symm : ℂ →L[ℝ] Plane)

/-- A complex function is isothermal at a point for a metric when its differential there is
positive and induces a positive multiple of the metric. -/
def IsIsothermalAt (g : MetricField X) (F : X → ℂ) (x : X) : Prop :=
  MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) F x ∧ 0 < (coordDeriv o F x).det ∧
    ∃ c > 0, ∀ u v, orientedForm o g x u v =
      c * (conj (coordDeriv o F x u) * coordDeriv o F x v).re

/-- The differential of an isothermal function. -/
theorem IsIsothermalAt.exists_coordDeriv_eq {o : Manifold.Orientation (𝓡 2) X} {g : MetricField X}
    {F : X → ℂ} {x : X} (h : IsIsothermalAt o g F x) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v, coordDeriv o F x v =
      a * (v + formDilatation (orientedForm o g x) * conj v) := by
  obtain ⟨-, hdet, c, hc, hform⟩ := h
  exact exists_eq_mul_shear hdet hc hform

/-- A coordinate is isothermal when it is continuously differentiable and isothermal at each of
its points. -/
structure IsIsothermalChart (g : MetricField X) (e : OpenPartialHomeomorph X ℂ) : Prop where
  /-- The coordinate is continuously differentiable. -/
  contMDiffOn : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) 1 e e.source
  /-- It is isothermal at each of its points. -/
  isIsothermalAt : ∀ x ∈ e.source, IsIsothermalAt o g e x

variable {U : Set P} {g : P → MetricField X}

/-- The form of a family in the chart at `x₀`, on `ℂ`. -/
def formInChart (g : P → MetricField X) (x₀ : X) (w : P × ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (metricInChart (g w.1) x₀ ((orientedModel o x₀).symm w.2)).bilinearComp
    ((orientedModel o x₀).symm : ℂ →L[ℝ] Plane) ((orientedModel o x₀).symm : ℂ →L[ℝ] Plane)

set_option maxSynthPendingDepth 3 in
/-- A bilinear form read through a linear map varies smoothly with it. -/
theorem contDiff_bilinearComp_left (L : ℂ →L[ℝ] Plane) :
    ContDiff ℝ ∞ fun G : Plane →L[ℝ] Plane →L[ℝ] ℝ => G.bilinearComp L L := by
  have h1 : ContDiff ℝ ∞ fun G : Plane →L[ℝ] Plane →L[ℝ] ℝ => (G.comp L).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ ℂ Plane ℝ).toContinuousLinearEquiv.contDiff.comp
      (contDiff_id.clm_comp contDiff_const)
  exact (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ).toContinuousLinearEquiv.contDiff.comp
    (h1.clm_comp contDiff_const)

/-- A function read as `G` in the oriented chart at `x₀` has the differential of `G`, once the
tangent planes are transferred. -/
theorem coordDeriv_comp_modelTransfer (x₀ : X) {x : X} (hx : x ∈ (chartAt Plane x₀).source)
    {f : X → ℂ} {G : ℂ → ℂ} (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f x)
    (hG : DifferentiableAt ℝ G (orientedModel o x₀ (extChartAt (𝓡 2) x₀ x)))
    (h : f ∘ (extChartAt (𝓡 2) x₀).symm =ᶠ[𝓝 (extChartAt (𝓡 2) x₀ x)] G ∘ orientedModel o x₀) :
    (coordDeriv o f x).comp (modelTransfer o x₀ (extChartAt (𝓡 2) x₀ x)) =
      fderiv ℝ G (orientedModel o x₀ (extChartAt (𝓡 2) x₀ x)) := by
  set φ := extChartAt (𝓡 2) x₀
  set τ := orientedModel o x₀
  have hxs : x ∈ φ.source := (extChartAt_source (𝓡 2) x₀).symm ▸ hx
  have hxφ : φ.symm (φ x) = x := φ.left_inv hxs
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (f ∘ φ.symm) (φ x) =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f (φ.symm (φ x))).comp (planeDeriv φ.symm (φ x)) :=
    mfderiv_comp _ (hxφ.symm ▸ hf) (mdifferentiableAt_extChartAt_symm x₀ (φ.map_source hxs))
  have h3 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (f ∘ φ.symm) (φ x) =
      (fderiv ℝ G (τ (φ x))).comp (τ : Plane →L[ℝ] ℂ) := by
    rw [h.mfderiv_eq, mfderiv_eq_fderiv]
    exact (hG.hasFDerivAt.comp (φ x) τ.hasFDerivAt).fderiv
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f (φ.symm (φ x)) (planeDeriv φ.symm (φ x) (τ.symm v)) =
      fderiv ℝ G (τ (φ x)) (τ (τ.symm v)) :=
    ContinuousLinearMap.ext_iff.1 (h1.symm.trans h3) (τ.symm v)
  rw [τ.apply_symm_apply] at h4
  rw [hxφ] at h4
  change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f x ((orientedModel o x).symm
    (orientedModel o (φ.symm (φ x)) (planeDeriv φ.symm (φ x) (τ.symm v)))) = _
  rw [hxφ, (orientedModel o x).symm_apply_apply]
  exact h4

/-- **Isothermal coordinates of a family near a point, continuous in the parameter.** -/
theorem exists_isothermalChart_family (hU : IsOpen U) (hg : IsMetricFamilyOn U g) {p₀ : P}
    (hp₀ : p₀ ∈ U) (x₀ : X) :
    ∃ (U' : Set P) (N : Set X) (F : P → X → ℂ), U' ∈ 𝓝 p₀ ∧ U' ⊆ U ∧ IsOpen N ∧ x₀ ∈ N ∧
      N ⊆ (chartAt Plane x₀).source ∧
      (∀ p ∈ U', ∃ e : OpenPartialHomeomorph X ℂ,
        e.source = N ∧ EqOn e (F p) N ∧ IsIsothermalChart o (g p) e) ∧
      ContinuousOn (fun w : P × X => F w.1 w.2) (U' ×ˢ N) ∧
      ContinuousOn (fun w : P × Plane => fderiv ℝ (F w.1 ∘ (extChartAt (𝓡 2) x₀).symm) w.2)
        (U' ×ˢ (extChartAt (𝓡 2) x₀ '' N)) := by
  obtain ⟨T, hT, hTo, hT₀⟩ := eventually_nhds_iff.1 (eventually_det_modelTransfer_pos o x₀)
  set φ := extChartAt (𝓡 2) x₀
  set τ := orientedModel o x₀
  let W : Set (P × ℂ) := U ×ˢ (τ.symm ⁻¹' T)
  have hW : IsOpen W := hU.prod (hTo.preimage τ.symm.continuous)
  have hB : ∀ w ∈ W, (∀ u v, formInChart o g x₀ w u v = formInChart o g x₀ w v u) ∧
      ∀ v, v ≠ 0 → 0 < formInChart o g x₀ w v v := fun w hw => by
    have hzd := (hT _ hw.2).2
    refine ⟨fun u v => hg.symm _ hw.1 _ _ _, fun v hv => hg.pos _ hw.1 _ _ fun h => hv ?_⟩
    have hinj := (LinearMap.equivOfDetNeZero (modelTransfer o x₀ (τ.symm w.2) : ℂ →ₗ[ℝ] ℂ)
      hzd.ne').injective
    refine hinj ?_
    rw [map_zero]
    change orientedModel o _ _ = 0
    exact (congrArg _ h).trans (map_zero _)
  let ν : P × ℂ → ℂ := fun w => formDilatation (formInChart o g x₀ w)
  have hν : ContDiffOn ℝ ∞ ν W := by
    have h1 : ContDiffOn ℝ ∞ (fun w : P × ℂ => (w.1, τ.symm w.2)) W :=
      (contDiff_fst.prodMk (τ.symm.contDiff.comp contDiff_snd)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun w : P × ℂ => metricInChart (g w.1) x₀ (τ.symm w.2)) W :=
      ContDiffOn.comp (g := fun v : P × Plane => metricInChart (g v.1) x₀ v.2)
        (f := fun w : P × ℂ => (w.1, τ.symm w.2)) (hg.contDiffOn x₀) h1
        fun w hw => ⟨hw.1, (hT _ hw.2).1⟩
    exact fun w hw => (contDiffAt_formDilatation (hB w hw).1 (hB w hw).2).comp_contDiffWithinAt w
      ((contDiff_bilinearComp_left (τ.symm : ℂ →L[ℝ] Plane)).contDiffAt.comp_contDiffWithinAt w
        (h2 w hw))
  have hlt : ∀ w ∈ W, ‖ν w‖ < 1 := fun w hw =>
    norm_formDilatation_lt_one (hB w hw).1 (hB w hw).2
  obtain ⟨U', B, F, hU', hBo, hzB, hsub, hF, hFc, hDc⟩ := exists_beltrami_coordinates hW hν hlt
    (show (p₀, τ (φ x₀)) ∈ W from ⟨hp₀, by simpa using hT₀⟩)
  let ψ : OpenPartialHomeomorph X ℂ := (chartAt Plane x₀).transHomeomorph τ.toHomeomorph
  let N : Set X := ψ.source ∩ ψ ⁻¹' B
  have hN : IsOpen N := ψ.isOpen_inter_preimage hBo
  have hφN : ∀ x ∈ N, φ x ∈ φ.target ∧ φ.symm (φ x) = x := fun x hx =>
    have h : x ∈ φ.source := (extChartAt_source (𝓡 2) x₀).symm ▸ hx.1
    ⟨φ.map_source h, φ.left_inv h⟩
  have hsub' : U' ⊆ U := fun p hp => (hsub (mk_mem_prod hp hzB)).1
  refine ⟨U', N, fun p x => F p (τ (φ x)), hU', hsub', hN, ⟨mem_chart_source Plane x₀, hzB⟩,
    inter_subset_left, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨hC1, hinj, hspec⟩ := hF p hp
    have hop : IsOpenMap (B.domRestrict (F p)) := by
      refine isOpenMap_iff_nhds_le.2 fun z => ?_
      rw [Set.domRestrict_apply, ← map_nhds_eq_of_normSq_lt hC1.contDiffAt (hspec _ z.2).2,
        ← hBo.nhdsWithin_eq z.2, ← map_nhds_subtype_val z, Filter.map_map]
      rfl
    let e : OpenPartialHomeomorph X ℂ := ψ.trans (OpenPartialHomeomorph.ofContinuousOpenRestrict
      hinj.toPartialEquiv hC1.continuous.continuousOn hop hBo)
    have hs : e.source = N := rfl
    refine ⟨e, hs, fun x _ => rfl, ?_, fun x hx => ?_⟩
    · have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) 1 (fun x => F p (τ (φ x))) N :=
        ((hC1.comp τ.contDiff).contMDiff.comp_contMDiffOn
          ((contMDiffOn_extChartAt (n := (1 : ℕ∞ω))).mono inter_subset_left))
      exact hc
    rw [hs] at hx
    obtain ⟨hφx, hxφ⟩ := hφN x hx
    set z := φ x
    have hzW : (p, τ z) ∈ W := hsub ⟨hp, hx.2⟩
    have hzT : z ∈ T := by simpa [W] using hzW.2
    obtain ⟨heq, hpos⟩ := hspec (τ z) hx.2
    set R := modelTransfer o x₀ z
    set D := coordDeriv o e x
    have hdiff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e x :=
      ((hC1.comp τ.contDiff).differentiable one_ne_zero (φ x)).mdifferentiableAt.comp x
        (mdifferentiableAt_extChartAt hx.1)
    have hDR : D.comp R = fderiv ℝ (F p) (τ z) :=
      coordDeriv_comp_modelTransfer o x₀ hx.1 hdiff ((hC1.differentiable one_ne_zero) _) <| by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hφx] with w hw
        exact congrArg (fun y => F p (τ y)) (φ.right_inv hw)
    have hRdet : 0 < R.det := (hT z hzT).2
    have hDdet : 0 < D.det := by
      have hd : D.det * R.det = (fderiv ℝ (F p) (τ z)).det := by
        rw [← hDR]
        exact (LinearMap.det_comp (D : ℂ →ₗ[ℝ] ℂ) R).symm
      have h0 : 0 < (fderiv ℝ (F p) (τ z)).det := by rw [det_fderiv]; linarith
      exact (mul_pos_iff_of_pos_right hRdet).1 (hd ▸ h0)
    obtain ⟨hT0, hform⟩ := form_eq_scale_mul (hB _ hzW).1 (hB _ hzW).2
    set A := wirtinger (F p) (τ z)
    have hA : A ≠ 0 := fun h => by
      rw [h, map_zero] at hpos
      exact hpos.not_ge (normSq_nonneg _)
    refine ⟨hdiff, hDdet, formTotal (formInChart o g x₀ (p, τ z)) / 4 / normSq A,
      div_pos (by positivity) (normSq_pos.2 hA), fun u v => ?_⟩
    have hsurj := (LinearMap.equivOfDetNeZero (R : ℂ →ₗ[ℝ] ℂ) hRdet.ne').surjective
    obtain ⟨u', hu⟩ := hsurj u
    obtain ⟨v', hv⟩ := hsurj v
    replace hu : R u' = u := hu
    replace hv : R v' = v := hv
    have hlhs : orientedForm o (g p) x u v = formInChart o g x₀ (p, τ z) u' v' := by
      rw [← hu, ← hv]
      have hxφ' : (extChartAt (𝓡 2) x₀).symm z = x := hxφ
      simp only [R, hxφ', orientedForm, formInChart, modelTransfer, metricInChart, pullbackField,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, show τ = orientedModel o x₀ from rfl,
        ContinuousLinearEquiv.symm_apply_apply]
    have hrhs : ∀ w, D (R w) = A * (w + ν (p, τ z) * conj w) := fun w => by
      rw [← ContinuousLinearMap.comp_apply, hDR, fderiv_apply_eq, heq]
      ring
    rw [hlhs, hform, ← hu, ← hv, hrhs, hrhs, map_mul, mul_mul_mul_comm,
      ← normSq_eq_conj_mul_self, re_ofReal_mul]
    field_simp [(normSq_pos.2 hA).ne']
    simp only [ν]
    ring_nf
  · have hc : ContinuousOn (fun w : P × X => (w.1, τ (φ w.2))) (U' ×ˢ N) :=
      continuousOn_fst.prodMk (τ.continuous.comp_continuousOn
        ((continuousOn_extChartAt x₀).comp continuousOn_snd fun w hw =>
          (extChartAt_source (𝓡 2) x₀).symm ▸ hw.2.1))
    exact ContinuousOn.comp (g := fun v : P × ℂ => F v.1 v.2)
      (f := fun w : P × X => (w.1, τ (φ w.2))) hFc hc fun w hw => ⟨hw.1, hw.2.2⟩
  · have hm : MapsTo (fun w : P × Plane => (w.1, τ w.2)) (U' ×ˢ (φ '' N)) (U' ×ˢ B) := by
      rintro ⟨p, _⟩ ⟨hp, x, hx, rfl⟩
      exact ⟨hp, hx.2⟩
    have hc : ContinuousOn (fun w : P × Plane =>
        (fderiv ℝ (F w.1) (τ w.2)).comp (τ : Plane →L[ℝ] ℂ)) (U' ×ˢ (φ '' N)) :=
      (ContinuousOn.comp (g := fun v : P × ℂ => fderiv ℝ (F v.1) v.2)
        (f := fun w : P × Plane => (w.1, τ w.2)) hDc
        (continuous_fst.prodMk (τ.continuous.comp continuous_snd)).continuousOn hm).clm_comp
        continuousOn_const
    refine hc.congr ?_
    rintro ⟨p, _⟩ ⟨hp, x, hx, rfl⟩
    have heq : (fun y => F p (τ (φ y))) ∘ φ.symm =ᶠ[𝓝 (φ x)] F p ∘ τ := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (hφN x hx).1] with w hw
      exact congrArg (fun y => F p (τ y)) (φ.right_inv hw)
    change fderiv ℝ ((fun y => F p (τ (φ y))) ∘ φ.symm) (φ x) = _
    rw [heq.fderiv_eq]
    exact (((hF p hp).1.differentiable one_ne_zero (τ (φ x))).hasFDerivAt.comp (φ x)
      τ.hasFDerivAt).fderiv

end StableMappingClass.Recon
