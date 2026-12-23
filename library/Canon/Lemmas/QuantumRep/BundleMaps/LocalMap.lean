/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Horizontal

/-!
# Local maps of circle bundles with connection

A map of degree `k` between circle bundles turns by `cᵏ` when the circle bundle is turned by `c`. If
a smooth map of the bases takes the curvature of the second bundle back to `k` times that of the
first, it is near every point covered by a map of degree `k` that takes the connection form back to
`k` times the first one. Such a map is given by a local section and the map to which it is taken.

## Main definition

* `QuantumRep.BundleMaps.IsLocalBundleMap`: these pairs.

## Main results

* `QuantumRep.BundleMaps.exists_isLocalBundleMap`: existence near every point.
* `QuantumRep.BundleMaps.IsLocalBundleMap.exists_angle`: horizontal curves go to horizontal curves.
* `QuantumRep.BundleMaps.contMDiff_of_isLocalBundleMap`: maps that are given by such pairs.
-/

open FurtherTheory.Faithful Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace QuantumRep.BundleMaps

/-- A smooth one-form with a symmetric derivative is near a point the differential of a smooth
function. -/
theorem exists_eventually_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : V → V →L[ℝ] ℝ} {y : V} (hβ : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ β z)
    (hs : ∀ᶠ z in 𝓝 y, ∀ v w, fderiv ℝ β z v w = fderiv ℝ β z w v) :
    ∃ f : V → ℝ, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z ∧ HasFDerivAt f (β z) z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hβ.and hs)
  obtain ⟨f, hf⟩ := (convex_ball y r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball
    (fun z hz => ((hball z hz).1.differentiableAt (by simp)).differentiableWithinAt)
    fun z hz => (hball z hz).2
  refine ⟨f, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y hr] with z hz
  refine ⟨ContDiffOn.contDiffAt (s := Metric.ball y r) ?_ (Metric.isOpen_ball.mem_nhds hz), hf z hz⟩
  rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
  exact ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt, fun z hz =>
    (hball z hz).1.contDiffWithinAt.congr (fun w hw => (hf w hw).fderiv) (hf z hz).fderiv⟩

variable {E F P M E' F' P' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace P'] [ChartedSpace F' P']
  [TopologicalSpace M'] [ChartedSpace E' M']
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  {π' : P' → M'} {θ' : Π p : P', TangentSpace 𝓘(ℝ, F') p →L[ℝ] ℝ} {ψ : M → M'} {k : ℕ}

variable (E π θ π' θ' ψ k) in
/-- Smooth at `x`, the map `σ` is a section there and `τ` a map over `ψ`, and `τ` takes the
connection form back to `k` times the form to which `σ` takes it back. -/
structure IsLocalBundleMap (σ : M → P) (τ : M → P') (x : M) : Prop where
  contMDiffAt_section : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ σ x
  contMDiffAt_map : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F') ∞ τ x
  proj_section : π (σ x) = x
  proj_map : π' (τ x) = ψ x
  form_eq : ∀ v : TangentSpace 𝓘(ℝ, E) x,
    θ' (τ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') τ x v) = k * θ (σ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x v)

variable [IsManifold 𝓘(ℝ, F) ∞ P] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F') ∞ P']
  [MulAction Circle P] [MulAction Circle P'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E') ∞ M'] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F']
  (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  (h' : IsCircleConnection (E := E') (fun (t : ℝ) (p : P') => Circle.exp t • p) π' θ')
include h h'

/-- **Local maps of circle bundles** over a map that takes the curvature to a multiple. -/
theorem exists_isLocalBundleMap [T2Space P] [T2Space P'] (hπ : Function.Surjective π)
    (hπ' : Function.Surjective π')
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    {Ω' : Π m : M', TangentSpace 𝓘(ℝ, E') m → TangentSpace 𝓘(ℝ, E') m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    (hΩ' : HasCurvatureForm 𝓘(ℝ, F') θ' fun p v w =>
      Ω' (π' p) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E') π' p v) (mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E') π' p w))
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ψ)
    (hψΩ : ∀ m v w, Ω' (ψ m) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ m v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ m w) = k * Ω m v w) (m : M) :
    ∃ (σ : M → P) (τ : M → P'), ∀ᶠ x in 𝓝 m, IsLocalBundleMap E π θ π' θ' ψ k σ τ x := by
  obtain ⟨p, rfl⟩ := hπ m
  obtain ⟨p', hp'⟩ := hπ' (ψ (π p))
  obtain ⟨σ, -, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h.contMDiff_proj (h.surjective_proj p)
  obtain ⟨σ', -, hσ', hπσ'⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h'.contMDiff_proj (h'.surjective_proj p')
  rw [hp'] at hσ' hπσ'
  have hψt : Tendsto ψ (𝓝 (π p)) (𝓝 (ψ (π p))) := hψ.continuous.tendsto _
  set c := chartAt E (π p)
  have hcx : π p ∈ c.source := mem_chart_source E (π p)
  have hct : Tendsto c.symm (𝓝 (c (π p))) (𝓝 (π p)) := by
    have := c.continuousAt_symm (c.map_source hcx)
    rwa [ContinuousAt, c.left_inv hcx] at this
  have hcs : ∀ᶠ z in 𝓝 (c (π p)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hcx)] with z hz
    exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have hτ : ∀ᶠ x in 𝓝 (π p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F') ∞ (σ' ∘ ψ) x := by
    filter_upwards [hψt.eventually hσ'] with x hx
    exact hx.comp x hψ.contMDiffAt
  have h1 : ∀ᶠ z in 𝓝 (c (π p)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (σ ∘ c.symm) z := by
    filter_upwards [hct.eventually hσ, hcs] with z hz hz'
    exact hz.comp z hz'
  have h2 : ∀ᶠ z in 𝓝 (c (π p)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F') ∞ ((σ' ∘ ψ) ∘ c.symm) z := by
    filter_upwards [hct.eventually hτ, hcs] with z hz hz'
    exact hz.comp z hz'
  -- the form by which the map `σ' ∘ ψ` has to be corrected is closed
  obtain ⟨f, hf⟩ := exists_eventually_hasFDerivAt (y := c (π p))
    (β := fun z => (k : ℝ) • pullForm θ (σ ∘ c.symm) z - pullForm θ' ((σ' ∘ ψ) ∘ c.symm) z) (by
      filter_upwards [h1.eventually_nhds, h2.eventually_nhds] with z hz hz'
      exact ((contDiffAt_pullForm h.contMDiff_form hz).const_smul (k : ℝ)).sub
        (contDiffAt_pullForm h'.contMDiff_form hz')) (by
      filter_upwards [h1.eventually_nhds, h2.eventually_nhds, hcs, (hct.eventually
        hπσ).eventually_nhds, (hct.eventually (hψt.eventually hπσ')).eventually_nhds] with z hz1 hz2
          hz3 hz4 hz5 v w
      have hd := hz3.mdifferentiableAt (by simp)
      have h4 : π ∘ σ ∘ c.symm =ᶠ[𝓝 z] c.symm := hz4
      have h5 : π' ∘ (σ' ∘ ψ) ∘ c.symm =ᶠ[𝓝 z] ψ ∘ c.symm := hz5
      have e1 := fderiv_pullForm_sub_of_map h.contMDiff_form hΩ hz1 v w
      have e2 := fderiv_pullForm_sub_of_map h'.contMDiff_form hΩ' hz2 v w
      rw [pullTwoForm_proj (h.contMDiff_proj.mdifferentiableAt (by simp))
        (hz1.self_of_nhds.mdifferentiableAt (by simp)), pullTwoForm_congr h4] at e1
      rw [pullTwoForm_proj (h'.contMDiff_proj.mdifferentiableAt (by simp))
        (hz2.self_of_nhds.mdifferentiableAt (by simp)), pullTwoForm_congr h5, pullTwoForm,
        ((hψ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hd.hasMFDerivAt).mfderiv] at e2
      have e3 := e2.trans (congrArg (-(2 * Real.pi) * ·) (hψΩ (c.symm z) _ _))
      have e4 := (contDiffAt_pullForm h.contMDiff_form hz1).differentiableAt (by simp)
      have e5 := (contDiffAt_pullForm h'.contMDiff_form hz2).differentiableAt (by simp)
      rw [fderiv_fun_sub (e4.fun_const_smul (k : ℝ)) e5, fderiv_fun_const_smul e4]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      rw [pullTwoForm] at e1
      linear_combination (k : ℝ) * e1 - e3)
  have hcc : Tendsto c (𝓝 (π p)) (𝓝 (c (π p))) := c.continuousAt hcx
  refine ⟨σ, fun x => Circle.exp (f (c x)) • σ' (ψ x), ?_⟩
  filter_upwards [hσ, hτ, hcc.eventually hf, c.open_source.mem_nhds hcx, hπσ,
    hψt.eventually hπσ'] with x hx1 hx3 hx5 hx6 hx7 hx8
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx6)
  have hfc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => f (c x)) x := hx5.1.contMDiffAt.comp x hc
  refine ⟨hx1, h'.contMDiff_rotation.contMDiffAt.comp x (hfc.prodMk hx3), hx7,
    (h'.proj_smul _ _).trans hx8, fun v => ?_⟩
  have h6 := h'.form_smul (hfc.mdifferentiableAt (by simp)) (hx3.mdifferentiableAt (by simp)) v
  have h7 := (hx5.2.hasMFDerivAt.comp x (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h8 : (id (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ c) x v) : ℝ) = _ :=
    (DFunLike.congr_fun h7 v).trans (congrArg₂ (fun a b => (k : ℝ) * a - b)
      (pullForm_comp_chart_symm (θ := θ) hx6 (hx1.mdifferentiableAt (by simp)) v)
      (pullForm_comp_chart_symm (θ := θ') hx6 (hx3.mdifferentiableAt (by simp)) v))
  exact (h6.trans (congrArg (· + _) h8)).trans (sub_add_cancel _ _)

omit [IsManifold 𝓘(ℝ, F) ∞ P] [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E') ∞ M']
  [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F'] h in
/-- A rotation of a local map is a local map. -/
theorem IsLocalBundleMap.smul {σ : M → P} {τ : M → P'} {x : M}
    (hp : IsLocalBundleMap E π θ π' θ' ψ k σ τ x) (c : Circle) :
    IsLocalBundleMap E π θ π' θ' ψ k σ (fun x => c • τ x) x := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  refine ⟨hp.contMDiffAt_section, (h'.contMDiff_smul _).contMDiffAt.comp x hp.contMDiffAt_map,
    hp.proj_section, (h'.proj_smul _ _).trans hp.proj_map, fun v => ?_⟩
  have h1 := h'.form_smul (a := fun _ : M => t) (mdifferentiableAt_const (I := 𝓘(ℝ, E)))
    (hp.contMDiffAt_map.mdifferentiableAt (by simp)) v
  rw [mfderiv_const] at h1
  exact (h1.trans (zero_add _)).trans (hp.form_eq v)

variable (hd : finrank ℝ F = finrank ℝ E + 1)
include hd

/-- **Horizontal curves go to horizontal curves**: the angle of a horizontal curve with the local
map is `k` times the angle below, up to a constant. -/
theorem IsLocalBundleMap.exists_angle (hd' : finrank ℝ F' = finrank ℝ E' + 1) {σ : M → P}
    {τ : M → P'} {q : ℝ → P} {q' : ℝ → P'} {t : ℝ}
    (hp : ∀ᶠ x in 𝓝 (π (q t)), IsLocalBundleMap E π θ π' θ' ψ k σ τ x)
    (hq : ∀ᶠ s in 𝓝 t, IsHorizontalAt 𝓘(ℝ, F) θ q s)
    (hq' : ∀ᶠ s in 𝓝 t, IsHorizontalAt 𝓘(ℝ, F') θ' q' s)
    (hqq' : ∀ᶠ s in 𝓝 t, π' (q' s) = ψ (π (q s))) :
    ∃ (a : ℝ → ℝ) (r : ℝ), ∀ᶠ s in 𝓝 t, Circle.exp (a s) • σ (π (q s)) = q s ∧
      Circle.exp (r + k * a s) • τ (π (q s)) = q' s := by
  have hΓ : ∀ᶠ s in 𝓝 t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun s => π (q s)) s :=
    hq.mono fun s hs => (h.contMDiff_proj.mdifferentiableAt (by simp)).comp s hs.1
  have hpΓ := hΓ.self_of_nhds.continuousAt.eventually hp
  obtain ⟨a, ha⟩ := h.exists_angle_of_isHorizontalAt hd (c := fun s => σ (π (q s))) (by
      filter_upwards [hΓ, hpΓ] with s h1 h2
      exact (h2.contMDiffAt_section.mdifferentiableAt (by simp)).comp s h1) hq
    (hpΓ.mono fun s hs => hs.proj_section)
  obtain ⟨b, hb⟩ := h'.exists_angle_of_isHorizontalAt hd' (c := fun s => τ (π (q s))) (by
      filter_upwards [hΓ, hpΓ] with s h1 h2
      exact (h2.contMDiffAt_map.mdifferentiableAt (by simp)).comp s h1) hq' (by
    filter_upwards [hpΓ, hqq'] with s h1 h2
    rw [h1.proj_map, h2])
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (ha.and (hb.and (hΓ.and hpΓ)))
  have hdiff : ∀ s ∈ U, HasDerivAt (fun s => b s - k * a s) 0 s := fun s hs => by
    obtain ⟨h1, h2, h3, h4⟩ := hU s hs
    have e1 := ((h4.contMDiffAt_section.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      h3.hasMFDerivAt).mfderiv
    have e2 := ((h4.contMDiffAt_map.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      h3.hasMFDerivAt).mfderiv
    have e3 := (congrArg (θ' (τ (π (q s)))) (DFunLike.congr_fun e2 (1 : ℝ))).trans
      ((h4.form_eq (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun s => π (q s)) s (1 : ℝ))).trans
        (congrArg (k * θ (σ (π (q s))) ·) (DFunLike.congr_fun e1 (1 : ℝ))).symm)
    exact (h2.2.sub (h1.2.const_mul (k : ℝ))).congr_deriv
      (sub_eq_zero.2 ((congrArg Neg.neg e3).trans (mul_neg _ _).symm))
  have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ)) hUo
    (fun s hs => (hdiff s hs).differentiableAt.mdifferentiableAt) (fun s hs => by
      rw [mfderiv_eq_fderiv]
      exact (hdiff s hs).hasFDerivAt.fderiv.trans (ContinuousLinearMap.toSpanSingleton_zero ℝ)) htU
  refine ⟨a, b t - k * a t, ?_⟩
  filter_upwards [ha, hb, key] with s h1 h2 h3
  exact ⟨h1.1, by rw [← h3, sub_add_cancel, h2.1]⟩

omit [IsManifold 𝓘(ℝ, E') ∞ M'] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F'] in
/-- **Smoothness of maps of degree `k`**: a map of the bundles that takes near every point of the
base a smooth local section to a map as above is smooth, and takes the connection form back to `k`
times the first one. -/
theorem contMDiff_of_isLocalBundleMap {Ψ : P → P'} (hΨ : ∀ (c : Circle) p, Ψ (c • p) = c ^ k • Ψ p)
    (hp : ∀ m, ∃ (σ : M → P) (τ : M → P'),
      ∀ᶠ x in 𝓝 m, IsLocalBundleMap E π θ π' θ' ψ k σ τ x ∧ Ψ (σ x) = τ x) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ Ψ ∧
      ∀ (p : P) (v : F), θ' (Ψ p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') Ψ p v) = k * θ p v := by
  have key (p : P) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ Ψ p ∧
      ∀ v : F, θ' (Ψ p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F') Ψ p v) = k * θ p v := by
    obtain ⟨σ, τ, hστ⟩ := hp (π p)
    have hπt : Tendsto π (𝓝 p) (𝓝 (π p)) := h.contMDiff_proj.continuous.tendsto p
    obtain ⟨a, ha, has⟩ := h.exists_angle hd (J := 𝓘(ℝ, F)) (σ := fun q => σ (π q))
      (σ' := fun q => q) (x₀ := p) (by
        filter_upwards [hπt.eventually hστ] with q hq
        exact hq.1.contMDiffAt_section.comp q h.contMDiff_proj.contMDiffAt)
      (.of_forall fun q => contMDiffAt_id)
      ((hπt.eventually hστ).mono fun q hq => hq.1.proj_section)
    have h1 : Ψ =ᶠ[𝓝 p] fun q => Circle.exp (k * a q) • τ (π q) := by
      filter_upwards [has, hπt.eventually hστ] with q hq hq'
      rw [← hq'.2, Circle.exp_natCast_mul, ← hΨ, hq]
    have h2 := hστ.self_of_nhds.1
    have h3 := h2.contMDiffAt_map.comp p h.contMDiff_proj.contMDiffAt
    have h4 := h2.contMDiffAt_section.comp p h.contMDiff_proj.contMDiffAt
    have h5 := ha.self_of_nhds
    have h6 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun q => (k : ℝ) * a q) p :=
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp p h5
    refine ⟨(h'.contMDiff_rotation.contMDiffAt.comp p (h6.prodMk h3)).congr_of_eventuallyEq h1,
      fun v => ?_⟩
    have hπd := h.contMDiff_proj.mdifferentiableAt (by simp) (x := p)
    have e1 := (form_mfderiv_congr (θ := θ') (J := 𝓘(ℝ, F)) h1 v).trans
      (h'.form_smul (h6.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)) v)
    have e2 := (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, F)) has v).symm.trans
      (h.form_smul (h5.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp)) v)
    have e3 := ((h2.contMDiffAt_map.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      hπd.hasMFDerivAt).mfderiv
    have e4 := ((h2.contMDiffAt_section.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      hπd.hasMFDerivAt).mfderiv
    have e5 := (congrArg (θ' (τ (π p))) (DFunLike.congr_fun e3 v)).trans
      ((h2.form_eq (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)).trans
        (congrArg (k * θ (σ (π p)) ·) (DFunLike.congr_fun e4 v)).symm)
    have e6 : (id (mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (fun q => (k : ℝ) * a q) p v) : ℝ) =
        k * (id (mfderiv 𝓘(ℝ, F) 𝓘(ℝ) a p v) : ℝ) :=
      DFunLike.congr_fun
        ((h5.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (k : ℝ)).mfderiv v
    have e7 := congrArg (θ p) (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, F)) (x := p)) v)
    exact (e1.trans (congrArg₂ (· + ·) e6 e5)).trans ((mul_add _ _ _).symm.trans
      (congrArg ((k : ℝ) * ·) (e2.symm.trans e7)))
  exact ⟨fun p => (key p).1, fun p => (key p).2⟩

end QuantumRep.BundleMaps
