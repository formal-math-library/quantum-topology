/-
One-forms and two-forms of a Riemann surface by their coefficients.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LocalEnergy
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ScalePlaneForm

/-!
# Forms of a Riemann surface

A one-form is a family of linear maps `ℂ → ℝ` and a two-form a function, its value on `(1, i)`, both
in the preferred chart at the point.

## Main definitions

* `SeibergWitten.HeegaardPlug.curl`: the exterior derivative of a one-form.
* `SeibergWitten.HeegaardPlug.toForm`, `SeibergWitten.HeegaardPlug.toTwoForm`: these forms as
  differential forms.

## Main results

* `SeibergWitten.HeegaardPlug.extDeriv_toForm`: the two exterior derivatives agree.
-/

open Filter Set Topology FloerAnalysis.CPT
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The exterior derivative of the one-form `lam`: its value on `(1, i)` in the preferred chart at
the point. -/
def curl (lam : S → ℂ →L[ℝ] ℝ) (p : S) : ℝ :=
  planarCurl (formPullback lam (chartAt ℂ p).symm) (chartAt ℂ p p)

/-- The one-form `lam` as a differential form. -/
def toForm (lam : S → ℂ →L[ℝ] ℝ) : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ :=
  fun p => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (lam p)

/-- The two-form `c` as a differential form. -/
def toTwoForm (c : S → ℝ) : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 2]→L[ℝ] ℝ :=
  fun p => c p • Manifold.ScalePlane.areaTwoForm

variable {lam mu : S → ℂ →L[ℝ] ℝ}

/-- The pullback of a sum of one-forms. -/
theorem formPullback_add (r : ℂ → S) (z : ℂ) :
    formPullback (lam + mu) r z = formPullback lam r z + formPullback mu r z :=
  ContinuousLinearMap.add_comp _ _ _

/-- The pullback of a multiple of a one-form. -/
theorem formPullback_smul (s : ℝ) (r : ℂ → S) (z : ℂ) :
    formPullback (s • lam) r z = s • formPullback lam r z :=
  ContinuousLinearMap.smul_comp _ _ _

variable [RiemannSurface S] {c : S → ℝ} {e : OpenPartialHomeomorph S ℂ}

/-- The exterior derivative of a one-form in any chart. -/
theorem planarCurl_formPullback_symm (hlam : IsSmoothForm lam)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {z : ℂ} (hz : z ∈ e.target) :
    planarCurl (formPullback lam e.symm) z = densityPullback (curl lam) e.symm z := by
  set p := e.symm z
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p
  have hr := contMDiffAt_chart_symm he hz
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  rw [planarCurl_formPullback_eq_mul hφ (hr.of_le (by norm_cast)) hp hlam,
    densityPullback_eq_mul hφ (hr.mdifferentiableAt (by simp)) hp]
  congr 1
  rw [densityPullback, FloerAnalysis.mapJac_chartAt_symm_self, planeDet_id, mul_one,
    (chartAt ℂ p).left_inv hp]
  rfl

/-- The exterior derivative of a smooth one-form is smooth. -/
theorem isSmoothDensity_curl (hlam : IsSmoothForm lam) : IsSmoothDensity (curl lam) := by
  intro e he
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (formPullback lam e.symm)) e.target :=
    (hlam e he).fderiv_of_isOpen e.open_target (by simp)
  refine ContDiffOn.congr (f := planarCurl (formPullback lam e.symm)) ?_
    fun z hz => (planarCurl_formPullback_symm hlam he hz).symm
  exact ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
    ((h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const)

/-- The derivative of the inverse of a preferred chart is the change of coordinates. -/
theorem mapJac_chart_symm (x : S) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    mapJac (chartAt ℂ x).symm z =
      tangentCoordChange 𝓘(ℝ, ℂ) x ((chartAt ℂ x).symm z) ((chartAt ℂ x).symm z) := by
  have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ))
    ((chartAt ℂ x).map_target hz)
  simp only [mfld_simps, mfderivWithin_univ] at h
  exact (congrArg (mapJac (chartAt ℂ x).symm) ((chartAt ℂ x).right_inv hz)).symm.trans h

/-- A one-form in the preferred chart at a point. -/
theorem formInChartB_toForm (x : S) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    Manifold.formInChartB 𝓘(ℝ, ℂ) x (toForm lam) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
        (formPullback lam (chartAt ℂ x).symm z) := by
  rw [formPullback, mapJac_chart_symm x hz]
  ext v
  rfl

/-- A smooth one-form is a smooth differential form. -/
theorem isSmoothForm_toForm (hlam : IsSmoothForm lam) :
    Manifold.IsSmoothForm 𝓘(ℝ, ℂ) (toForm lam) := by
  intro x
  simp only [mfld_simps]
  have h := hlam _ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x)
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp_contDiffOn h).congr fun z hz => formInChartB_toForm x hz

/-- The determinant of a linear map and the area form. -/
theorem areaTwoForm_comp (L : ℂ →L[ℝ] ℂ) :
    Manifold.ScalePlane.areaTwoForm.compContinuousLinearMap L =
      planeDet L • Manifold.ScalePlane.areaTwoForm := by
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  have h1 : (⇑L ∘ ![a, b]) = ![L a, L b] := by ext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1,
    ContinuousAlternatingMap.smul_apply, Manifold.ScalePlane.areaTwoForm_apply,
    Manifold.ScalePlane.areaTwoForm_apply, apply_eq_re_im L a, apply_eq_re_im L b, planeDet]
  simp
  ring

/-- A two-form in the preferred chart at a point. -/
theorem formInChartB_toTwoForm (x : S) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    Manifold.formInChartB 𝓘(ℝ, ℂ) x (toTwoForm c) z =
      densityPullback c (chartAt ℂ x).symm z • Manifold.ScalePlane.areaTwoForm := by
  rw [densityPullback, mapJac_chart_symm x hz, mul_smul, ← areaTwoForm_comp]
  ext v
  rfl

/-- A smooth two-form is a smooth differential form. -/
theorem isSmoothForm_toTwoForm (hc : IsSmoothDensity c) :
    Manifold.IsSmoothForm 𝓘(ℝ, ℂ) (toTwoForm c) := by
  intro x
  simp only [mfld_simps]
  have h := hc _ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x)
  exact (h.smul contDiffOn_const).congr fun z hz => formInChartB_toTwoForm x hz

/-- The exterior derivative of a one-form as a differential form. -/
theorem extDeriv_toForm (hlam : IsSmoothForm lam) :
    Manifold.extDeriv 𝓘(ℝ, ℂ) (toForm lam) = toTwoForm (curl lam) := by
  funext x
  have hx := mem_chart_target ℂ x
  have h0 := (hlam _ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x)).contDiffAt
    ((chartAt ℂ x).open_target.mem_nhds hx)
  have h1 : Manifold.formInChartB 𝓘(ℝ, ℂ) x (toForm lam) =ᶠ[𝓝 (chartAt ℂ x x)] fun z =>
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)
        (formPullback lam (chartAt ℂ x).symm z) := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hx] with z hz using formInChartB_toForm x hz
  have h2 : HasFDerivAt (Manifold.formInChartB 𝓘(ℝ, ℂ) x (toForm lam))
      (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
        (0 : Fin 1) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ)).comp
          (fderiv ℝ (formPullback lam (chartAt ℂ x).symm) (chartAt ℂ x x))) (chartAt ℂ x x) :=
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
        (0 : Fin 1) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ)).hasFDerivAt.comp _
      (h0.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq h1
  unfold Manifold.extDeriv
  simp only [mfld_simps, extDerivWithin_univ]
  rw [extDeriv, h2.fderiv]
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℂ, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  have h3 := sub_eq_mul_sub (fderiv ℝ (formPullback lam (chartAt ℂ x).symm) (chartAt ℂ x x)) a b
  have h4 : toTwoForm (curl lam) x ![a, b] = curl lam x * (a.re * b.im - b.re * a.im) :=
    congrArg (curl lam x * ·) (Manifold.ScalePlane.areaTwoForm_apply a b)
  refine Eq.trans ?_ h4.symm
  rw [curl, planarCurl, mul_comm, mul_comm b.re, ← h3]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply, sub_eq_add_neg]

/-- A smooth one-form is differentiable in the preferred chart. -/
theorem differentiableAt_formPullback (h : IsSmoothForm lam) (p : S) :
    DifferentiableAt ℝ (formPullback lam (chartAt ℂ p).symm) (chartAt ℂ p p) :=
  ((h _ (IsManifold.chart_mem_maximalAtlas p)).contDiffAt
    ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))).differentiableAt (by simp)

/-- The exterior derivative is additive. -/
theorem curl_add (h : IsSmoothForm lam) (h' : IsSmoothForm mu) :
    curl (lam + mu) = curl lam + curl mu := by
  funext p
  rw [curl, funext (formPullback_add (chartAt ℂ p).symm)]
  exact planarCurl_add (differentiableAt_formPullback h p) (differentiableAt_formPullback h' p)

/-- The exterior derivative is homogeneous. -/
theorem curl_smul (h : IsSmoothForm lam) (s : ℝ) : curl (s • lam) = s • curl lam := by
  funext p
  rw [curl, funext (formPullback_smul s (chartAt ℂ p).symm)]
  exact planarCurl_smul (differentiableAt_formPullback h p) s

end SeibergWitten.HeegaardPlug
