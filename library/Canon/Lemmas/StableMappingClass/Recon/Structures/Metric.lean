/-
Smooth families of Riemannian metrics on a surface.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Families of metrics on a surface

A field of bilinear forms on a surface gives at each point a form on the plane, the tangent space
read in the preferred chart there.  A family of such fields parametrised by a set of a normed
space is a family of metrics when its forms are symmetric and positive and, read in each chart,
depend smoothly on the parameter and the point together.  Families of metrics are closed under
positive combinations, under change of the parameter and under pullback by smooth families of
local diffeomorphisms.  The conformal class of a metric on an oriented surface is a complex
structure, so families of metrics give families of curves.

## Main definitions

* `StableMappingClass.Recon.MetricField X`: fields of bilinear forms.
* `StableMappingClass.Recon.metricInChart g x₀`: a field read in the chart at `x₀`.
* `StableMappingClass.Recon.IsMetricFamilyOn U g`: families of metrics over `U`.
* `StableMappingClass.Recon.pullbackField f g`: the pullback of a field.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- The model plane of a surface. -/
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- A field of bilinear forms on the tangent planes, each read in the preferred chart at its
point. -/
abbrev MetricField (X : Type*) : Type _ :=
  X → Plane →L[ℝ] Plane →L[ℝ] ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace Plane Y]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The differential of a map between surfaces, as a map of the model plane. -/
def planeDeriv (f : X → Y) (x : X) : Plane →L[ℝ] Plane :=
  mfderiv (𝓡 2) (𝓡 2) f x

/-- The pullback of a field along a map. -/
def pullbackField (f : X → Y) (g : MetricField Y) : MetricField X := fun x =>
  (g (f x)).bilinearComp (planeDeriv f x) (planeDeriv f x)

/-- A field read in the chart at `x₀`. -/
def metricInChart (g : MetricField X) (x₀ : X) : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  pullbackField (extChartAt (𝓡 2) x₀).symm g

/-- A family of metrics over a set of parameters. -/
structure IsMetricFamilyOn (U : Set P) (g : P → MetricField X) : Prop where
  /-- The family is smooth in each chart. -/
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞ (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
    (U ×ˢ (extChartAt (𝓡 2) x₀).target)
  /-- The forms are symmetric. -/
  symm : ∀ p ∈ U, ∀ x u v, g p x u v = g p x v u
  /-- The forms are positive. -/
  pos : ∀ p ∈ U, ∀ x u, u ≠ 0 → 0 < g p x u u

/-- The value of a pullback. -/
theorem pullbackField_apply (f : X → Y) (g : MetricField Y) (x : X) (u v : Plane) :
    pullbackField f g x u v = g (f x) (planeDeriv f x u) (planeDeriv f x v) :=
  rfl

namespace IsMetricFamilyOn

variable {U : Set P} {g g' : P → MetricField X}

/-- A family restricts to smaller sets of parameters. -/
theorem mono (h : IsMetricFamilyOn U g) {V : Set P} (hV : V ⊆ U) : IsMetricFamilyOn V g :=
  ⟨fun x₀ => (h.contDiffOn x₀).mono (prod_mono hV Subset.rfl), fun p hp => h.symm p (hV hp),
    fun p hp => h.pos p (hV hp)⟩

-- The norm of forms on forms needs a deeper instance search.
set_option maxSynthPendingDepth 3 in
/-- Smooth changes of parameters keep families of metrics. -/
theorem comp_param (h : IsMetricFamilyOn U g) {V : Set Q} {σ : Q → P}
    (hσ : ContDiffOn ℝ ∞ σ V) (hm : MapsTo σ V U) : IsMetricFamilyOn V fun q => g (σ q) := by
  refine ⟨fun x₀ => ?_, fun q hq => h.symm _ (hm hq), fun q hq => h.pos _ (hm hq)⟩
  set T := (extChartAt (𝓡 2) x₀).target
  have h1 : ContDiffOn ℝ ∞ (fun w : Q × Plane => σ w.1) (V ×ˢ T) :=
    hσ.comp contDiff_fst.contDiffOn fun _ hw => hw.1
  have h2 : ContDiffOn ℝ ∞ (fun w : Q × Plane => (σ w.1, w.2)) (V ×ˢ T) :=
    h1.prodMk contDiff_snd.contDiffOn
  have h3 : MapsTo (fun w : Q × Plane => (σ w.1, w.2)) (V ×ˢ T) (U ×ˢ T) :=
    fun _ hw => ⟨hm hw.1, hw.2⟩
  exact ContDiffOn.comp (g := fun v : P × Plane => metricInChart (g v.1) x₀ v.2)
    (f := fun w : Q × Plane => (σ w.1, w.2)) (h.contDiffOn x₀) h2 h3

set_option maxSynthPendingDepth 3 in
/-- Families of metrics are closed under convex combinations with smooth coefficient. -/
theorem convexCombination (h : IsMetricFamilyOn U g) (h' : IsMetricFamilyOn U g') {t : P → ℝ}
    (ht : ContDiffOn ℝ ∞ t U) (ht₀ : ∀ p ∈ U, 0 ≤ t p) (ht₁ : ∀ p ∈ U, t p ≤ 1) :
    IsMetricFamilyOn U fun p x => (1 - t p) • g p x + t p • g' p x := by
  refine ⟨fun x₀ => ?_, fun p hp x u v => ?_, fun p hp x u hu => ?_⟩
  · have hc : ContDiffOn ℝ ∞ (fun w : P × Plane => t w.1) (U ×ˢ (extChartAt (𝓡 2) x₀).target) :=
      ht.comp contDiff_fst.contDiffOn fun _ hw => hw.1
    refine (((contDiffOn_const (c := (1 : ℝ))).sub hc).smul (h.contDiffOn x₀)).add
      (hc.smul (h'.contDiffOn x₀)) |>.congr fun w _ => ?_
    ext u v
    simp [metricInChart, pullbackField]
  · simp [h.symm p hp x u v, h'.symm p hp x u v]
  · have h1 := h.pos p hp x u hu
    have h2 := h'.pos p hp x u hu
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases (ht₁ p hp).eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith [mul_pos (sub_pos.2 e) h1, mul_nonneg (ht₀ p hp) h2.le]

end IsMetricFamilyOn

variable [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡 2) ∞ Y]

omit [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡 2) ∞ Y] in
/-- The pullback along a composite. -/
theorem pullbackField_comp {Z : Type*} [TopologicalSpace Z] [ChartedSpace Plane Z] {f : X → Y}
    {f' : Y → Z} {x : X} (g : MetricField Z) (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f x)
    (hf' : MDifferentiableAt (𝓡 2) (𝓡 2) f' (f x)) :
    pullbackField (f' ∘ f) g x = pullbackField f (pullbackField f' g) x := by
  have e : planeDeriv (f' ∘ f) x = (planeDeriv f' (f x)).comp (planeDeriv f x) :=
    mfderiv_comp x hf' hf
  ext u v
  simp [pullbackField, e]

omit [IsManifold (𝓡 2) ∞ Y] in
/-- The inverse of a chart is differentiable. -/
theorem mdifferentiableAt_extChartAt_symm (x₀ : X) {z : Plane}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) x₀).symm z :=
  ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp)

omit [IsManifold (𝓡 2) ∞ Y] in
/-- The inverse of a chart has bijective differentials. -/
theorem bijective_planeDeriv_symm (x₀ : X) {z : Plane} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    Bijective (planeDeriv (extChartAt (𝓡 2) x₀).symm z) := by
  have h := isInvertible_mfderivWithin_extChartAt_symm hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h.bijective

/-- **A pullback in charts** is the field in the target chart composed with the derivative of the
map read in the two charts. -/
theorem metricInChart_pullbackField (g : MetricField Y) {f : X → Y} (x₀ : X) (y₀ : Y) {z : Plane}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hfz : f ((extChartAt (𝓡 2) x₀).symm z) ∈ (chartAt Plane y₀).source)
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f ((extChartAt (𝓡 2) x₀).symm z)) :
    metricInChart (pullbackField f g) x₀ z =
      (metricInChart g y₀ (extChartAt (𝓡 2) y₀ (f ((extChartAt (𝓡 2) x₀).symm z)))).bilinearComp
        (fderiv ℝ (extChartAt (𝓡 2) y₀ ∘ f ∘ (extChartAt (𝓡 2) x₀).symm) z)
        (fderiv ℝ (extChartAt (𝓡 2) y₀ ∘ f ∘ (extChartAt (𝓡 2) x₀).symm) z) := by
  set φ := extChartAt (𝓡 2) x₀
  set ψ := extChartAt (𝓡 2) y₀
  have hs := mdifferentiableAt_extChartAt_symm x₀ hz
  have hsrc : f (φ.symm z) ∈ ψ.source := by rwa [extChartAt_source]
  have hF : MDifferentiableAt (𝓡 2) (𝓡 2) (f ∘ φ.symm) z := hf.comp z hs
  have hh : MDifferentiableAt (𝓡 2) (𝓡 2) (ψ ∘ f ∘ φ.symm) z :=
    (mdifferentiableAt_extChartAt hfz).comp z hF
  have hψ : MDifferentiableAt (𝓡 2) (𝓡 2) ψ.symm ((ψ ∘ f ∘ φ.symm) z) :=
    mdifferentiableAt_extChartAt_symm y₀ (ψ.map_source hsrc)
  have heq : f ∘ φ.symm =ᶠ[𝓝 z] ψ.symm ∘ (ψ ∘ f ∘ φ.symm) := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds
      ((chartAt Plane y₀).open_source.mem_nhds hfz)] with w hw
    exact (ψ.left_inv (show f (φ.symm w) ∈ ψ.source by rw [extChartAt_source]; exact hw)).symm
  have e : (planeDeriv f (φ.symm z)).comp (planeDeriv φ.symm z) =
      (planeDeriv ψ.symm ((ψ ∘ f ∘ φ.symm) z)).comp (fderiv ℝ (ψ ∘ f ∘ φ.symm) z) := by
    have e1 : planeDeriv (f ∘ φ.symm) z = (planeDeriv f (φ.symm z)).comp (planeDeriv φ.symm z) :=
      mfderiv_comp z hf hs
    have e2 : planeDeriv (ψ.symm ∘ (ψ ∘ f ∘ φ.symm)) z =
        (planeDeriv ψ.symm ((ψ ∘ f ∘ φ.symm) z)).comp (planeDeriv (ψ ∘ f ∘ φ.symm) z) :=
      mfderiv_comp z hψ hh
    have e3 : planeDeriv (ψ ∘ f ∘ φ.symm) z = fderiv ℝ (ψ ∘ f ∘ φ.symm) z := mfderiv_eq_fderiv
    rw [← e1, ← e3, ← e2]
    exact heq.mfderiv_eq
  have hv : f (φ.symm z) = ψ.symm (ψ (f (φ.symm z))) := (ψ.left_inv hsrc).symm
  ext u v
  have eu := ContinuousLinearMap.ext_iff.1 e u
  have ev := ContinuousLinearMap.ext_iff.1 e v
  simp only [ContinuousLinearMap.comp_apply] at eu ev
  change g (f (φ.symm z)) (planeDeriv f (φ.symm z) (planeDeriv φ.symm z u))
      (planeDeriv f (φ.symm z) (planeDeriv φ.symm z v)) = _
  rw [eu, ev]
  conv_lhs => rw [hv]
  rfl

set_option maxSynthPendingDepth 3 in
/-- Composing a smooth family of forms with a smooth family of linear maps. -/
theorem contDiffAt_bilinearComp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : W → Plane →L[ℝ] Plane →L[ℝ] ℝ} {D : W → Plane →L[ℝ] Plane} {w : W}
    (hG : ContDiffAt ℝ ∞ G w) (hD : ContDiffAt ℝ ∞ D w) :
    ContDiffAt ℝ ∞ (fun w' => (G w').bilinearComp (D w') (D w')) w := by
  have h1 : ContDiffAt ℝ ∞ (fun w' => ((G w').comp (D w')).flip) w :=
    (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp
      w (hG.clm_comp hD)
  exact (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearEquiv.contDiff.contDiffAt
    |>.comp w (h1.clm_comp hD)

/-- A smooth family of maps read in charts, and its derivative along the surface, are smooth. -/
theorem contDiffAt_coordMap {U : Set P} (hU : IsOpen U) {f : P → X → Y}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ (uncurry f) (U ×ˢ univ)) (x₀ : X)
    {p : P} (hp : p ∈ U) {z : Plane} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (y₀ : Y)
    (hy : f p ((extChartAt (𝓡 2) x₀).symm z) ∈ (chartAt Plane y₀).source) :
    ContDiffAt ℝ ∞ (fun w : P × Plane =>
        extChartAt (𝓡 2) y₀ (f w.1 ((extChartAt (𝓡 2) x₀).symm w.2))) (p, z) ∧
      ContDiffAt ℝ ∞ (fun w : P × Plane =>
        fderiv ℝ (extChartAt (𝓡 2) y₀ ∘ f w.1 ∘ (extChartAt (𝓡 2) x₀).symm) w.2) (p, z) := by
  have h1 : ContMDiffAt 𝓘(ℝ, P × Plane) (𝓡 2) ∞
      (fun w : P × Plane => (extChartAt (𝓡 2) x₀).symm w.2) (p, z) :=
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)).comp (p, z) contDiff_snd.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, P × Plane) (𝓡 2) ∞
      (fun w : P × Plane => f w.1 ((extChartAt (𝓡 2) x₀).symm w.2)) (p, z) :=
    ContMDiffAt.comp (g := uncurry f) (p, z)
      (hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)
  have hh := (ContMDiffAt.comp (g := extChartAt (𝓡 2) y₀) (p, z)
    (contMDiffAt_extChartAt' (n := ∞) (I := 𝓡 2) hy) h2).contDiffAt
  refine ⟨hh, ?_⟩
  refine ContDiffAt.fderiv
    (f := fun (w : P × Plane) z' => extChartAt (𝓡 2) y₀ (f w.1 ((extChartAt (𝓡 2) x₀).symm z')))
    ?_ contDiffAt_snd (le_of_eq rfl)
  exact ContDiffAt.comp (g := fun w : P × Plane =>
      extChartAt (𝓡 2) y₀ (f w.1 ((extChartAt (𝓡 2) x₀).symm w.2)))
    (f := fun v : (P × Plane) × Plane => (v.1.1, v.2)) ((p, z), z) hh
    ((contDiffAt_fst.fst).prodMk contDiffAt_snd)

set_option maxSynthPendingDepth 3 in
/-- **Pullback by a smooth family of local diffeomorphisms** keeps families of metrics. -/
theorem IsMetricFamilyOn.pullback {U : Set P} (hU : IsOpen U) {g : P → MetricField Y}
    (hg : IsMetricFamilyOn U g) {f : P → X → Y}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ (uncurry f) (U ×ˢ univ))
    (hf' : ∀ p ∈ U, ∀ x, Injective (planeDeriv (f p) x)) :
    IsMetricFamilyOn U fun p => pullbackField (f p) (g p) := by
  refine ⟨fun x₀ => ?_, fun p hp x u v => ?_, fun p hp x u hu => ?_⟩
  · rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = f p ((extChartAt (𝓡 2) x₀).symm z) := ⟨_, rfl⟩
    have hys : f p ((extChartAt (𝓡 2) x₀).symm z) ∈ (chartAt Plane y₀).source :=
      hy₀ ▸ mem_chart_source _ _
    obtain ⟨hh, hD⟩ := contDiffAt_coordMap hU hf x₀ hp hz y₀ hys
    have hyt : extChartAt (𝓡 2) y₀ (f p ((extChartAt (𝓡 2) x₀).symm z)) ∈
        (extChartAt (𝓡 2) y₀).target :=
      (extChartAt (𝓡 2) y₀).map_source (by rwa [extChartAt_source])
    have hG : ContDiffAt ℝ ∞ (fun w : P × Plane => metricInChart (g w.1) y₀
        (extChartAt (𝓡 2) y₀ (f w.1 ((extChartAt (𝓡 2) x₀).symm w.2)))) (p, z) :=
      ContDiffAt.comp (g := fun v : P × Plane => metricInChart (g v.1) y₀ v.2)
        (f := fun w : P × Plane =>
          (w.1, extChartAt (𝓡 2) y₀ (f w.1 ((extChartAt (𝓡 2) x₀).symm w.2)))) (p, z)
        ((hg.contDiffOn y₀).contDiffAt
          ((hU.prod (isOpen_extChartAt_target y₀)).mem_nhds ⟨hp, hyt⟩))
        (contDiffAt_fst.prodMk hh)
    refine ((contDiffAt_bilinearComp hG hD).congr_of_eventuallyEq ?_).contDiffWithinAt
    have hfd : ∀ {q} (_ : q ∈ U) (x' : X),
        ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ (uncurry f) (q, x') := fun {q} hq x' =>
      hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)
    have hc1 : ContinuousAt (fun w : P × Plane => (w.1, (extChartAt (𝓡 2) x₀).symm w.2)) (p, z) :=
      continuous_fst.continuousAt.prodMk
        ((continuousAt_extChartAt_symm'' hz).comp continuousAt_snd)
    have hcont : ContinuousAt (fun w : P × Plane => f w.1 ((extChartAt (𝓡 2) x₀).symm w.2))
        (p, z) :=
      (hfd hp _).continuousAt.comp
        (f := fun w : P × Plane => (w.1, (extChartAt (𝓡 2) x₀).symm w.2)) hc1
    filter_upwards [(hU.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨hp, hz⟩,
      hcont.preimage_mem_nhds ((chartAt Plane y₀).open_source.mem_nhds hys)] with w hw hy
    exact metricInChart_pullbackField (g w.1) x₀ y₀ hw.2 hy
      (((hfd hw.1 _).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
  · exact hg.symm p hp _ _ _
  · exact hg.pos p hp _ _ fun h => hu (hf' p hp x (h.trans (map_zero _).symm))

end StableMappingClass.Recon
