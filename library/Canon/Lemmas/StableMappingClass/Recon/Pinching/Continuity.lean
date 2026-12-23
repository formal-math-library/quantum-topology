/-
Curves of metrics and marks depend continuously on them.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Conformality
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MarkMoves
import Canon.Lemmas.StableMappingClass.Recon.Structures.Metric

/-!
# Continuity of the curve of a metric and marks

If the metric and the marks of a surface vary continuously, so does the class of their curve:
near a parameter the marks are carried back by diffeomorphisms near the identity, along which the
metrics are nearly equal, so the curves are deformations of each other of small dilatation.

## Main results

* `StableMappingClass.Recon.eventually_forms_close`: pulled back metrics are close to the metric.
* `StableMappingClass.Recon.hasDilatationLE_isothermalMap`: close metrics give small dilatation.
* `StableMappingClass.Recon.isDeformationWithin_structCurve`: close metrics give deformations.
* `StableMappingClass.Recon.continuous_mk_structCurve`: the continuity.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold
open scoped ComplexConjugate
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]

set_option maxSynthPendingDepth 3 in
omit [IsManifold (𝓡 2) ∞ X] in
/-- A family of metrics is continuous in the parameter and the point, read in each chart. -/
theorem IsMetricFamilyOn.continuousOn_subtype {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {g : P → MetricField X} (h : IsMetricFamilyOn U g) (x₀ : X) :
    ContinuousOn (fun w : U × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target) :=
  ContinuousOn.comp (g := fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
    (f := fun w : U × Plane => ((w.1 : P), w.2)) (h.contDiffOn x₀).continuousOn
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun w hw => ⟨w.1.2, hw.2⟩

set_option maxSynthPendingDepth 3 in
/-- **Nearby metrics pulled back along nearby maps are close**, uniformly on a compact surface. -/
theorem eventually_forms_close [CompactSpace X] {P : Type*} [TopologicalSpace P]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : P → MetricField X}
    (hg : ∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target))
    {p : P} (hpos : ∀ x u, u ≠ 0 → 0 < g p x u u) {G : W → X → X}
    (hG : IsDiffeoFamily (𝓡 2) G) {v : P → W} (hv : ContinuousAt v p) (hvp : v p = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, ∀ x u, (1 - δ) * g p x u u ≤ pullbackField (G (v q)) (g q) x u u ∧
      pullbackField (G (v q)) (g q) x u u ≤ (1 + δ) * g p x u u := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun q x => ∀ u, (1 - δ) * g p x u u ≤ pullbackField (G (v q)) (g q) x u u ∧
      pullbackField (G (v q)) (g q) x u u ≤ (1 + δ) * g p x u u) (fun x₀ _ => ?_)).mono
    fun q hq x => hq x trivial
  set φ := extChartAt (𝓡 2) x₀
  set z₀ := φ x₀
  have hz₀ : z₀ ∈ φ.target := mem_extChartAt_target x₀
  have hy₀ : G 0 (φ.symm z₀) ∈ (chartAt Plane x₀).source := by
    rw [hG.zero, extChartAt_to_inv x₀]
    exact mem_chart_source _ _
  obtain ⟨hh, hD⟩ := contDiffAt_coordMap isOpen_univ hG.contMDiff.contMDiffOn x₀ (mem_univ _) hz₀
    x₀ hy₀
  set h : P × Plane → Plane := fun w => φ (G (v w.1) (φ.symm w.2))
  have hv' : ContinuousAt (fun w : P × Plane => (v w.1, w.2)) (p, z₀) :=
    (ContinuousAt.comp (g := v) (f := Prod.fst) (x := (p, z₀)) hv continuousAt_fst).prodMk
      continuousAt_snd
  have hhc : ContinuousAt h (p, z₀) :=
    ContinuousAt.comp_of_eq (g := fun w : W × Plane => φ (G w.1 (φ.symm w.2)))
      (f := fun w : P × Plane => (v w.1, w.2)) hh.continuousAt hv' (by simp [hvp])
  set D : P × Plane → Plane →L[ℝ] Plane := fun w =>
    fderiv ℝ (φ ∘ G (v w.1) ∘ φ.symm) w.2
  have hDc : ContinuousAt D (p, z₀) :=
    ContinuousAt.comp_of_eq (g := fun w : W × Plane => fderiv ℝ (φ ∘ G w.1 ∘ φ.symm) w.2)
      (f := fun w : P × Plane => (v w.1, w.2)) hD.continuousAt hv' (by simp [hvp])
  have hh₀ : h (p, z₀) = z₀ := by
    simp only [h, hvp, hG.zero, z₀, φ, extChartAt_to_inv x₀]
  have hD₀ : D (p, z₀) = ContinuousLinearMap.id ℝ Plane := by
    have : φ ∘ G (v p) ∘ φ.symm =ᶠ[𝓝 z₀] id := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz₀] with y hy
      simp only [comp_apply, hvp, hG.zero, id]
      exact φ.right_inv hy
    change fderiv ℝ _ z₀ = _
    rw [this.fderiv_eq]
    exact fderiv_id
  set A : P × Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ := fun w => metricInChart (g p) x₀ w.2
  set B : P × Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ := fun w =>
    (metricInChart (g w.1) x₀ (h w)).bilinearComp (D w) (D w)
  have hgc : ContinuousAt (fun w : P × Plane => metricInChart (g w.1) x₀ w.2) (p, z₀) :=
    (hg x₀).continuousAt (prod_mem_nhds univ_mem ((isOpen_extChartAt_target x₀).mem_nhds hz₀))
  have hAc : ContinuousAt A (p, z₀) :=
    ContinuousAt.comp_of_eq (f := fun w : P × Plane => (p, w.2)) hgc
      (continuousAt_const.prodMk continuousAt_snd) rfl
  have hgh : ContinuousAt (fun w => metricInChart (g w.1) x₀ (h w)) (p, z₀) :=
    ContinuousAt.comp_of_eq (f := fun w : P × Plane => (w.1, h w)) hgc
      (continuousAt_fst.prodMk hhc) (by rw [hh₀])
  have hBc : ∀ u : Plane, ContinuousAt (fun y : (P × Plane) × Plane => B y.1 y.2 y.2)
      ((p, z₀), u) := fun u => by
    have h1 : ContinuousAt (fun y : (P × Plane) × Plane => metricInChart (g y.1.1) x₀ (h y.1))
        ((p, z₀), u) :=
      ContinuousAt.comp_of_eq (g := fun w : P × Plane => metricInChart (g w.1) x₀ (h w))
        (f := Prod.fst) hgh continuousAt_fst rfl
    have h2 : ContinuousAt (fun y : (P × Plane) × Plane => D y.1 y.2) ((p, z₀), u) :=
      (ContinuousAt.comp_of_eq (g := D) (f := Prod.fst) hDc continuousAt_fst rfl).clm_apply
        continuousAt_snd
    exact (h1.clm_apply h2).clm_apply h2
  have hAu : ∀ u : Plane, ContinuousAt (fun y : (P × Plane) × Plane => A y.1 y.2 y.2)
      ((p, z₀), u) := fun u => by
    have h1 : ContinuousAt (fun y : (P × Plane) × Plane => A y.1) ((p, z₀), u) :=
      ContinuousAt.comp_of_eq (g := A) (f := Prod.fst) hAc continuousAt_fst rfl
    exact (h1.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have hunit : ∀ᶠ w in 𝓝 (p, z₀), ∀ u ∈ Metric.sphere (0 : Plane) 1,
      (1 - δ) * A w u u ≤ B w u u ∧ B w u u ≤ (1 + δ) * A w u u := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
    have hA0 : 0 < A (p, z₀) u u := by
      change 0 < g p _ _ _
      exact hpos _ _ fun e => hu0 ((bijective_planeDeriv_symm x₀ hz₀).1 (e.trans (map_zero _).symm))
    have hB0 : B (p, z₀) u u = A (p, z₀) u u := by
      simp only [B, hh₀, hD₀, A]
      rfl
    have h1 : ContinuousAt (fun y : (P × Plane) × Plane => (1 - δ) * A y.1 y.2 y.2) ((p, z₀), u) :=
      continuousAt_const.mul (hAu u)
    have h2 : ContinuousAt (fun y : (P × Plane) × Plane => (1 + δ) * A y.1 y.2 y.2) ((p, z₀), u) :=
      continuousAt_const.mul (hAu u)
    exact (h1.eventually_lt (hBc u) (by simp only [hB0]; nlinarith)).and
      ((hBc u).eventually_lt h2 (by simp only [hB0]; nlinarith)) |>.mono
        fun y hy => ⟨hy.1.le, hy.2.le⟩
  have hT : ∀ᶠ y in 𝓝 (p, x₀), y.2 ∈ φ.source ∧
      ∀ u ∈ Metric.sphere (0 : Plane) 1,
        (1 - δ) * A (y.1, φ y.2) u u ≤ B (y.1, φ y.2) u u ∧
          B (y.1, φ y.2) u u ≤ (1 + δ) * A (y.1, φ y.2) u u := by
    refine ((continuous_snd.tendsto (p, x₀)).eventually
      (eventually_mem_set.2 (extChartAt_source_mem_nhds x₀))).and ?_
    exact (continuousAt_fst.prodMk ((continuousAt_extChartAt x₀).comp
      (f := Prod.snd) (x := (p, x₀)) continuousAt_snd)).tendsto.eventually hunit
  have hS : ∀ᶠ y in 𝓝 (p, x₀), G (v y.1) y.2 ∈ (chartAt Plane x₀).source := by
    have hc : ContinuousAt (fun y : P × X => G (v y.1) y.2) (p, x₀) :=
      ContinuousAt.comp_of_eq (f := fun y : P × X => (v y.1, y.2))
        hG.contMDiff.continuous.continuousAt
        ((hv.comp (f := Prod.fst) (x := (p, x₀)) continuousAt_fst).prodMk continuousAt_snd) rfl
    exact hc.eventually ((chartAt Plane x₀).open_source.mem_nhds (by
      simp only [hvp, hG.zero]; exact mem_chart_source _ _))
  filter_upwards [hT, hS] with y ⟨hys, hy⟩ hyG u
  obtain ⟨q, x⟩ := y
  have hz : φ x ∈ φ.target := φ.map_source hys
  have hx : φ.symm (φ x) = x := φ.left_inv hys
  obtain ⟨u', rfl⟩ := (bijective_planeDeriv_symm x₀ hz).2 u
  have hread : ∀ (F : MetricField X) (a : Plane), F x (planeDeriv φ.symm (φ x) a)
      (planeDeriv φ.symm (φ x) a) = metricInChart F x₀ (φ x) a a := fun F a => by
    rw [metricInChart, pullbackField_apply, hx]
  have hGd : MDifferentiableAt (𝓡 2) (𝓡 2) (G (v q)) (φ.symm (φ x)) :=
    (ContMDiffAt.comp (g := uncurry G) (f := fun x' => (v q, x')) _ (hG.contMDiff _)
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hA' : ∀ a, g p x (planeDeriv φ.symm (φ x) a) (planeDeriv φ.symm (φ x) a) =
      A (q, φ x) a a := fun a => hread (g p) a
  have hB' : ∀ a, pullbackField (G (v q)) (g q) x (planeDeriv φ.symm (φ x) a)
      (planeDeriv φ.symm (φ x) a) = B (q, φ x) a a := fun a => by
    rw [hread (pullbackField (G (v q)) (g q)) a,
      metricInChart_pullbackField (g q) (f := G (v q)) x₀ x₀ hz (by rwa [hx]) hGd]
  rw [hA', hB']
  rcases eq_or_ne u' 0 with rfl | hu
  · simp
  · obtain ⟨r, hr, e, he, rfl⟩ : ∃ r : ℝ, 0 < r ∧ ∃ e ∈ Metric.sphere (0 : Plane) 1, r • e = u' :=
      ⟨‖u'‖, norm_pos_iff.2 hu, ‖u'‖⁻¹ • u', by simp [norm_smul, hu], by simp [smul_smul, hu]⟩
    have h := hy e he
    simp only [map_smul, smul_apply, smul_eq_mul]
    constructor <;> nlinarith [mul_nonneg hr.le hr.le]

/-- **A diffeomorphism along which two metrics are close** is nearly conformal between their
Riemann surfaces. -/
theorem hasDilatationLE_isothermalMap {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] {o : Manifold.Orientation (𝓡 2) X} {g g' : MetricField X}
    {Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X} (hor : o.Preserves o Φ) (hg : IsMetric g) (hg' : IsMetric g') {ε : ℝ}
    (hε : 0 ≤ ε) (hclose : ∀ x u, (1 - ε) * g x u u ≤ pullbackField Φ g' x u u ∧
      pullbackField Φ g' x u u ≤ (1 + ε) * g x u u) :
    Moduli.HasDilatationLE (isothermalMap o hg o hg' Φ) univ ε := by
  intro y _ L hL
  obtain ⟨x, rfl⟩ := (toIsothermal o hg).surjective y
  obtain ⟨-, hx, he⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) x
  obtain ⟨-, hfx, he'⟩ := isIsothermalChart_chartAt (o := o) (hg := hg') (Φ x)
  obtain ⟨-, hdA, c, hc, hformA⟩ := he.isIsothermalAt x hx
  obtain ⟨-, hdQ, c', hc', hformQ⟩ := he'.isIsothermalAt (Φ x) hfx
  set A := coordDeriv o (isothermalChartAt o hg x) x
  set Q := coordDeriv o (isothermalChartAt o hg' (Φ x)) (Φ x)
  set S : ℂ →L[ℝ] ℂ := ((orientedModel o (Φ x) : Plane →L[ℝ] ℂ).comp (planeDeriv Φ x)).comp
    ((orientedModel o x).symm : ℂ →L[ℝ] Plane)
  have hLA : L.comp A = Q.comp S := ContinuousLinearMap.ext fun u => by
    rw [hL]
    exact mfderiv_isothermalMap ((Φ.contMDiff.of_le (by simp)) x) u
  have hS : 0 < S.det := by
    rw [show S.det = _ from det_model_comp o (Φ x) x (planeDeriv Φ x)]
    exact chartSign_mul_det_pos (hor x)
  have hdet : 0 < L.det := by
    have hmul : ∀ M N : ℂ →L[ℝ] ℂ, (M.comp N).det = M.det * N.det := fun M N =>
      LinearMap.det_comp (M : ℂ →ₗ[ℝ] ℂ) N
    have h := congrArg ContinuousLinearMap.det hLA
    rw [hmul, hmul] at h
    exact (mul_pos_iff_of_pos_right hdA).1 (h ▸ mul_pos hdQ hS)
  have hsq : ∀ z : ℂ, (conj z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact dilatation_le_of_forms
    (LinearMap.equivOfDetNeZero (A : ℂ →ₗ[ℝ] ℂ) hdA.ne').surjective hLA hc hc' hε
    (A := fun u => g x ((orientedModel o x).symm u) ((orientedModel o x).symm u))
    (B := fun u => pullbackField Φ g' x ((orientedModel o x).symm u)
      ((orientedModel o x).symm u))
    (fun u => (hformA u u).trans (by rw [hsq]))
    (fun u => by
      refine Eq.trans ?_ ((hformQ (S u) (S u)).trans (by rw [hsq]; rfl))
      simp [orientedForm, S, pullbackField_apply])
    hdet (fun u => (hclose x _).1) fun u => (hclose x _).2

/-- **Curves of metrics that are close along a diffeomorphism are deformations of each other.** -/
theorem isDeformationWithin_structCurve {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] {k n : ℕ}
    {o : Manifold.Orientation (𝓡 2) X} {g₁ g₂ : MetricField X} (h₁ : IsMetric g₁)
    (h₂ : IsMetric g₂) (hgen : Surface.genus X = k) {m₁ m₂ : Fin n → X} (hm₁ : Injective m₁)
    (hm₂ : Injective m₂) (hst : 3 ≤ 2 * k + n) (Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X)
    (hor : o.Preserves o Φ) (hΦm : ∀ i, Φ (m₁ i) = m₂ i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x u, (1 - δ) * g₁ x u u ≤ pullbackField Φ g₂ x u u ∧
      pullbackField Φ g₂ x u u ≤ (1 + δ) * g₁ x u u)
    (K : Set (structCurve o h₁ hgen m₁ hm₁ hst).carrier) :
    (structCurve o h₁ hgen m₁ hm₁ hst).IsDeformationWithin K δ
      (structCurve o h₂ hgen m₂ hm₂ hst) := by
  let H : IsothermalSurface o h₁ ≃ₜ IsothermalSurface o h₂ :=
    ((toIsothermal o h₁).symm.trans Φ.toHomeomorph).trans (toIsothermal o h₂)
  have hΦ1 : ∀ x, ContMDiffAt (𝓡 2) (𝓡 2) 1 Φ x := fun x =>
    (Φ.contMDiff.of_le (by simp)) x
  refine isDeformationWithin_of_homeomorph rfl rfl H
    (fun y => contMDiffAt_isothermalMap (hΦ1 _)) ?_ (fun i => ?_) K
  · exact hasDilatationLE_isothermalMap hor h₁ h₂ hδ hclose
  · change toIsothermal o h₂ (Φ (m₁ i)) = toIsothermal o h₂ (m₂ i)
    rw [hΦm]

/-- **The class of the curve of a metric and marks depends continuously on them.** -/
theorem continuous_mk_structCurve {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] {k n : ℕ}
    (o : Manifold.Orientation (𝓡 2) X) {P : Type*} [TopologicalSpace P] {g : P → MetricField X}
    (hg : ∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target))
    (hmet : ∀ p, IsMetric (g p)) (hgen : Surface.genus X = k) {m : P → Fin n → X}
    (hm : Continuous m) (hinj : ∀ p, Injective (m p)) (hst : 3 ≤ 2 * k + n) :
    Continuous fun p => StableNodalCurve.Moduli.mk
      (structCurve o (hmet p) hgen (m p) (hinj p) hst) := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_mk_iff.2 fun K ε _ _ hε => ?_
  obtain ⟨G, hG, hmove⟩ := exists_markFamily (I := 𝓡 2) (hinj p)
    fun i => BoundarylessManifold.isInteriorPoint
  set v : P → Fin n → Plane := fun q j =>
    extChartAt (𝓡 2) (m p j) (m q j) - extChartAt (𝓡 2) (m p j) (m p j)
  have hv : ContinuousAt v p := continuousAt_pi.2 fun j =>
    (ContinuousAt.comp_of_eq (g := extChartAt (𝓡 2) (m p j)) (f := fun q => m q j)
      (continuousAt_extChartAt _)
      ((continuous_apply j).comp hm).continuousAt rfl).sub continuousAt_const
  have hv0 : v p = 0 := funext fun j => sub_self _
  filter_upwards [eventually_forms_close hg ((hmet p).pos 0 trivial) hG hv hv0 hε,
    hm.continuousAt.eventually hmove] with q hclose hq
  obtain ⟨Φ, hΦ, hor⟩ := hG.exists_diffeomorph (v q)
  rw [← hΦ] at hclose
  exact isDeformationWithin_structCurve (hmet p) (hmet q) hgen (hinj p) (hinj q) hst Φ (hor o)
    (fun i => by rw [hΦ]; exact hq i) hε.le hclose K

end StableMappingClass.Recon
