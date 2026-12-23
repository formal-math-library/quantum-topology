/-
The Riemann surface and the smooth curve of a metric on an oriented surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Coordinate
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The complex structure of a metric

The isothermal coordinates of a metric on an oriented surface form a holomorphic atlas: the
surface with it is a Riemann surface, and with marked points a smooth curve.  A continuously
differentiable map of surfaces is continuously differentiable between the Riemann surfaces, and
its differential in isothermal coordinates is the differential read in the oriented models.

## Main definitions

* `StableMappingClass.Recon.IsMetric`: a single metric.
* `StableMappingClass.Recon.IsothermalSurface`: the Riemann surface.
* `StableMappingClass.Recon.toIsothermal`: the identity onto it.
* `StableMappingClass.Recon.isothermalMap`: a map read between two of them.
* `StableMappingClass.Recon.structCurve`: the curve.

## Main results

* `StableMappingClass.Recon.isIsothermalChart_chartAt`: its preferred charts are isothermal.
* `StableMappingClass.Recon.mfderiv_isothermalMap`: the differential of a map in these charts.
-/

noncomputable section

open Complex Set Filter Topology Function
open StableMappingClass.Moduli (wirtinger wirtingerBar eq_wirtinger_of_fderiv_apply
  differentiableAt_of_wirtingerBar_eq_zero genus_eq_of_homeomorph)
open scoped ComplexConjugate Manifold ContDiff

namespace StableMappingClass.Recon

section Local

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {o : Manifold.Orientation (𝓡 2) X}

/-- A field that is a metric: the constant family is one. -/
abbrev IsMetric (g : MetricField X) : Prop :=
  IsMetricFamilyOn (univ : Set ℝ) fun _ => g

omit [IsManifold (𝓡 2) ∞ X] in
/-- Members of families of metrics are metrics. -/
theorem IsMetricFamilyOn.isMetric {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {g : P → MetricField X} (hg : IsMetricFamilyOn U g) {p : P} (hp : p ∈ U) : IsMetric (g p) :=
  hg.comp_param (σ := fun _ : ℝ => p) contDiffOn_const fun _ _ => hp

/-- A metric has isothermal coordinates at each point. -/
theorem exists_isothermalChart (o : Manifold.Orientation (𝓡 2) X) {g : MetricField X}
    (hg : IsMetric g) (x : X) :
    ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧ IsIsothermalChart o g e := by
  obtain ⟨U, N, F, hU, -, -, hxN, -, hF, -, -⟩ :=
    exists_isothermalChart_family o isOpen_univ hg (mem_univ (0 : ℝ)) x
  obtain ⟨e, hs, -, he⟩ := hF 0 (mem_of_mem_nhds hU)
  exact ⟨e, hs ▸ hxN, he⟩

/-- The differential of an isothermal function is invertible. -/
theorem IsIsothermalAt.bijective_mfderiv {g : MetricField X} {F : X → ℂ} {x : X}
    (h : IsIsothermalAt o g F x) : Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F x) := by
  have hb := (LinearMap.equivOfDetNeZero (coordDeriv o F x : ℂ →ₗ[ℝ] ℂ) h.2.1.ne').bijective
  have hc : Bijective fun v : ℂ =>
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F x ((orientedModel o x).symm v) := hb
  exact (Bijective.of_comp_iff _ (orientedModel o x).symm.bijective).1 hc

/-- The inverse of an isothermal coordinate is continuously differentiable. -/
theorem IsIsothermalChart.contMDiffOn_symm {g : MetricField X} {e : OpenPartialHomeomorph X ℂ}
    (he : IsIsothermalChart o g e) : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) 1 e.symm e.target := by
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  set x := e.symm z
  have hx : x ∈ e.source := e.map_target hz
  let c := chartAt Plane x
  have hxc : x ∈ c.source := mem_chart_source _ x
  let G : OpenPartialHomeomorph Plane ℂ := c.symm.trans e
  have hw : c x ∈ G.source := ⟨c.map_source hxc, by
    change c.symm (c x) ∈ e.source
    rwa [c.left_inv hxc]⟩
  have hGsymm : G.symm z = c x := rfl
  have hzG : z ∈ G.target := by
    have : G (c x) = z := by
      change e (c.symm (c x)) = z
      rw [c.left_inv hxc, e.right_inv hz]
    exact this ▸ G.map_source hw
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e x := (he.isIsothermalAt x hx).1
  have hC : ContDiffAt ℝ 1 G (c x) := by
    have := (contMDiffAt_iff.1 (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx))).2
    simpa [G, c, contDiffWithinAt_univ, comp_def, chartAt_self_eq] using this
  have hD : HasFDerivAt G (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x : Plane →L[ℝ] ℂ) (c x) := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x = fderiv ℝ G (c x) := by
      rw [hd.mfderiv]
      simp [G, c, writtenInExtChartAt, comp_def]
      rfl
    rw [h1]
    exact (hC.differentiableAt one_ne_zero).hasFDerivAt
  let D : Plane →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x
  let L := (LinearEquiv.ofBijective (D : Plane →ₗ[ℝ] ℂ)
    (he.isIsothermalAt x hx).bijective_mfderiv).toContinuousLinearEquiv
  have hinv : ContDiffAt ℝ 1 G.symm z := by
    refine G.contDiffAt_symm (f₀' := L) hzG ?_ (hGsymm ▸ hC)
    rw [hGsymm]
    exact hD
  refine contMDiffAt_iff.2 ⟨e.continuousAt_symm hz, ?_⟩
  simpa [G, c, contDiffWithinAt_univ, comp_def, chartAt_self_eq] using hinv

/-- A change of isothermal coordinates is complex differentiable. -/
theorem IsIsothermalChart.differentiableAt_transition {g : MetricField X}
    {e e' : OpenPartialHomeomorph X ℂ} (he : IsIsothermalChart o g e)
    (he' : IsIsothermalChart o g e') {z : ℂ} (hz : z ∈ (e.symm.trans e').source) :
    DifferentiableAt ℂ (e' ∘ e.symm) z := by
  obtain ⟨hz1, hz2⟩ := hz
  set x := e.symm z
  have hx : x ∈ e.source := e.map_target hz1
  have hd : DifferentiableAt ℝ (e' ∘ e.symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 ((he'.isIsothermalAt x hz2).1.comp z
      ((he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hz1)).mdifferentiableAt
        one_ne_zero))
  have hchain : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' x =
      (fderiv ℝ (e' ∘ e.symm) z).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x) := by
    have heq : (e' : X → ℂ) =ᶠ[𝓝 x] (e' ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp [e.left_inv hy]
    have hez : e x = z := e.right_inv hz1
    rw [heq.mfderiv_eq, mfderiv_comp x (by rw [hez]; exact hd.mdifferentiableAt)
      (he.isIsothermalAt x hx).1, hez, mfderiv_eq_fderiv]
    rfl
  obtain ⟨a, ha, hD⟩ := (he.isIsothermalAt x hx).exists_coordDeriv_eq
  obtain ⟨a', -, hD'⟩ := (he'.isIsothermalAt x hz2).exists_coordDeriv_eq
  have hval : ∀ v, fderiv ℝ (e' ∘ e.symm) z (coordDeriv o e x v) = coordDeriv o e' x v := fun v =>
    (ContinuousLinearMap.ext_iff.1 hchain ((orientedModel o x).symm v)).symm
  refine differentiableAt_of_wirtingerBar_eq_zero hd
    (eq_wirtinger_of_fderiv_apply (a := a' / a) (b := 0) fun w => ?_).2
  obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero (coordDeriv o e x : ℂ →ₗ[ℝ] ℂ)
    (he.isIsothermalAt x hx).2.1.ne').surjective w
  replace hv : coordDeriv o e x v = w := hv
  rw [← hv, hval, hD', hD]
  field_simp
  ring

end Local

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X) {g : MetricField X}

/-- An oriented surface with the complex structure of a metric. -/
def IsothermalSurface (_hg : IsMetric g) : Type :=
  let _ := o
  X

/-- A chosen isothermal coordinate at a point. -/
def isothermalChartAt (hg : IsMetric g) (x : X) : OpenPartialHomeomorph X ℂ :=
  (exists_isothermalChart o hg x).choose

variable {o} {hg : IsMetric g}

instance : TopologicalSpace (IsothermalSurface o hg) :=
  inferInstanceAs (TopologicalSpace X)

instance [T2Space X] : T2Space (IsothermalSurface o hg) :=
  inferInstanceAs (T2Space X)

instance [CompactSpace X] : CompactSpace (IsothermalSurface o hg) :=
  inferInstanceAs (CompactSpace X)

instance : ChartedSpace ℂ (IsothermalSurface o hg) where
  atlas := {e : OpenPartialHomeomorph X ℂ | IsIsothermalChart (X := X) o g e}
  chartAt x := isothermalChartAt (X := X) o hg x
  mem_chart_source x := (exists_isothermalChart o hg x).choose_spec.1
  chart_mem_atlas x := (exists_isothermalChart o hg x).choose_spec.2

instance [T2Space X] : RiemannSurface (IsothermalSurface o hg) where
  toIsManifold := by
    refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
    have hd : DifferentiableOn ℂ (e' ∘ e.symm) (e.symm.trans e').source := fun z hz =>
      (IsIsothermalChart.differentiableAt_transition he he' hz).differentiableWithinAt
    simpa using (hd.analyticOnNhd (e.symm.trans e').open_source).contDiffOn
      (n := ω) (e.symm.trans e').open_source.uniqueDiffOn
  toT2Space := inferInstance

variable (o hg) in
/-- The identity onto the surface with the complex structure. -/
def toIsothermal : X ≃ₜ IsothermalSurface o hg :=
  Homeomorph.refl X

/-- **The preferred charts are isothermal.** -/
theorem isIsothermalChart_chartAt (x : X) :
    (chartAt ℂ (toIsothermal o hg x) : IsothermalSurface o hg → ℂ) = isothermalChartAt o hg x ∧
      x ∈ (isothermalChartAt o hg x).source ∧
        IsIsothermalChart o g (isothermalChartAt o hg x) :=
  ⟨rfl, (exists_isothermalChart o hg x).choose_spec⟩

/-- Isothermal coordinates belong to the atlas. -/
theorem mem_maximalAtlas_of_isIsothermalChart [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    (he : IsIsothermalChart o g e) :
    (e : OpenPartialHomeomorph (IsothermalSurface o hg) ℂ) ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (IsothermalSurface o hg) :=
  IsManifold.subset_maximalAtlas he

section Map

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold (𝓡 2) ∞ Y]
  {o' : Manifold.Orientation (𝓡 2) Y} {g' : MetricField Y} {hg' : IsMetric g'}

variable (o hg o' hg') in
/-- A map of surfaces read between the Riemann surfaces of two metrics. -/
def isothermalMap (f : X → Y) : IsothermalSurface o hg → IsothermalSurface o' hg' :=
  toIsothermal o' hg' ∘ f ∘ (toIsothermal o hg).symm

/-- The map read in isothermal coordinates is continuously differentiable. -/
theorem contDiffAt_isothermal_coord {f : X → Y} {x : X} (hf : ContMDiffAt (𝓡 2) (𝓡 2) 1 f x)
    {e : OpenPartialHomeomorph X ℂ} (he : IsIsothermalChart o g e) (hx : x ∈ e.source)
    {e' : OpenPartialHomeomorph Y ℂ} (he' : IsIsothermalChart o' g' e') (hfx : f x ∈ e'.source) :
    ContDiffAt ℝ 1 (e' ∘ f ∘ e.symm) (e x) := by
  refine contMDiffAt_iff_contDiffAt.1 ?_
  have h1 := he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have h2 : ContMDiffAt (𝓡 2) (𝓡 2) 1 f (e.symm (e x)) := by rwa [e.left_inv hx]
  have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 1 e' (f (e.symm (e x))) := by
    rw [e.left_inv hx]
    exact he'.contMDiffOn.contMDiffAt (e'.open_source.mem_nhds hfx)
  exact h3.comp (e x) (h2.comp (e x) h1)

/-- A continuously differentiable map is one between the Riemann surfaces. -/
theorem contMDiffAt_isothermalMap {f : X → Y} {x : X} (hf : ContMDiffAt (𝓡 2) (𝓡 2) 1 f x) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (isothermalMap o hg o' hg' f) (toIsothermal o hg x) := by
  refine contMDiffAt_iff.2 ⟨hf.continuousAt, ?_⟩
  obtain ⟨-, hx, he⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) x
  obtain ⟨-, hfx, he'⟩ := isIsothermalChart_chartAt (o := o') (hg := hg') (f x)
  have h := contDiffAt_isothermal_coord hf he hx he' hfx
  exact h.contDiffWithinAt

/-- **The differential in isothermal coordinates** is that read in the oriented models. -/
theorem mfderiv_isothermalMap {f : X → Y} {x : X} (hf : ContMDiffAt (𝓡 2) (𝓡 2) 1 f x) (v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (isothermalMap o hg o' hg' f) (toIsothermal o hg x) : ℂ →L[ℝ] ℂ)
        (coordDeriv o (isothermalChartAt o hg x) x v) =
      coordDeriv o' (isothermalChartAt o' hg' (f x)) (f x)
        (orientedModel o' (f x) (planeDeriv f x ((orientedModel o x).symm v))) := by
  obtain ⟨-, hx, he⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) x
  obtain ⟨-, hfx, he'⟩ := isIsothermalChart_chartAt (o := o') (hg := hg') (f x)
  set e := isothermalChartAt o hg x
  set e' := isothermalChartAt o' hg' (f x)
  have hH := (contDiffAt_isothermal_coord hf he hx he' hfx).differentiableAt one_ne_zero
  have hM : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (isothermalMap o hg o' hg' f) (toIsothermal o hg x) =
      fderiv ℝ (e' ∘ f ∘ e.symm) (e x) := by
    rw [((contMDiffAt_isothermalMap hf).mdifferentiableAt one_ne_zero).mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hchain : (fderiv ℝ (e' ∘ f ∘ e.symm) (e x)).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x) =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' (f x)).comp (planeDeriv f x) := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((e' ∘ f ∘ e.symm) ∘ e) x =
        (fderiv ℝ (e' ∘ f ∘ e.symm) (e x)).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x) := by
      rw [mfderiv_comp x hH.mdifferentiableAt (he.isIsothermalAt x hx).1, mfderiv_eq_fderiv]
      rfl
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (e' ∘ f) x =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' (f x)).comp (planeDeriv f x) :=
      mfderiv_comp x (he'.isIsothermalAt (f x) hfx).1 (hf.mdifferentiableAt one_ne_zero)
    rw [← h1, ← h2]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [e.left_inv hy]
  rw [hM]
  change fderiv ℝ (e' ∘ f ∘ e.symm) (e x) (coordDeriv o e x v) = _
  exact (ContinuousLinearMap.ext_iff.1 hchain ((orientedModel o x).symm v)).trans
    (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e' (f x)) ((orientedModel o' (f x)).symm_apply_apply _).symm)

end Map

variable (o hg) in
/-- **The curve of a metric and marked points.** -/
def structCurve [T2Space X] [CompactSpace X] [ConnectedSpace X] {G n : ℕ}
    (hgen : Surface.genus X = G) (marks : Fin n → X) (hm : Injective marks)
    (hst : 3 ≤ 2 * G + n) : StableNodalCurve G n where
  carrier := IsothermalSurface o hg
  nodes := 0
  node := Fin.elim0
  mark := toIsothermal o hg ∘ marks
  injective_branch := fun p => Fin.elim0 p.1
  injective_mark := (toIsothermal o hg).injective.comp hm
  mark_ne_branch := fun _ p => Fin.elim0 p.1
  connected := by
    have : ConnectedSpace (IsothermalSurface o hg) := ‹ConnectedSpace X›
    exact (Quot.mk_surjective).connectedSpace continuous_quot_mk
  genus_eq := by
    have : ConnectedSpace (IsothermalSurface o hg) := ‹ConnectedSpace X›
    let : Unique (ConnectedComponents (IsothermalSurface o hg)) :=
      uniqueOfSubsingleton (ConnectedComponents.mk (toIsothermal o hg (Classical.arbitrary X)))
    rw [finsum_unique, Nat.card_unique]
    congr 1
    rw [Nat.add_zero, ← hgen]
    exact genus_eq_of_homeomorph (((Homeomorph.setCongr
      (eq_univ_of_forall fun y => Subsingleton.elim (ConnectedComponents.mk y) default)).trans
        (Homeomorph.Set.univ (IsothermalSurface o hg))).trans (toIsothermal o hg).symm)
  stable := fun x _ => by
    have : ConnectedSpace (IsothermalSurface o hg) := ‹ConnectedSpace X›
    have hu : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
    have hg' : Surface.genus (connectedComponent x) = G := by
      rw [← hgen, hu]
      exact genus_eq_of_homeomorph ((Homeomorph.Set.univ _).trans (toIsothermal o hg).symm)
    rw [hg']
    have hn : Nat.card {i // toIsothermal o hg (marks i) ∈ connectedComponent x} = n :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv fun i => hu ▸ mem_univ _)).trans (Nat.card_fin n)
    simp only [comp_apply]
    omega

end StableMappingClass.Recon
