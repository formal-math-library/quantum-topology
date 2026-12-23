/-
One-forms on a surface given by their coefficients in the holomorphic charts.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms

/-!
# Forms by coefficients as fields of covectors

A smooth surface with a second, complex atlas reads a family of coefficients in the charts as the
field `θ dz`, or `σ dz̄` for coefficients of type `(0, 1)`.  The first reading takes the holomorphic
families onto the holomorphic one-forms, and the differential of a function is the sum of the
readings of `∂` and `∂̄`.

## Main definitions

* `FarTopology.ConformalBlocks.HasRegularCharts`: the complex charts are regular for the smooth
  structure.
* `FarTopology.ConformalBlocks.covectorOfForm`, `FarTopology.ConformalBlocks.covectorOfConjForm`.

## Main results

* `FarTopology.ConformalBlocks.mfderiv_eq_covector`: the differential of a function.
* `FarTopology.ConformalBlocks.exists_covectorOfForm_eq`: all holomorphic forms are so read.
-/

open Set Filter StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X]

variable (X) in
/-- The complex charts are differentiable for the smooth structure of the surface, with onto
differentials. -/
def HasRegularCharts : Prop :=
  ∀ e ∈ atlas ℂ X, ∀ y ∈ e.source,
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e y ∧ Function.Surjective (coordinateDifferential e y)

/-- The field `θ dz` of a family of coefficients. -/
def covectorOfForm : (atlas ℂ X → ℂ → ℂ) →ₗ[ℂ] CovectorField X where
  toFun θ y := θ (chartMem y) (chartAt ℂ y y) • coordinateDifferential (chartAt ℂ y) y
  map_add' _ _ := funext fun _ => ContinuousLinearMap.ext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => ContinuousLinearMap.ext fun _ => mul_assoc ..

/-- The field `σ dz̄` of a family of coefficients. -/
def covectorOfConjForm : (atlas ℂ X → ℂ → ℂ) →ₗ[ℂ] CovectorField X where
  toFun σ y := σ (chartMem y) (chartAt ℂ y y) •
    (Complex.conjCLE.toContinuousLinearMap.comp (coordinateDifferential (chartAt ℂ y) y))
  map_add' _ _ := funext fun _ => ContinuousLinearMap.ext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => ContinuousLinearMap.ext fun _ => mul_assoc ..

variable [RiemannSurface X]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [RiemannSurface X] in
/-- A change of holomorphic charts is differentiable where it is defined. -/
theorem differentiableOn_maximalAtlas_change {e e' : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) :
    DifferentiableOn ℂ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have h := IsManifold.compatible_of_mem_maximalAtlas he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  simpa using h.1.differentiableOn (by simp)

/-- A holomorphic chart is differentiable for the smooth structure. -/
theorem HasRegularCharts.mdifferentiableAt (hC : HasRegularCharts X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {y : X}
    (hy : y ∈ e.source) : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e y := by
  have hc := mem_chart_source ℂ y
  have hd := (differentiableOn_maximalAtlas_change (IsManifold.chart_mem_maximalAtlas y) he
    ).differentiableAt (((chartAt ℂ y).symm ≫ₕ e).open_source.mem_nhds
      ⟨(chartAt ℂ y).map_source hc, by simpa [(chartAt ℂ y).left_inv hc] using hy⟩)
  refine ((hd.restrictScalars ℝ).mdifferentiableAt.comp y
    (hC _ (chart_mem_atlas ℂ y) y hc).1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ y).open_source.mem_nhds hc] with x hx
  simp [(chartAt ℂ y).left_inv hx]

/-- **The differential of a function** is `∂ de + ∂̄ conj de`. -/
theorem mfderiv_eq_wirtinger (hC : HasRegularCharts X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {y : X} (hy : y ∈ e.source) {G : X → ℂ}
    (hG : DifferentiableAt ℝ (G ∘ e.symm) (e y)) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential G y v =
      wirtinger (G ∘ e.symm) (e y) * coordinateDifferential e y v +
        wirtingerBar (G ∘ e.symm) (e y) * conj (coordinateDifferential e y v) := by
  have hev : G =ᶠ[𝓝 y] (G ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with x hx
    simp [e.left_inv hx]
  unfold coordinateDifferential
  rw [hev.mfderiv_eq, mfderiv_comp y hG.mdifferentiableAt (hC.mdifferentiableAt he hy),
    mfderiv_eq_fderiv]
  exact fderiv_apply_eq _ _ _

/-- The differentials of two charts differ by the derivative of the change. -/
theorem coordinateDifferential_change (hC : HasRegularCharts X)
    {e e' : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {y : X} (hy : y ∈ e.source)
    (hy' : y ∈ e'.source) (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential e' y v =
      deriv (e.symm ≫ₕ e') (e y) * coordinateDifferential e y v := by
  have hd := (differentiableOn_maximalAtlas_change he he').differentiableAt
    ((e.symm ≫ₕ e').open_source.mem_nhds
      ⟨e.map_source hy, by simpa [e.left_inv hy] using hy'⟩)
  rw [mfderiv_eq_wirtinger hC he hy (show DifferentiableAt ℝ ((e' : X → ℂ) ∘ e.symm) (e y) from
      hd.restrictScalars ℝ),
    show ((e' : X → ℂ) ∘ e.symm) = (e.symm ≫ₕ e') from rfl,
    (wirtinger_of_differentiableAt hd).1, (wirtinger_of_differentiableAt hd).2, zero_mul,
    add_zero]

/-- The differential of a holomorphic chart takes the value one. -/
theorem HasRegularCharts.exists_eq_one (hC : HasRegularCharts X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {y : X} (hy : y ∈ e.source) :
    ∃ v, coordinateDifferential e y v = 1 := by
  obtain ⟨v, hv⟩ := (hC _ (chart_mem_atlas ℂ y) y (mem_chart_source ℂ y)).2 1
  have h := coordinateDifferential_change hC he (IsManifold.chart_mem_maximalAtlas y) hy
    (mem_chart_source ℂ y) v
  have hne : coordinateDifferential e y v ≠ 0 := fun h0 => by
    rw [h0, mul_zero, hv] at h
    exact one_ne_zero h
  have h' := coordinateDifferential_change hC (IsManifold.chart_mem_maximalAtlas y) he
    (mem_chart_source ℂ y) hy
  obtain ⟨w, hw⟩ := (hC _ (chart_mem_atlas ℂ y) y (mem_chart_source ℂ y)).2
    (coordinateDifferential e y v)⁻¹
  refine ⟨w, ?_⟩
  rw [h' w, hw]
  have := h' v
  rw [hv, mul_one] at this
  rw [← this, mul_inv_cancel₀ hne]

/-- Two coefficients of one covector in a chart are equal. -/
theorem HasRegularCharts.eq_of_mul_eq (hC : HasRegularCharts X) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {y : X} (hy : y ∈ e.source) {a b : ℂ}
    (h : ∀ v, a * coordinateDifferential e y v = b * coordinateDifferential e y v) : a = b := by
  obtain ⟨v, hv⟩ := hC.exists_eq_one he hy
  simpa [hv] using h v

/-- The field of a family in a chart of the atlas, at a point where the family transforms as a
form. -/
theorem covectorOfForm_apply (hC : HasRegularCharts X) {θ : atlas ℂ X → ℂ → ℂ} {y : X}
    (hθ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z = y →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    (e : atlas ℂ X) (hy : y ∈ e.1.source) (v : TangentSpace (𝓡 2) y) :
    covectorOfForm θ y v = θ e (e.1 y) * coordinateDifferential e.1 y v := by
  have hc := mem_chart_source ℂ y
  have hz : chartAt ℂ y y ∈ ((chartAt ℂ y).symm.trans e.1).source :=
    ⟨(chartAt ℂ y).map_source hc, by simpa [(chartAt ℂ y).left_inv hc] using hy⟩
  show θ (chartMem y) (chartAt ℂ y y) * coordinateDifferential (chartAt ℂ y) y v = _
  rw [hθ e (chartMem y) _ hz ((chartAt ℂ y).left_inv hc),
    coordinateDifferential_change hC (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.subset_maximalAtlas e.2) hc hy,
    show ((chartMem y).1.symm.trans e.1) (chartAt ℂ y y) = e.1 y by
      simp [(chartAt ℂ y).left_inv hc]]
  exact mul_assoc ..

/-- The conjugate field of a family of type `(0, 1)` in a chart of the atlas. -/
theorem covectorOfConjForm_apply (hC : HasRegularCharts X) {σ : atlas ℂ X → ℂ → ℂ} {y : X}
    (hσ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z = y →
      σ e' z = σ e ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z))
    (e : atlas ℂ X) (hy : y ∈ e.1.source) (v : TangentSpace (𝓡 2) y) :
    covectorOfConjForm σ y v = σ e (e.1 y) * conj (coordinateDifferential e.1 y v) := by
  have hc := mem_chart_source ℂ y
  have hz : chartAt ℂ y y ∈ ((chartAt ℂ y).symm.trans e.1).source :=
    ⟨(chartAt ℂ y).map_source hc, by simpa [(chartAt ℂ y).left_inv hc] using hy⟩
  show σ (chartMem y) (chartAt ℂ y y) * conj (coordinateDifferential (chartAt ℂ y) y v) = _
  rw [hσ e (chartMem y) _ hz ((chartAt ℂ y).left_inv hc),
    coordinateDifferential_change hC (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.subset_maximalAtlas e.2) hc hy,
    show ((chartMem y).1.symm.trans e.1) (chartAt ℂ y y) = e.1 y by
      simp [(chartAt ℂ y).left_inv hc], map_mul]
  exact mul_assoc ..

/-- **A family holomorphic on an open set is a form holomorphic there.** -/
theorem isHolomorphicFormOn_covectorOfForm (hC : HasRegularCharts X) {U : Set X} (hU : IsOpen U)
    {θ : atlas ℂ X → ℂ → ℂ}
    (hd : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ U → DifferentiableAt ℂ (θ e) z)
    (hθ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∈ U →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) :
    IsHolomorphicFormOn (covectorOfForm θ) U := by
  intro e he
  -- the coefficient in `e`, from that in a chart of the atlas
  have hval : ∀ (c : atlas ℂ X) (y : X), y ∈ e.source → y ∈ c.1.source → y ∈ U → ∀ v,
      covectorOfForm θ y v =
        θ c (c.1 y) * deriv (e.symm ≫ₕ c.1) (e y) * coordinateDifferential e y v := by
    intro c y hy hyc hyU v
    rw [covectorOfForm_apply hC (fun a b z hz h => hθ a b z hz (h ▸ hyU)) c hyc,
      coordinateDifferential_change hC he (IsManifold.subset_maximalAtlas c.2) hy hyc, mul_assoc]
  refine ⟨fun w => θ (chartMem (e.symm w)) (chartAt ℂ (e.symm w) (e.symm w)) *
    deriv (e.symm ≫ₕ chartAt ℂ (e.symm w)) w, ?_, fun y hy v => ?_⟩
  · rintro w ⟨y, ⟨hy, hyU⟩, rfl⟩
    set c := chartMem y
    have hyc : y ∈ c.1.source := mem_chart_source ℂ y
    have hw : e y ∈ (e.symm ≫ₕ c.1).source :=
      ⟨e.map_source hy, by simpa [e.left_inv hy] using hyc⟩
    have hd' := differentiableOn_maximalAtlas_change he (IsManifold.subset_maximalAtlas c.2)
    have h1 : DifferentiableAt ℂ (fun w => θ c ((e.symm ≫ₕ c.1) w) * deriv (e.symm ≫ₕ c.1) w)
        (e y) := by
      refine (DifferentiableAt.comp (e y) ?_
        (hd'.differentiableAt ((e.symm ≫ₕ c.1).open_source.mem_nhds hw))).mul
        ((hd'.deriv (e.symm ≫ₕ c.1).open_source).differentiableAt
          ((e.symm ≫ₕ c.1).open_source.mem_nhds hw))
      refine hd c _ ((e.symm ≫ₕ c.1).map_source hw).1 ?_
      simpa [e.left_inv hy, c.1.left_inv hyc] using hyU
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(e.symm ≫ₕ c.1).open_source.mem_nhds hw,
      (e.continuousAt_symm (e.map_source hy)).preimage_mem_nhds
        (hU.mem_nhds (by rwa [e.left_inv hy]))] with w hw' hwU
    have hx : e.symm w ∈ e.source := e.map_target hw'.1
    refine hC.eq_of_mul_eq he hx fun v => ?_
    have h2 := (hval (chartMem (e.symm w)) _ hx (mem_chart_source ℂ _) hwU v).symm.trans
      (hval c _ hx hw'.2 hwU v)
    simpa [e.right_inv hw'.1] using h2
  · rw [hval (chartMem y) y hy.1 (mem_chart_source ℂ y) hy.2 v]
    simp only [e.left_inv hy.1]

/-- The field of a holomorphic family is a holomorphic form. -/
theorem covectorOfForm_mem (hC : HasRegularCharts X) {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ RiemannSurface.holomorphicOneForms X) :
    covectorOfForm θ ∈ holomorphicForms X :=
  isHolomorphicFormOn_covectorOfForm hC isOpen_univ
    (fun e _ hz _ => (hθ e e).1.differentiableAt (e.1.open_target.mem_nhds hz))
    fun e e' z hz _ => (hθ e e').2.2 z hz

/-- The field of a holomorphic family determines it. -/
theorem covectorOfForm_injOn (hC : HasRegularCharts X) :
    InjOn covectorOfForm (RiemannSurface.holomorphicOneForms X : Set (atlas ℂ X → ℂ → ℂ)) := by
  intro θ hθ θ' hθ' h
  funext e z
  by_cases hz : z ∈ e.1.target
  · refine hC.eq_of_mul_eq (IsManifold.subset_maximalAtlas e.2) (e.1.map_target hz) fun v => ?_
    have h1 := covectorOfForm_apply hC (fun a b w hw _ => (hθ a b).2.2 w hw) e (e.1.map_target hz) v
    have h2 := covectorOfForm_apply hC (fun a b w hw _ => (hθ' a b).2.2 w hw) e (e.1.map_target hz) v
    rw [e.1.right_inv hz] at h1 h2
    rw [← h1, ← h2, h]
  · rw [(hθ e e).2.1 hz, (hθ' e e).2.1 hz]

/-- **Every holomorphic form is the field of a holomorphic family.** -/
theorem exists_covectorOfForm_eq (hC : HasRegularCharts X) {η : CovectorField X}
    (hη : η ∈ holomorphicForms X) :
    ∃ θ ∈ RiemannSurface.holomorphicOneForms X, covectorOfForm θ = η := by
  choose f hf hfη using fun e : atlas ℂ X => hη e.1 (IsManifold.subset_maximalAtlas e.2)
  simp only [inter_univ] at hf hfη
  have htr : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      f e' z = f e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
    intro e e' z hz
    have hy : e'.1.symm z ∈ e'.1.source := e'.1.map_target hz.1
    refine hC.eq_of_mul_eq (IsManifold.subset_maximalAtlas e'.2) hy fun v => ?_
    have h1 := hfη e' _ hy v
    rw [hfη e _ (show e'.1.symm z ∈ e.1.source from hz.2) v, coordinateDifferential_change hC (IsManifold.subset_maximalAtlas e'.2)
      (IsManifold.subset_maximalAtlas e.2) hy hz.2, e'.1.right_inv hz.1, ← mul_assoc] at h1
    exact h1.symm
  refine ⟨fun e => e.1.target.indicator (f e), fun e e' => ⟨?_, fun z hz => indicator_of_notMem hz _,
    fun z hz => ?_⟩, funext fun y => ContinuousLinearMap.ext fun v => ?_⟩
  · exact ((e.1.image_source_eq_target ▸ hf e)).congr fun z hz => indicator_of_mem hz _
  · simp only
    rw [indicator_of_mem (show z ∈ e'.1.target from hz.1),
      indicator_of_mem (show (e'.1.symm.trans e.1) z ∈ e.1.target from e.1.map_source hz.2)]
    exact htr e e' z hz
  · show (chartAt ℂ y).target.indicator (f (chartMem y)) (chartAt ℂ y y) *
      coordinateDifferential (chartAt ℂ y) y v = _
    rw [indicator_of_mem (mem_chart_target ℂ y)]
    exact (hfη (chartMem y) y (mem_chart_source ℂ y) v).symm

/-- **The differential of a function** differentiable in the charts at a point is the sum of the
fields of `∂` and `∂̄`. -/
theorem mfderiv_eq_covector (hC : HasRegularCharts X) {G : X → ℂ} {y : X}
    (hG : DifferentiableAt ℝ (G ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) :
    coordinateDifferential G y = covectorOfForm (del G) y + covectorOfConjForm (dbar G) y := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [mfderiv_eq_wirtinger hC (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y) hG v]
  show _ = del G (chartMem y) (chartAt ℂ y y) * _ + dbar G (chartMem y) (chartAt ℂ y y) * _
  simp only [del, dbar, indicator_of_mem (mem_chart_target ℂ y)]
  rfl

end FarTopology.ConformalBlocks

namespace FarTopology.ConformalBlocks.ComplexStructure

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The charts of a complex structure are regular. -/
theorem hasRegularCharts (C : ComplexStructure S) :
    letI := C.chartedSpace
    HasRegularCharts S.carrier := fun e he y hy => by
  let := C.chartedSpace
  refine ⟨((C.contMDiffOn_chart e he).contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt
    (by simp), fun w => ?_⟩
  obtain ⟨A, hA, -⟩ := C.preservesAt_chart e he y hy
  exact ⟨A.symm w, (hA _).symm.trans (A.apply_symm_apply w)⟩

end FarTopology.ConformalBlocks.ComplexStructure

end
