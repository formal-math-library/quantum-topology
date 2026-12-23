/-
Holomorphic forms along a smooth family of complex structures, told apart by their periods.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Regularity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyChange
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyClosed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily

/-!
# Holomorphic forms along a family

On the curve of one parameter the holomorphic forms of the nearby structures are closed forms
`(∂u + k + h) dz + (∂̄u + k̄) dz̄` solving the Beltrami equation, and can be chosen smooth in the
parameter.  Finitely many loops dual to a Lagrangian subgroup tell them apart, so near the
parameter a holomorphic form with given smooth periods on these loops has smooth coefficients in
the smooth basis.

## Main definitions

* `FarTopology.ConformalBlocks.IsSmoothFormFamilyOn`: smooth families of one-forms.
* `FarTopology.ConformalBlocks.ComplexStructure.IsBeltramiSolution`: the equation.
* `FarTopology.ConformalBlocks.ComplexStructure.closedForm`: the closed forms of the data.

## Main results

* `FarTopology.ConformalBlocks.ComplexStructure.exists_beltramiFamily`: smooth solutions.
* `FarTopology.ConformalBlocks.ComplexStructure.contDiffOn_closedForm`: smoothness of the forms.
* `FarTopology.ConformalBlocks.ComplexStructure.exists_spanningFamily`: for periods.
* `FarTopology.ConformalBlocks.ComplexStructure.isHolomorphicFormOn_add_closedForm`: holomorphy.
* `FarTopology.ConformalBlocks.ComplexStructure.exists_holomorphicFamilies`: the smooth basis.
-/

open AlgebraicTopology BordismB Filter Set StableMappingClass.Moduli RiemannSurface
  FarTopology.Beltrami
open UniformSpace (Completion)
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A family of one-forms is smooth on a set of parameters and points: in each chart of the surface
it depends smoothly on parameter and point there. -/
def IsSmoothFormFamilyOn {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ω : P → CovectorField X) (O : Set (P × X)) : Prop :=
  ∀ x, ContDiffOn ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 2) =>
    (Ω q.1 ((extChartAt (𝓡 2) x).symm q.2)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) x).symm q.2))
    {q | q.2 ∈ (extChartAt (𝓡 2) x).target ∧ (q.1, (extChartAt (𝓡 2) x).symm q.2) ∈ O}

variable {S : BordismB.ClosedOrientedManifold 2} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The complex structures of a smooth family of pointed curves form one. -/
theorem PointedCurve.IsSmoothFamily.hasCoordinateFamilies {T : MarkedSurface} {m : ℕ}
    {c : P → PointedCurve T m} (hc : PointedCurve.IsSmoothFamily c) :
    HasCoordinateFamilies fun p => (c p).complexStructure :=
  fun p x => hc.1 p x

namespace ComplexStructure

variable (C₀ C' : ComplexStructure S)

/-- The data `d` on the curve of `C₀` solve the Beltrami equation of `C'` with right side `σ`. -/
def IsBeltramiSolution (d : ClosedData C₀.Curve) (σ : atlas ℂ C₀.Curve → ℂ → ℂ) : Prop :=
  ∀ e z, (parts d.1).coeff e z -
    coefficientOf (C₀.change C') e z * conj ((firstPart d).coeff e z) = σ e z

/-- The closed form of the data, on the surface. -/
def closedForm : ClosedData C₀.Curve →ₗ[ℝ] CovectorField S.carrier :=
  letI := C₀.chartedSpace
  haveI := C₀.isRiemannSurface
  closedField (X := S.carrier)

/-- The integral of the closed form along a loop, as a linear map of the data. -/
def period {γ : ℝ → S.carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    ClosedData C₀.Curve →ₗ[ℝ] ℂ :=
  letI := C₀.chartedSpace
  haveI := C₀.isRiemannSurface
  periodAlong (X := S.carrier) C₀.hasRegularCharts C₀.contMDiffOn_chart hγ

/-- The integral is that of the closed form. -/
theorem period_apply {γ : ℝ → S.carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (d : ClosedData C₀.Curve) : C₀.period hγ d = pathIntegral (C₀.closedForm d) γ :=
  rfl

/-- Near each point of a chart the closed form is the differential of a function with the parts
as Wirtinger derivatives. -/
theorem exists_primitive_closedForm (d : ClosedData C₀.Curve) (e : atlas ℂ C₀.Curve) {z : ℂ}
    (hz : z ∈ e.1.target) :
    ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧ Metric.ball z r ⊆ e.1.target ∧ ∀ w ∈ Metric.ball z r,
      DifferentiableAt ℝ F w ∧ wirtinger F w = conj ((firstPart d).coeff e w) ∧
        wirtingerBar F w = (parts d.1).coeff e w ∧
        C₀.closedForm d (e.1.symm w : S.carrier) = coordinateDifferential
          (fun x : S.carrier => F (e.1 x)) (e.1.symm w : S.carrier) := by
  let := C₀.chartedSpace
  have := C₀.isRiemannSurface
  exact exists_primitive (X := S.carrier) C₀.hasRegularCharts d e hz

/-- **Holomorphic corrections**: where the defect `∂̄G - μ ∂G` of a function cancels the right
side, the differential of the function plus the closed form is holomorphic for the second
structure. -/
theorem isHolomorphicFormOn_add_closedForm {d : ClosedData C₀.Curve}
    {σ : atlas ℂ C₀.Curve → ℂ → ℂ} (hd : C₀.IsBeltramiSolution C' d σ) {G : S.carrier → ℂ}
    {W : Set S.carrier} (hW : IsOpen W)
    (hG : ∀ (e : atlas ℂ C₀.Curve) (z : ℂ), z ∈ e.1.target → (e.1.symm z : S.carrier) ∈ W →
      DifferentiableAt ℝ (fun w => G (e.1.symm w)) z ∧
        σ e z + (wirtingerBar (fun w => G (e.1.symm w)) z -
          coefficientOf (C₀.change C') e z * wirtinger (fun w => G (e.1.symm w)) z) = 0) :
    letI := C'.chartedSpace
    IsHolomorphicFormOn (fun y => coordinateDifferential G y + C₀.closedForm d y) W := by
  let := C'.chartedSpace
  have := C'.isRiemannSurface
  refine isHolomorphicFormOn_of_locally C'.hasRegularCharts fun x hx => ?_
  set e : atlas ℂ C₀.Curve := chartMem (X := C₀.Curve) x
  have hxe : x ∈ e.1.source := mem_chart_source ℂ (M := C₀.Curve) x
  obtain ⟨r, F, hr, hball, hF⟩ := C₀.exists_primitive_closedForm d e (e.1.map_source hxe)
  set N : Set S.carrier := (e.1.source ∩ e.1 ⁻¹' Metric.ball (e.1 x) r) ∩ W
  have hN : IsOpen N := (e.1.isOpen_inter_preimage Metric.isOpen_ball).inter hW
  have he' : ∀ {y}, y ∈ N → (e.1.symm (e.1 y) : S.carrier) = y := fun hy => e.1.left_inv hy.1.1
  have hGN : ∀ y ∈ N, DifferentiableAt ℝ (fun w => G (e.1.symm w)) (e.1 y) ∧
      σ e (e.1 y) + (wirtingerBar (fun w => G (e.1.symm w)) (e.1 y) -
        coefficientOf (C₀.change C') e (e.1 y) * wirtinger (fun w => G (e.1.symm w)) (e.1 y)) = 0 :=
    fun y hy => hG e _ (e.1.map_source hy.1.1) (by rw [he' hy]; exact hy.2)
  set H : S.carrier → ℂ := fun y => G y + F (e.1 y)
  have hH : ∀ y ∈ N, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.carrier) H y := by
    intro y hy
    have hw : e.1 y ∈ e.1.target := e.1.map_source hy.1.1
    obtain ⟨hFd, h1, h2, -⟩ := hF _ hy.1.2
    obtain ⟨hGd, hGeq⟩ := hGN y hy
    have hev : (fun w => H (e.1.symm w)) =ᶠ[𝓝 (e.1 y)] fun w => G (e.1.symm w) + F w := by
      filter_upwards [e.1.open_target.mem_nhds hw] with w hw'
      exact congrArg (fun u => G (e.1.symm w) + F u) (e.1.right_inv hw')
    have h := C₀.mdifferentiableAt_of_wirtingerBar_eq C' (f := H) e hw
      ((hGd.add hFd).congr_of_eventuallyEq hev) (by
        have h3 := hd e (e.1 y)
        rw [(wirtinger_congr hev).1, (wirtinger_congr hev).2, (wirtinger_add hGd hFd).1,
          (wirtinger_add hGd hFd).2, h1, h2]
        linear_combination h3 + hGeq)
    rwa [he' hy] at h
  have hxN : x ∈ N := ⟨⟨hxe, Metric.mem_ball_self hr⟩, hx⟩
  obtain ⟨g, hg, hev⟩ := (isHolomorphicFormOn_coordinateDifferential C'.hasRegularCharts hN
    hH).exists_analyticAt hN (IsManifold.chart_mem_maximalAtlas (M := S.carrier) x)
    ⟨mem_chart_source ℂ (M := S.carrier) x, hxN⟩
  refine ⟨_, IsManifold.chart_mem_maximalAtlas (M := S.carrier) x,
    mem_chart_source ℂ (M := S.carrier) x, g, hg, ?_⟩
  filter_upwards [hev, hN.mem_nhds hxN] with y hy hyN v
  obtain ⟨hFd, -, -, h⟩ := hF _ hyN.1.2
  rw [he' hyN] at h
  have hed : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (e.1 : S.carrier → ℂ) y :=
    ((C₀.contMDiffOn_chart e.1 e.2).contMDiffAt
      (e.1.open_source.mem_nhds hyN.1.1)).mdifferentiableAt (by simp)
  have hG₁ : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) G y := by
    refine ((hGN y hyN).1.mdifferentiableAt.comp y hed).congr_of_eventuallyEq ?_
    filter_upwards [e.1.open_source.mem_nhds hyN.1.1] with w hw
    exact congrArg G (e.1.left_inv hw).symm
  have hsum : coordinateDifferential H y =
      coordinateDifferential G y + coordinateDifferential (fun u : S.carrier => F (e.1 u)) y :=
    (hG₁.hasMFDerivAt.add (hFd.mdifferentiableAt.comp y hed).hasMFDerivAt).mfderiv
  rw [← hy v, hsum, h]

/-- **Where the right side vanishes the closed form is holomorphic for the second structure.** -/
theorem isHolomorphicFormOn_closedForm {d : ClosedData C₀.Curve} {σ : atlas ℂ C₀.Curve → ℂ → ℂ}
    (hd : C₀.IsBeltramiSolution C' d σ) {W : Set S.carrier} (hW : IsOpen W)
    (hσ : ∀ (e : atlas ℂ C₀.Curve) (z : ℂ), z ∈ e.1.target → (e.1.symm z : S.carrier) ∈ W →
      σ e z = 0) :
    letI := C'.chartedSpace
    IsHolomorphicFormOn (C₀.closedForm d) W := by
  let := C'.chartedSpace
  have h := C₀.isHolomorphicFormOn_add_closedForm C' hd (G := fun _ => 0) hW fun e z hz hzW =>
    ⟨differentiableAt_const _, by
      obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ) (x := z))
      rw [h1, h2, hσ e z hz hzW]
      simp⟩
  convert h using 1
  funext y
  rw [show coordinateDifferential (fun _ : S.carrier => (0 : ℂ)) y = 0 from mfderiv_const, zero_add]

/-- **Forms with smooth parts are smooth**: where both parts are smooth in parameter and point,
so is the closed form in every chart of the surface. -/
theorem contDiffOn_closedForm {U : Set P} (hU : IsOpen U) {d : P → ClosedData C₀.Curve}
    (hd : ∀ e : atlas ℂ C₀.Curve,
      ContDiffOn ℝ ∞ (fun q : P × ℂ => conj ((firstPart (d q.1)).coeff e q.2)) (U ×ˢ e.1.target) ∧
        ContDiffOn ℝ ∞ (fun q : P × ℂ => (parts (d q.1).1).coeff e q.2) (U ×ˢ e.1.target)) :
    IsSmoothFormFamilyOn (fun p => C₀.closedForm (d p)) (U ×ˢ univ) := by
  intro x
  let := C₀.chartedSpace
  have := C₀.isRiemannSurface
  set φ := extChartAt (𝓡 2) x
  rintro ⟨p, z⟩ ⟨hz, hp, -⟩
  set e : atlas ℂ C₀.Curve := chartMem (X := C₀.Curve) (φ.symm z)
  set W := φ.target ∩ φ.symm ⁻¹' (show Set S.carrier from e.1.source)
  have hWo : IsOpen W := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) e.1.open_source
  have hzW : z ∈ W := ⟨hz, mem_chart_source ℂ (M := C₀.Curve) (φ.symm z)⟩
  set T : EuclideanSpace ℝ (Fin 2) → ℂ := fun w => e.1 (φ.symm w)
  have hT : ContDiffOn ℝ ∞ T W := contMDiffOn_iff_contDiffOn.1
    (((C₀.contMDiffOn_chart e.1 e.2)).comp ((contMDiffOn_extChartAt_symm (n := ∞) x).mono
      inter_subset_left) fun w hw => hw.2)
  have hUW : IsOpen (U ×ˢ W) := hU.prod hWo
  have hA : ContDiffOn ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 2) => fderiv ℝ T q.2) (U ×ˢ W) :=
    (hT.fderiv_of_isOpen hWo le_rfl).comp contDiffOn_snd fun q hq => hq.2
  have hcomp : ∀ {f : P × ℂ → ℂ}, ContDiffOn ℝ ∞ f (U ×ˢ e.1.target) →
      ContDiffOn ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 2) => f (q.1, T q.2)) (U ×ˢ W) :=
    fun hf => hf.comp (contDiffOn_fst.prodMk (hT.comp contDiffOn_snd fun q hq => hq.2))
      fun q hq => ⟨hq.1, e.1.map_source hq.2.2⟩
  refine ContDiffAt.contDiffWithinAt ((((hcomp (hd e).1).smul hA).add ((hcomp (hd e).2).smul
    ((contDiffOn_const (c := (Complex.conjCLE : ℂ →L[ℝ] ℂ))).clm_comp hA))).congr
      (fun q hq => ?_) |>.contDiffAt (hUW.mem_nhds ⟨hp, hzW⟩))
  have hd1 : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (e.1 : S.carrier → ℂ)
      (φ.symm q.2) :=
    ((C₀.contMDiffOn_chart e.1 e.2).contMDiffAt (e.1.open_source.mem_nhds hq.2.2)).mdifferentiableAt
      (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm q.2 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hq.2.1)).mdifferentiableAt (by simp)
  refine ContinuousLinearMap.ext fun a => ?_
  have hT' : coordinateDifferential (X := S.carrier) e.1 (φ.symm q.2)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm q.2 a) = fderiv ℝ T q.2 a := by
    refine (mfderiv_comp_apply q.2 hd1 hd2 a).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  refine (closedField_apply (X := S.carrier) C₀.hasRegularCharts (d q.1) e hq.2.2
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm q.2 a)).trans ?_
  exact (congrArg (fun b : ℂ => conj ((firstPart (d q.1)).coeff e (e.1 (φ.symm q.2))) * b +
    (parts (d q.1).1).coeff e (e.1 (φ.symm q.2)) * conj b) hT').trans rfl

variable {Cs : P → ComplexStructure S} [FiniteDimensional ℝ P]

/-- **Smooth solutions**: for smooth right sides and a fixed form `h` there are solutions on the
curve of one parameter whose parts are smooth in the energy space and in parameter and point. -/
theorem exists_beltramiFamily (hCs : HasCoordinateFamilies Cs) (p₀ : P)
    {σ : P → atlas ℂ (Cs p₀).Curve → ℂ → ℂ} (hσ : ∀ p, σ p ∈ zeroOneForms (Cs p₀).Curve)
    {U : Set P} (hU : IsOpen U) (hσs : IsSmoothFamilyOn σ U)
    (h : holomorphicOneForms (Cs p₀).Curve) :
    ∃ d : P → ClosedData (Cs p₀).Curve, (∀ p, (d p).2 = h) ∧
      (∀ p, (Cs p₀).IsBeltramiSolution (Cs p) (d p) (σ p)) ∧
      ContDiffOn ℝ ∞ (fun p => (parts (d p).1 : EnergySpace (Cs p₀).Curve)) U ∧
      ∀ e : atlas ℂ (Cs p₀).Curve,
        ContDiffOn ℝ ∞ (fun q : P × ℂ => conj ((firstPart (d q.1)).coeff e q.2))
          (U ×ˢ e.1.target) ∧
        ContDiffOn ℝ ∞ (fun q : P × ℂ => (parts (d q.1).1).coeff e q.2) (U ×ˢ e.1.target) := by
  set μ : P → atlas ℂ (Cs p₀).Curve → ℂ → ℂ := coefficientFamily Cs p₀
  have hμ : ∀ p, IsCoefficient (μ p) := fun p =>
    isCoefficient_coefficientOf ((Cs p₀).isPositiveChange_change (Cs p))
  have hμs : IsSmoothFamilyOn μ U := fun e =>
    (isSmoothFamilyOn_coefficientFamily hCs p₀ e).mono (prod_mono (subset_univ U) Subset.rfl)
  set τ : P → atlas ℂ (Cs p₀).Curve → ℂ → ℂ := fun p e z => σ p e z + μ p e z * h.1 e z
  have hτ : ∀ p, τ p ∈ zeroOneForms (Cs p₀).Curve := fun p => by
    have h1 := (hμ p).mul_conj_mem (conjForm_mem h.2)
    simp only [Complex.conj_conj] at h1
    exact add_mem (hσ p) h1
  have hhs : ∀ e : atlas ℂ (Cs p₀).Curve,
      ContDiffOn ℝ ∞ (fun q : P × ℂ => h.1 e q.2) (U ×ˢ e.1.target) := fun e =>
    (((h.2 e e).1.contDiffOn e.1.open_target (n := ∞)).restrict_scalars ℝ).comp contDiffOn_snd
      fun q hq => hq.2
  have hτs : IsSmoothFamilyOn τ U := fun e => (hσs e).add ((hμs e).mul (hhs e))
  choose w hw using fun p => exists_eq_parts_sub ((Cs p₀).isPositiveChange_change (Cs p)) (hτ p)
  refine ⟨fun p => (w p, h), fun p => rfl, fun p e z => ?_,
    (contDiffOn_parts (N := LinearMap.id) (fun _ => rfl) hU hμ hμs
      (fun p _ => exists_norm_coefficientOf_le ((Cs p₀).isPositiveChange_change (Cs p))) hτ hτs w
      fun p _ => hw p).1, fun e => ?_⟩
  · have h1 := congrFun (congrFun (hw p) e) z
    simp only [τ, μ, coefficientFamily] at h1
    rw [conj_coeff_firstPart, coeff_parts]
    linear_combination -h1
  · obtain ⟨h1, h2⟩ := contDiffOn_jointParts hCs p₀ hU hτ hτs w (fun p _ => hw p) e
    refine ⟨(h1.add (hhs e)).congr fun q _ => ?_, h2.congr fun q _ => ?_⟩
    · rw [conj_coeff_firstPart, add_assoc]
    · exact congrFun (congrFun (coeff_parts _) e) q.2

omit [FiniteDimensional ℝ P] in
/-- The periods of smooth solutions are smooth. -/
theorem contDiff_period {γ : ℝ → S.carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hper : Function.Periodic γ 1) {d : P → ClosedData C₀.Curve}
    (hd : ContDiff ℝ ∞ (fun p => (parts (d p).1 : EnergySpace C₀.Curve)))
    {h : holomorphicOneForms C₀.Curve} (hdh : ∀ p, (d p).2 = h) :
    ContDiff ℝ ∞ fun p => C₀.period hγ (d p) := by
  let := C₀.chartedSpace
  have := C₀.isRiemannSurface
  exact contDiffOn_univ.1 (contDiffOn_periodAlong (X := S.carrier) C₀.hasRegularCharts
    C₀.contMDiffOn_chart hγ hper hd.contDiffOn fun p _ => hdh p)

omit [FiniteDimensional ℝ P] in
/-- The holomorphic forms of two structures on one surface have one finite real dimension. -/
theorem finrank_holomorphicForms_eq :
    letI := C'.chartedSpace
    Module.Finite ℝ (holomorphicForms S.carrier) ∧ Module.finrank ℝ (holomorphicForms S.carrier) =
      Module.finrank ℝ (holomorphicOneForms C₀.Curve) := by
  let := C'.chartedSpace
  have := C'.isRiemannSurface
  have h1 := (finrank_le_of_isPositiveChange (C₀.isPositiveChange_change C')).2.2
  have h2 := (finrank_le_of_isPositiveChange (C₀.isPositiveChange_change C').symm).2.2
  rw [le_antisymm h1 h2]
  let Φ : holomorphicOneForms S.carrier →ₗ[ℝ] holomorphicForms S.carrier :=
    { toFun θ := ⟨covectorOfForm θ.1, covectorOfForm_mem C'.hasRegularCharts θ.2⟩
      map_add' a b := Subtype.ext (map_add covectorOfForm a.1 b.1)
      map_smul' r a := Subtype.ext (LinearMap.map_smul_of_tower covectorOfForm r a.1) }
  let E := LinearEquiv.ofBijective Φ ⟨fun a b hab => Subtype.ext (covectorOfForm_injOn
    C'.hasRegularCharts a.2 b.2 (congrArg Subtype.val hab)), fun η => by
      obtain ⟨θ, hθ, h⟩ := exists_covectorOfForm_eq C'.hasRegularCharts η.2
      exact ⟨⟨θ, hθ⟩, Subtype.ext h⟩⟩
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms S.carrier)
  exact ⟨Module.Finite.equiv E, E.finrank_eq.symm⟩

/-- The solution for no right side and the structure itself has no periods of its own. -/
theorem period_of_self {γ : ℝ → S.carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hper : Function.Periodic γ 1) {d : ClosedData C₀.Curve} (hd : C₀.IsBeltramiSolution C₀ d 0) :
    C₀.period hγ d = pathIntegral (letI := C₀.chartedSpace
      covectorOfForm (X := S.carrier) d.2.1) γ := by
  let := C₀.chartedSpace
  have := C₀.isRiemannSurface
  have hk : d.1.2 = 0 := by
    refine Subtype.ext (eq_zero_of_formPairing_conj_eq_zero d.1.2.2 ?_)
    have he : (fun e z => conj (d.1.2.1 e z)) = dbar fun x => (-1 : ℂ) * d.1.1.1 x := by
      rw [(dbar_const_mul (-1) d.1.1.2).1]
      funext e z
      by_cases hz : z ∈ e.1.target
      · have h := hd e z
        rw [coefficientOf_change_self C₀ e hz, zero_mul, sub_zero, coeff_parts] at h
        simp only [Pi.zero_apply] at h
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination h
      · simp [(d.1.2.2 e e).2.1 hz, dbar, indicator_of_notMem hz]
    rw [he]
    exact formPairing_dbar_eq_zero ((isSmoothFunction_const _).mul d.1.1.2) d.1.2.2
  have hsplit : d = (((d.1.1, 0) : smoothFunctions C₀.Curve × holomorphicOneForms C₀.Curve), 0) +
      (0, d.2) := by
    rw [← hk]
    simp [Prod.ext_iff, hk]
  show periodAlong (X := S.carrier) C₀.hasRegularCharts C₀.contMDiffOn_chart hγ d = _
  rw [congrArg (periodAlong (X := S.carrier) C₀.hasRegularCharts C₀.contMDiffOn_chart hγ) hsplit]
  refine ((periodAlong (X := S.carrier) C₀.hasRegularCharts C₀.contMDiffOn_chart hγ).map_add
    _ _).trans ?_
  refine (congrArg (· + _) (periodAlong_function (X := S.carrier) C₀.hasRegularCharts
    C₀.contMDiffOn_chart hγ hper d.1.1)).trans ?_
  rw [zero_add]
  exact congrArg (fun η => pathIntegral η γ)
    (closedField_inr (X := S.carrier) C₀.hasRegularCharts d.2)

omit [FiniteDimensional ℝ P] in
/-- Finitely many of a separating family of linear forms separate. -/
private theorem exists_finset_separating {W Z ι : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] [AddCommGroup Z] [Module ℝ Z] (f : ι → W →ₗ[ℝ] Z)
    (hf : ∀ w, (∀ i, f i w = 0) → w = 0) :
    ∃ s : Finset ι, ∀ w, (∀ i ∈ s, f i w = 0) → w = 0 := by
  classical
  obtain ⟨M, ⟨s, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule ℝ W))
    (range fun s : Finset ι => ⨅ i ∈ s, LinearMap.ker (f i)) (range_nonempty _)
  refine ⟨s, fun w hw => hf w fun i => by_contra fun hi => hmin _ ⟨insert i s, rfl⟩ ?_⟩
  refine lt_of_le_of_ne (biInf_mono fun j hj => Finset.mem_insert_of_mem hj) fun heq => hi ?_
  have hwm : w ∈ ⨅ j ∈ s, LinearMap.ker (f j) := by simpa [Submodule.mem_iInf] using hw
  have h : w ∈ ⨅ j ∈ insert i s, LinearMap.ker (f j) := (SetLike.ext_iff.1 heq w).2 hwm
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h
  exact h i (Finset.mem_insert_self i s)

omit [FiniteDimensional ℝ P] in
/-- An injective linear map between spaces of one finite dimension hits every vector. -/
private theorem exists_apply_eq_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (hV : Module.Finite ℝ V) (hW : Module.Finite ℝ W)
    (h : Module.finrank ℝ V = Module.finrank ℝ W) {T : V → W} (hadd : ∀ a b, T (a + b) = T a + T b)
    (hsmul : ∀ (r : ℝ) a, T (r • a) = r • T a) (hT : Function.Injective T) (w : W) : ∃ a, T a = w :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := { toFun := T, map_add' := hadd, map_smul' := hsmul })).1 hT w

/-- **The smooth basis and its periods.**  Near a parameter the holomorphic forms of the curves
are combinations of smooth solutions, and one with smooth periods on finitely many loops dual to
classes of `L`, avoiding given points, has smooth coefficients. -/
theorem exists_holomorphicFamilies (hCs : HasCoordinateFamilies Cs)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L) (p₀ : P)
    {Q : Set S.carrier} (hQ : Q.Finite) :
    ∃ (n l : ℕ) (d : Fin n → P → ClosedData (Cs p₀).Curve) (γ : Fin l → ℝ → S.carrier),
      (∀ j p, (Cs p₀).IsBeltramiSolution (Cs p) (d j p) 0) ∧
      (∀ j, ∃ h, ∀ p, (d j p).2 = h) ∧
      (∀ j, ContDiff ℝ ∞ (fun p => (parts (d j p).1 : EnergySpace (Cs p₀).Curve))) ∧
      (∀ j (e : atlas ℂ (Cs p₀).Curve),
        ContDiffOn ℝ ∞ (fun q : P × ℂ => conj ((firstPart (d j q.1)).coeff e q.2))
          (univ ×ˢ e.1.target) ∧
        ContDiffOn ℝ ∞ (fun q : P × ℂ => (parts (d j q.1).1).coeff e q.2) (univ ×ˢ e.1.target)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) ∧ Function.Periodic (γ i) 1 ∧
        range (γ i) ⊆ Qᶜ ∧ ∃ a ∈ L, IsDualLoop S a (γ i)) ∧
      ∀ (U : Set P) (v : P → Fin l → ℂ), IsOpen U → p₀ ∈ U → ContDiffOn ℝ ∞ v U →
        ∃ (V : Set P) (c : P → Fin n → ℝ), IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ c V ∧
          ∀ p ∈ V, ∀ θ, (letI := (Cs p).chartedSpace; θ ∈ holomorphicForms S.carrier) →
            (∀ i, pathIntegral θ (γ i) = v p i) →
              θ = (Cs p₀).closedForm (∑ j, c p j • d j p) := by
  classical
  set C₀ := Cs p₀ with hp₀
  let := C₀.chartedSpace
  have := C₀.isRiemannSurface
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms C₀.Curve)
  set n := Module.finrank ℝ (holomorphicOneForms C₀.Curve)
  let b : Module.Basis (Fin n) ℝ (holomorphicOneForms C₀.Curve) := Module.finBasis ℝ _
  choose d hdh hd hdp hdf using fun j => exists_beltramiFamily hCs p₀ (σ := fun _ => 0)
    (fun _ => zero_mem _) isOpen_univ (fun e => contDiffOn_const) (b j)
  -- loops telling the forms of the base apart
  let Λ := {γ : ℝ → S.carrier // ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ Function.Periodic γ 1 ∧
    range γ ⊆ Qᶜ ∧ ∃ a ∈ L, IsDualLoop S a γ}
  let f : Λ → holomorphicOneForms C₀.Curve →ₗ[ℝ] ℂ := fun γ =>
    C₀.period γ.2.1 ∘ₗ LinearMap.inr ℝ _ _
  have hf0 : ∀ (γ : Λ) k, f γ k = pathIntegral (covectorOfForm (X := S.carrier) k.1) γ.1 :=
    fun γ k => by
      refine C₀.period_of_self γ.2.1 γ.2.2.1 (d := (0, k)) fun e z => ?_
      by_cases hz : z ∈ e.1.target
      · have h0 : dbar (0 : S.carrier → ℂ) = 0 := dbar_const 0
        rw [coefficientOf_change_self C₀ e hz, zero_mul, sub_zero, coeff_parts]
        simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero,
          add_zero]
        exact congrFun (congrFun h0 e) z
      · rw [((parts (0, k).1).coeff_mem e e).2.1 hz, ((firstPart (0, k)).coeff_mem e e).2.1 hz]
        simp
  obtain ⟨s, hs⟩ := exists_finset_separating f fun k hk => by
    refine Subtype.ext (covectorOfForm_injOn C₀.hasRegularCharts k.2 (zero_mem _) ?_)
    refine Eq.trans ?_ (LinearMap.map_zero covectorOfForm).symm
    refine eq_zero_of_hasZeroPeriods_compl C₀ hL hQ (covectorOfForm_mem C₀.hasRegularCharts k.2)
      fun a ha γ hγ hγQ => ?_
    exact (hf0 ⟨γ, hγ.1, hγ.2.1, hγQ, a, ha, hγ⟩ k).symm.trans (hk _)
  let g : Fin s.card → Λ := fun i => (s.equivFin.symm i).1
  refine ⟨n, s.card, d, fun i => (g i).1, hd, fun j => ⟨b j, hdh j⟩,
    fun j => contDiffOn_univ.1 (hdp j), hdf, fun i => (g i).2, fun U v hU hp₀U hv => ?_⟩
  -- the matrix of periods
  let comb : P → (Fin n → ℝ) →ₗ[ℝ] ClosedData C₀.Curve := fun p =>
    Fintype.linearCombination ℝ fun j => d j p
  let A₀ : P → (Fin n → ℝ) →ₗ[ℝ] (Fin s.card → ℂ) := fun p =>
    LinearMap.pi fun i => C₀.period (g i).2.1 ∘ₗ comb p
  let A : P → (Fin n → ℝ) →L[ℝ] (Fin s.card → ℂ) := fun p => LinearMap.toContinuousLinearMap (A₀ p)
  have hA : ContDiff ℝ ∞ A := contDiff_clm_apply_iff.2 fun c => contDiff_pi.2 fun i => by
    have h : ∀ j, ContDiff ℝ ∞ fun p => C₀.period (g i).2.1 (d j p) := fun j =>
      C₀.contDiff_period (g i).2.1 (g i).2.2.1 (contDiffOn_univ.1 (hdp j)) (hdh j)
    refine contDiffOn_univ.1 ((ContDiff.sum (s := Finset.univ) fun j _ =>
      (h j).const_smul (c j)).contDiffOn.congr fun p _ => ?_)
    simp [A, A₀, comb, Fintype.linearCombination_apply, map_sum, map_smul]
  have hinj : Function.Injective (A₀ p₀) := (injective_iff_map_eq_zero _).2 fun c hc => by
    have hzero : ∑ j, c j • b j = 0 := hs _ fun γ hγ => by
      obtain ⟨i, rfl⟩ : ∃ i, g i = γ := ⟨s.equivFin ⟨γ, hγ⟩, by simp [g]⟩
      have h1 : ∀ j, C₀.period (g i).2.1 (d j p₀) = f (g i) (b j) := fun j => by
        rw [hf0]
        have h2 := C₀.period_of_self (g i).2.1 (g i).2.2.1 (d := d j p₀) (hd j p₀)
        rwa [hdh j p₀] at h2
      have h3 := congrFun hc i
      simp only [A₀, comb, LinearMap.pi_apply, LinearMap.comp_apply,
        Fintype.linearCombination_apply, map_sum, map_smul, h1, Pi.zero_apply] at h3
      simpa only [map_sum, map_smul] using h3
    exact funext fun j => Fintype.linearIndependent_iff.1 b.linearIndependent c hzero j
  obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective (A₀ p₀) (LinearMap.ker_eq_bot.2 hinj)
  let M : P → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun p =>
    (LinearMap.toContinuousLinearMap B).comp (A p)
  have hM : ContDiff ℝ ∞ M := contDiff_const.clm_comp hA
  set V := U ∩ M ⁻¹' {x | IsUnit x}
  have hV : IsOpen V := hU.inter (Units.isOpen.preimage hM.continuous)
  refine ⟨V, fun p => Ring.inverse (M p) (LinearMap.toContinuousLinearMap B (v p)), hV,
    ⟨hp₀U, ?_⟩, inter_subset_left, fun p hp => ?_, fun p hp θ hθ hper => ?_⟩
  · have h1 : M p₀ = 1 := ContinuousLinearMap.ext fun c => by
      show B (A₀ p₀ c) = c
      rw [← LinearMap.comp_apply, hB]
      rfl
    show IsUnit (M p₀)
    rw [h1]
    exact isUnit_one
  · refine (((contDiffAt_inverse_of_isUnit (R := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) hp.2).comp p
      hM.contDiffAt).clm_apply ?_).contDiffWithinAt
    exact (LinearMap.toContinuousLinearMap B).contDiff.contDiffAt.comp p
      (hv.contDiffAt (hU.mem_nhds hp.1))
  · let := (Cs p).chartedSpace
    have := (Cs p).isRiemannSurface
    have hcomb : ∀ c, C₀.closedForm (comb p c) ∈ holomorphicForms S.carrier := fun c => by
      simp only [comb, Fintype.linearCombination_apply, map_sum, map_smul]
      refine sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ ?_
      exact C₀.isHolomorphicFormOn_closedForm (Cs p) (hd j p) isOpen_univ fun _ _ _ _ => rfl
    let Θ : (Fin n → ℝ) →ₗ[ℝ] holomorphicForms S.carrier :=
      { toFun c := ⟨C₀.closedForm (comb p c), hcomb c⟩
        map_add' a a' := Subtype.ext (by simp [map_add])
        map_smul' r a := Subtype.ext (by simp [map_smul]) }
    have hBA : ∀ c, Ring.inverse (M p) (M p c) = c := fun c => by
      rw [← ContinuousLinearMap.comp_apply,
        show (Ring.inverse (M p)).comp (M p) = 1 from Ring.inverse_mul_cancel _ hp.2]
      rfl
    have hper' : ∀ c i, pathIntegral (C₀.closedForm (comb p c)) (g i).1 = A₀ p c i := fun c i =>
      (C₀.period_apply (g i).2.1 _).symm
    have hΘ : Function.Injective Θ := fun c c' h => by
      have h' : A₀ p c = A₀ p c' := funext fun i => by
        rw [← hper', ← hper']
        exact congrArg (fun η => pathIntegral η (g i).1) (congrArg Subtype.val h)
      rw [← hBA c, ← hBA c']
      exact congrArg (fun w => Ring.inverse (M p) (LinearMap.toContinuousLinearMap B w)) h'
    obtain ⟨hfin, hrank⟩ := C₀.finrank_holomorphicForms_eq (Cs p)
    have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (holomorphicForms S.carrier) := by
      rw [hrank, Module.finrank_fin_fun]
    obtain ⟨c, hc⟩ := exists_apply_eq_of_injective inferInstance hfin hdim Θ.map_add Θ.map_smul hΘ
      ⟨θ, hθ⟩
    have hc' : C₀.closedForm (comb p c) = θ := congrArg Subtype.val hc
    have hcv : A₀ p c = v p := funext fun i => by rw [← hper', hc', hper i]
    rw [← hc', show (∑ j, Ring.inverse (M p) (LinearMap.toContinuousLinearMap B (v p)) j • d j p) =
      comb p (Ring.inverse (M p) (M p c)) by
        rw [Fintype.linearCombination_apply, ← hcv]
        rfl, hBA]

/-- **A smooth spanning family**: near a parameter there are forms, holomorphic for each member
and smooth in parameter and point, which span the holomorphic forms of that member and have smooth
periods on every smooth loop. -/
theorem exists_spanningFamily (hCs : HasCoordinateFamilies Cs)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L) (p₀ : P) :
    ∃ (n : ℕ) (θ : Fin n → P → CovectorField S.carrier),
      (∀ j p, letI := (Cs p).chartedSpace; θ j p ∈ holomorphicForms S.carrier) ∧
      (∀ j, IsSmoothFormFamilyOn (θ j) univ) ∧
      (∀ η, (letI := (Cs p₀).chartedSpace; η ∈ holomorphicForms S.carrier) →
        η ∈ Submodule.span ℂ (range fun j => θ j p₀)) ∧
      ∀ (γ : ℝ → S.carrier), ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ → Function.Periodic γ 1 →
        ∀ j, ContDiff ℝ ∞ fun p => pathIntegral (θ j p) γ := by
  obtain ⟨n, l, d, γ, hd, hdh, hdp, hdj, -, h⟩ :=
    exists_holomorphicFamilies hCs hL p₀ finite_empty
  refine ⟨n, fun j p => (Cs p₀).closedForm (d j p), fun j p => ?_,
    fun j => by simpa using (Cs p₀).contDiffOn_closedForm isOpen_univ (hdj j), fun η hη => ?_,
    fun γ' hγ hper j => ?_⟩
  · exact (Cs p₀).isHolomorphicFormOn_closedForm (Cs p) (hd j p) isOpen_univ fun _ _ _ _ => rfl
  · obtain ⟨V, c, -, hpV, -, -, hc⟩ := h univ (fun _ i => pathIntegral η (γ i)) isOpen_univ
      (mem_univ p₀) contDiffOn_const
    rw [hc p₀ hpV η hη fun i => rfl, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · obtain ⟨k, hk⟩ := hdh j
    exact (Cs p₀).contDiff_period hγ hper (hdp j) hk

end ComplexStructure

end FarTopology.ConformalBlocks

end
