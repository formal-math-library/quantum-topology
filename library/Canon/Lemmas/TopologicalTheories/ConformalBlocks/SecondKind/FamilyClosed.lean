/-
Smooth closed forms of a function and two holomorphic forms, and their periods.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Solvable
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Closed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Velocity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Closed forms from a function and two holomorphic forms

A smooth function `u` and holomorphic forms `k`, `h` give the closed form with parts `∂u + k + h`
and `∂̄u + k̄`.  Locally it is the differential of a function, round a loop its integral sees only
`k` and `h`, and `k` is read off the part of type `(0, 1)` by orthogonal projection, so a family
whose parts are smooth in the energy space has smooth periods.

## Main definitions

* `FarTopology.Beltrami.ClosedData`: the data.
* `FarTopology.Beltrami.firstPart`: the conjugate of the part of type `(1, 0)`.
* `FarTopology.ConformalBlocks.closedField`: the form.
* `FarTopology.ConformalBlocks.periodAlong`: the integral round a loop.

## Main results

* `FarTopology.Beltrami.contDiffOn_linearMap_snd`: smooth dependence of `k`.
* `FarTopology.ConformalBlocks.exists_primitive`.
* `FarTopology.ConformalBlocks.contDiffOn_periodAlong`.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface UniformSpace
open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace

noncomputable section

namespace FarTopology.Beltrami

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

variable (X) in
/-- A smooth function `u`, a holomorphic form `k` and a second holomorphic form `h`. -/
abbrev ClosedData : Type :=
  (smoothFunctions X × holomorphicOneForms X) × holomorphicOneForms X

/-- The conjugate of the part `∂u + k + h`. -/
def firstPart : ClosedData X →ₗ[ℝ] EnergyForm X :=
  otherPart LinearMap.id ∘ₗ LinearMap.fst ℝ _ _ +
    parts ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

omit [CompactSpace X] in
/-- The part of type `(1, 0)`. -/
theorem conj_coeff_firstPart (d : ClosedData X) (e : atlas ℂ X) (z : ℂ) :
    conj ((firstPart d).coeff e z) = del d.1.1.1 e z + (d.1.2.1 e z + d.2.1 e z) := by
  have h0 : dbar (0 : X → ℂ) = 0 := dbar_const 0
  simp [firstPart, h0, map_add, add_assoc]

/-- The orthogonality of `∂̄u` and `k̄`, and the energy of `k̄`. -/
theorem inner_parts_inr (u : smoothFunctions X) (k : holomorphicOneForms X) :
    ⟪(parts (u, 0) : EnergySpace X), (parts ((0 : smoothFunctions X), k) : EnergySpace X)⟫ = 0 := by
  rw [Completion.inner_coe]
  show (integralForm fun e z => (parts (u, 0)).coeff e z *
    conj ((parts ((0 : smoothFunctions X), k)).coeff e z)).re = 0
  have h0 : dbar (0 : X → ℂ) = 0 := dbar_const 0
  have h : (fun e z => (parts (u, 0)).coeff e z *
      conj ((parts ((0 : smoothFunctions X), k)).coeff e z)) =
        fun e z => dbar u.1 e z * k.1 e z := by
    funext e z
    simp [h0]
  rw [h, show integralForm (fun e z => dbar u.1 e z * k.1 e z) = 0 from
    formPairing_dbar_eq_zero u.2 k.2, Complex.zero_re]

/-- The conjugate of a holomorphic form determines it in the energy space. -/
theorem eq_zero_of_norm_parts_inr {k : holomorphicOneForms X}
    (h : ‖(parts ((0 : smoothFunctions X), k) : EnergySpace X)‖ = 0) : k = 0 := by
  have h0 : dbar (0 : X → ℂ) = 0 := dbar_const 0
  rw [Completion.norm_coe, EnergyForm.norm_eq] at h
  set x := parts ((0 : smoothFunctions X), k)
  have hpos : 0 ≤ formEnergy x.coeff := by
    have h1 : 0 ≤ RCLike.re (inner ℝ x x) := inner_self_nonneg
    rw [RCLike.re_to_real] at h1
    refine h1.trans_eq ?_
    show (integralForm fun e z => x.coeff e z * conj (x.coeff e z)).re = _
    simp only [formEnergy, Complex.mul_conj]
  have hx := eq_zero_of_formEnergy_eq_zero x.coeff_mem
    (le_antisymm (Real.sqrt_eq_zero'.1 h) hpos)
  refine Subtype.ext (funext fun e => funext fun z => ?_)
  have h1 := congrFun (congrFun hx e) z
  simpa [x, h0] using h1

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- **The holomorphic form of a smooth family of parts is smooth**, read by any linear map. -/
theorem contDiffOn_linearMap_snd {w : P → smoothFunctions X × holomorphicOneForms X}
    (hw : ContDiffOn ℝ ∞ (fun p => (parts (w p) : EnergySpace X)) U) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (φ : holomorphicOneForms X →ₗ[ℝ] Z) :
    ContDiffOn ℝ ∞ (fun p => φ (w p).2) U := by
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms X)
  let K : holomorphicOneForms X →ₗ[ℝ] EnergySpace X := partsCompl ∘ₗ LinearMap.inr ℝ _ _
  have hK : ∀ k, K k = (parts ((0 : smoothFunctions X), k) : EnergySpace X) := fun k => rfl
  have hinj : Function.Injective K := (injective_iff_map_eq_zero _).2 fun k hk =>
    eq_zero_of_norm_parts_inr (by rw [← hK, hk, norm_zero])
  let R : Submodule ℝ (EnergySpace X) := LinearMap.range K
  let E : holomorphicOneForms X ≃ₗ[ℝ] R := LinearEquiv.ofInjective K hinj
  have : FiniteDimensional ℝ R := E.finiteDimensional
  let Φ : EnergySpace X →L[ℝ] Z :=
    (LinearMap.toContinuousLinearMap (φ ∘ₗ E.symm.toLinearMap)).comp R.orthogonalProjectionOnto
  refine (Φ.contDiff.comp_contDiffOn hw).congr fun p _ => ?_
  have hsplit : (parts (w p) : EnergySpace X) = (parts ((w p).1, 0) : EnergySpace X) +
      (parts ((0 : smoothFunctions X), (w p).2) : EnergySpace X) := by
    rw [← Completion.coe_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hproj : R.orthogonalProjectionOnto (parts (w p) : EnergySpace X) = E (w p).2 := by
    refine Subtype.ext ?_
    rw [← Submodule.starProjection_apply]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (E (w p).2).2 ?_
    rintro _ ⟨l, rfl⟩
    rw [show ((E (w p).2 : R) : EnergySpace X) = K (w p).2 from rfl, hK, hK, hsplit,
      add_sub_cancel_right, inner_parts_inr]
  show φ (w p).2 = φ (E.symm (R.orthogonalProjectionOnto (parts (w p) : EnergySpace X)))
  rw [hproj, E.symm_apply_apply]

end FarTopology.Beltrami

namespace FarTopology.ConformalBlocks

open FarTopology.Beltrami

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The closed form with parts `∂u + k + h` and `∂̄u + k̄`. -/
def closedField : ClosedData X →ₗ[ℝ] CovectorField X where
  toFun d := covectorOfForm (fun e z => conj ((firstPart d).coeff e z)) +
    covectorOfConjForm (parts d.1).coeff
  map_add' d d' := by
    have h : (fun e z => conj ((firstPart (d + d')).coeff e z)) =
        (fun e z => conj ((firstPart d).coeff e z)) + fun e z => conj ((firstPart d').coeff e z) :=
      funext fun e => funext fun z => by simp
    rw [h, Prod.fst_add, map_add, map_add parts, EnergyForm.coeff_add, map_add]
    abel
  map_smul' r d := by
    have h : (fun e z => conj ((firstPart (r • d)).coeff e z)) =
        (r : ℂ) • fun e z => conj ((firstPart d).coeff e z) :=
      funext fun e => funext fun z => by simp [Complex.real_smul]
    have h' : (parts (r • d).1).coeff = (r : ℂ) • (parts d.1).coeff := by
      rw [Prod.smul_fst, map_smul, EnergyForm.coeff_smul]
      funext e z
      simp [Complex.real_smul, mul_add]
    rw [h, h', map_smul, map_smul, RingHom.id_apply]
    refine funext fun y => ContinuousLinearMap.ext fun v => ?_
    show (r : ℂ) * _ + (r : ℂ) * _ = r • _
    rw [← mul_add, Complex.real_smul]
    rfl

omit [CompactSpace X] in
/-- The form in a chart. -/
theorem closedField_apply (hC : HasRegularCharts X) (d : ClosedData X) (e : atlas ℂ X) {y : X}
    (hy : y ∈ e.1.source) (v : TangentSpace (𝓡 2) y) :
    closedField d y v = conj ((firstPart d).coeff e (e.1 y)) * coordinateDifferential e.1 y v +
      (parts d.1).coeff e (e.1 y) * conj (coordinateDifferential e.1 y v) := by
  refine (add_apply _ _ v).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine covectorOfForm_apply hC (fun a b z hz _ => ?_) e hy v
    rw [((firstPart d).coeff_mem a b).2.2 z hz, map_mul, Complex.conj_conj]
  · exact covectorOfConjForm_apply hC
      (fun a b z hz _ => ((parts d.1).coeff_mem a b).2.2 z hz) e hy v

omit [CompactSpace X] in
/-- With the second form alone it is that form. -/
theorem closedField_inr (hC : HasRegularCharts X) (h : holomorphicOneForms X) :
    closedField (((0 : smoothFunctions X × holomorphicOneForms X), h) : ClosedData X) =
      covectorOfForm h.1 := by
  have h0 : dbar (0 : X → ℂ) = 0 := dbar_const 0
  have h1 : del (0 : X → ℂ) = 0 := by
    funext e z
    by_cases hz : z ∈ e.1.target
    · simp [del, indicator_of_mem hz, Function.comp_def,
        (wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ) (x := z))).1]
    · simp [del, indicator_of_notMem hz]
  refine funext fun y => ContinuousLinearMap.ext fun v => ?_
  rw [closedField_apply hC _ (chartMem y) (mem_chart_source ℂ y), conj_coeff_firstPart, coeff_parts]
  show _ = h.1 (chartMem y) (chartAt ℂ y y) * coordinateDifferential (chartAt ℂ y) y v
  simp [h0, h1, chartMem]

omit [CompactSpace X] in
/-- **Local primitives**: near each point of a chart the form is the differential of a function,
whose Wirtinger derivatives are the two parts. -/
theorem exists_primitive (hC : HasRegularCharts X) (d : ClosedData X) (e : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e.1.target) :
    ∃ (r : ℝ) (F : ℂ → ℂ), 0 < r ∧ Metric.ball z r ⊆ e.1.target ∧ ∀ w ∈ Metric.ball z r,
      DifferentiableAt ℝ F w ∧ wirtinger F w = conj ((firstPart d).coeff e w) ∧
        wirtingerBar F w = (parts d.1).coeff e w ∧
        closedField d (e.1.symm w) =
          coordinateDifferential (fun x => F (e.1 x)) (e.1.symm w) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.1.open_target z hz
  obtain ⟨K, hK⟩ := (((d.1.2.2 e e).1.add (d.2.2 e e).1).mono hball).isExactOn_ball
  obtain ⟨K', hK'⟩ := ((d.1.2.2 e e).1.mono hball).isExactOn_ball
  set F : ℂ → ℂ := fun w => d.1.1.1 (e.1.symm w) + K w + conj (K' w)
  have key : ∀ w ∈ Metric.ball z r, DifferentiableAt ℝ F w ∧
      wirtinger F w = conj ((firstPart d).coeff e w) ∧
        wirtingerBar F w = (parts d.1).coeff e w := fun w hw => by
    have hu : DifferentiableAt ℝ (fun w => d.1.1.1 (e.1.symm w)) w :=
      IsSmoothFunction.differentiableAt d.1.1.2 e (hball hw)
    have hKd : DifferentiableAt ℝ K w := (hK w hw).differentiableAt.restrictScalars ℝ
    have hK'd : DifferentiableAt ℝ K' w := (hK' w hw).differentiableAt.restrictScalars ℝ
    have hcd : DifferentiableAt ℝ (fun v => conj (K' v)) w :=
      Complex.conjCLE.differentiableAt.comp w hK'd
    have h1 := wirtinger_add hu hKd
    have h2 := wirtinger_add (hu.add hKd) hcd
    refine ⟨(hu.add hKd).add hcd, ?_, ?_⟩
    · refine h2.1.trans ?_
      rw [show wirtinger ((fun v => d.1.1.1 (e.1.symm v)) + K) w = _ from h1.1,
        (wirtinger_conj hK'd).1,
        (wirtinger_of_differentiableAt (hK w hw).differentiableAt).1,
        (wirtinger_of_differentiableAt (hK' w hw).differentiableAt).2, (hK w hw).deriv,
        conj_coeff_firstPart, del, indicator_of_mem (hball hw), map_zero, add_zero]
      rfl
    · refine h2.2.trans ?_
      rw [show wirtingerBar ((fun v => d.1.1.1 (e.1.symm v)) + K) w = _ from h1.2,
        (wirtinger_conj hK'd).2,
        (wirtinger_of_differentiableAt (hK w hw).differentiableAt).2,
        (wirtinger_of_differentiableAt (hK' w hw).differentiableAt).1, (hK' w hw).deriv,
        coeff_parts, add_zero]
      simp only [dbar, indicator_of_mem (hball hw)]
      rfl
  refine ⟨r, F, hr, hball, fun w hw => ⟨(key w hw).1, (key w hw).2.1, (key w hw).2.2,
    ContinuousLinearMap.ext fun v => ?_⟩⟩
  obtain ⟨hd, hw1, hw2⟩ := key w hw
  have hy : e.1.symm w ∈ e.1.source := e.1.map_target (hball hw)
  have hev : (fun x => F (e.1 x)) ∘ e.1.symm =ᶠ[𝓝 w] F := by
    filter_upwards [e.1.open_target.mem_nhds (hball hw)] with v hv
    simp [e.1.right_inv hv]
  rw [closedField_apply hC d e hy, mfderiv_eq_wirtinger (G := fun x => F (e.1 x)) hC
    (IsManifold.subset_maximalAtlas e.2) hy
    (by rw [e.1.right_inv (hball hw)]; exact hd.congr_of_eventuallyEq hev),
    e.1.right_inv (hball hw), (wirtinger_congr hev).1, (wirtinger_congr hev).2, hw1, hw2]

omit [CompactSpace X] in
/-- The form is continuous along smooth paths. -/
theorem continuous_closedField_velocity (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) (d : ClosedData X)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) :
    Continuous fun t => closedField d (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)) := by
  refine continuous_apply_velocity hC hs hγ fun t e ht =>
    ⟨fun w => conj ((firstPart d).coeff e w), (parts d.1).coeff e, ?_, ?_, ?_⟩
  · exact (Complex.continuous_conj.comp_continuousOn ((firstPart d).coeff_mem e e).1.continuousOn
      ).continuousAt (e.1.open_target.mem_nhds (e.1.map_source ht))
  · exact ((parts d.1).coeff_mem e e).1.continuousOn.continuousAt
      (e.1.open_target.mem_nhds (e.1.map_source ht))
  · filter_upwards [e.1.open_source.mem_nhds ht] with y hy v
    exact closedField_apply hC d e hy v

variable (hC : HasRegularCharts X) (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
  {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)

/-- The integral of the form along a smooth path, as a linear map of the data. -/
def periodAlong : ClosedData X →ₗ[ℝ] ℂ where
  toFun d := pathIntegral (closedField d) γ
  map_add' d d' := by
    rw [map_add]
    exact pathIntegral_add (continuous_closedField_velocity hC hs d hγ)
      (continuous_closedField_velocity hC hs d' hγ)
  map_smul' r d := by
    rw [map_smul]
    exact intervalIntegral.integral_smul r _

omit [CompactSpace X] in
/-- Round a loop the function does not enter. -/
theorem periodAlong_function (hper : Function.Periodic γ 1) (u : smoothFunctions X) :
    periodAlong hC hs hγ ((u, 0), 0) = 0 := by
  have hd : ∀ y : X, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) u.1 y ∧
      closedField ((u, 0), 0) y = coordinateDifferential u.1 y := fun y => by
    set e := chartMem y
    have hy : y ∈ e.1.source := mem_chart_source ℂ y
    have hud := IsSmoothFunction.differentiableAt u.2 e (e.1.map_source hy)
    have hev : u.1 =ᶠ[𝓝 y] (u.1 ∘ e.1.symm) ∘ e.1 := by
      filter_upwards [e.1.open_source.mem_nhds hy] with w hw
      simp [e.1.left_inv hw]
    refine ⟨(hud.mdifferentiableAt.comp y (hC.mdifferentiableAt
      (IsManifold.subset_maximalAtlas e.2) hy)).congr_of_eventuallyEq hev, ?_⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [mfderiv_eq_wirtinger hC (IsManifold.subset_maximalAtlas e.2) hy hud,
      closedField_apply hC _ e hy, conj_coeff_firstPart, coeff_parts]
    simp [del, dbar, indicator_of_mem (e.1.map_source hy), Function.comp_def]
  show pathIntegral (closedField ((u, 0), 0)) γ = 0
  rw [show closedField ((u, 0), 0) = fun y => coordinateDifferential u.1 y from
    funext fun y => (hd y).2]
  refine pathIntegral_differential_loop hγ hper (fun t => (hd (γ t)).1) ?_
  refine (continuous_closedField_velocity hC hs ((u, 0), 0) hγ).congr fun t => ?_
  rw [(hd (γ t)).2]

/-- **The periods of a smooth family of closed forms are smooth**, the second form being fixed. -/
theorem contDiffOn_periodAlong (hper : Function.Periodic γ 1) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set P} {d : P → ClosedData X}
    (hd : ContDiffOn ℝ ∞ (fun p => (parts (d p).1 : EnergySpace X)) U)
    {h : holomorphicOneForms X} (hdh : ∀ p ∈ U, (d p).2 = h) :
    ContDiffOn ℝ ∞ (fun p => periodAlong hC hs hγ (d p)) U := by
  have h1 := contDiffOn_linearMap_snd hd (periodAlong hC hs hγ ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ
    LinearMap.inr ℝ (smoothFunctions X) (holomorphicOneForms X))
  refine (h1.add (contDiffOn_const (c := periodAlong hC hs hγ (0, h)))).congr fun p hp => ?_
  have e : d p = (((d p).1.1, 0), 0) + ((((0 : smoothFunctions X), (d p).1.2), 0) + (0, h)) := by
    rw [← hdh p hp]
    simp
  conv_lhs => rw [e, map_add, map_add, periodAlong_function hC hs hγ hper, zero_add]
  rfl

end FarTopology.ConformalBlocks

end
