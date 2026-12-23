/-
Smooth forms and the integral of a density on a compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface.AbelJacobi
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Green
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Forms on a compact Riemann surface

A form is given by its coefficients in the charts of the atlas, as in
`RiemannSurface.holomorphicOneForms`. Forms of type `(0, 1)` transform by the conjugate of the
derivative of a change of charts, densities by its squared norm. A density is integrated with a
partition of unity subordinate to finitely many charts; the result does not depend on it. The
`∂̄` of a function pairs to zero with holomorphic forms, and the two halves of its differential
have the same energy.

## Main definitions

* `IsSmoothFunction`, `zeroOneForms`, `dbar`, `del`.
* `Cutoffs`, `integralForm`, `formPairing`.

## Main results

* `integralForm_eq_setIntegral`.
* `formPairing_dbar_eq_zero`: Stokes.
* `integralForm_normSq_del_eq`: the energy identity.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter RiemannSurface
open scoped Real Topology ContDiff ComplexConjugate Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

section Transition

variable [RiemannSurface X] (e e' : atlas ℂ X)

/-- A change of charts is holomorphic. -/
theorem differentiableOn_transition :
    DifferentiableOn ℂ (e'.1.symm.trans e.1) (e'.1.symm.trans e.1).source := by
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible e'.2 e.2
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℂ ω (e'.1.symm.trans e.1) (e'.1.symm.trans e.1).source := by
    simpa [contDiffPregroupoid] using h.1
  exact h1.differentiableOn (by simp)

/-- A change of charts is holomorphic at each point of its source. -/
theorem differentiableAt_transition {z : ℂ} (hz : z ∈ (e'.1.symm.trans e.1).source) :
    DifferentiableAt ℂ (e'.1.symm.trans e.1) z :=
  (differentiableOn_transition e e').differentiableAt
    ((e'.1.symm.trans e.1).open_source.mem_nhds hz)

omit [RiemannSurface X] in
/-- The two charts read the same point. -/
theorem symm_transition {z : ℂ} (hz : z ∈ (e'.1.symm.trans e.1).source) :
    e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := by
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz
  exact e.1.left_inv hz.2

/-- A change of charts has nonzero derivative. -/
theorem deriv_transition_ne_zero {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e.1).source) : deriv (e'.1.symm.trans e.1) z ≠ 0 := by
  have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  have hw : (e'.1.symm.trans e.1) z ∈ (e.1.symm.trans e'.1).source := by
    simp [e.1.map_source hz'.2, e.1.left_inv hz'.2, e'.1.map_target hz'.1]
  have hev : (e.1.symm.trans e'.1) ∘ (e'.1.symm.trans e.1) =ᶠ[𝓝 z] id := by
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with y hy
    have hy' : y ∈ e'.1.target ∧ e'.1.symm y ∈ e.1.source := by
      simpa [OpenPartialHomeomorph.trans_source] using hy
    simp [e.1.left_inv hy'.2, e'.1.right_inv hy'.1]
  intro h
  have h1 := hev.deriv_eq
  rw [deriv_comp _ (differentiableAt_transition e' e hw) (differentiableAt_transition e e' hz), h,
    mul_zero, deriv_id] at h1
  exact zero_ne_one h1

end Transition

/-- A complex function which is smooth in every chart. -/
def IsSmoothFunction (u : X → ℂ) : Prop :=
  ∀ e : atlas ℂ X, ContDiffOn ℝ ∞ (u ∘ e.1.symm) e.1.target

/-- Constants are smooth. -/
theorem isSmoothFunction_const (c : ℂ) : IsSmoothFunction fun _ : X => c :=
  fun _ => contDiffOn_const

/-- Sums of smooth functions are smooth. -/
theorem IsSmoothFunction.add {u v : X → ℂ} (hu : IsSmoothFunction u) (hv : IsSmoothFunction v) :
    IsSmoothFunction (u + v) := fun e => (hu e).add (hv e)

/-- Products of smooth functions are smooth. -/
theorem IsSmoothFunction.mul {u v : X → ℂ} (hu : IsSmoothFunction u) (hv : IsSmoothFunction v) :
    IsSmoothFunction (u * v) := fun e => (hu e).mul (hv e)

/-- Conjugates of smooth functions are smooth. -/
theorem IsSmoothFunction.conj {u : X → ℂ} (hu : IsSmoothFunction u) :
    IsSmoothFunction fun x => conj (u x) :=
  fun e => conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hu e)

/-- A smooth function is differentiable in each chart. -/
theorem IsSmoothFunction.differentiableAt {u : X → ℂ} (hu : IsSmoothFunction u) (e : atlas ℂ X)
    {z : ℂ} (hz : z ∈ e.1.target) : DifferentiableAt ℝ (u ∘ e.1.symm) z :=
  ((hu e).differentiableOn (by simp)).differentiableAt (e.1.open_target.mem_nhds hz)

variable (X) in
/-- The smooth forms of type `(0, 1)`: coefficients smooth on the targets, zero off them, and
transforming by the conjugate of the derivative of the change of charts. -/
def zeroOneForms : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {σ | ∀ e e' : atlas ℂ X, ContDiffOn ℝ ∞ (σ e) e.1.target ∧
    EqOn (σ e) 0 e.1.targetᶜ ∧ ∀ z ∈ (e'.1.symm.trans e.1).source,
      σ e' z = σ e ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z)}
  zero_mem' _ _ := ⟨contDiffOn_const, fun _ _ => rfl, fun _ _ => by simp⟩
  add_mem' {a b} ha hb e e' := by
    refine ⟨(ha e e').1.add (hb e e').1, fun z hz => ?_, fun z hz => ?_⟩
    · simp [(ha e e').2.1 hz, (hb e e').2.1 hz]
    · simp only [Pi.add_apply, (ha e e').2.2 z hz, (hb e e').2.2 z hz]
      ring
  smul_mem' c a ha e e' := by
    refine ⟨(ha e e').1.const_smul c, fun z hz => ?_, fun z hz => ?_⟩
    · simp [(ha e e').2.1 hz]
    · simp only [Pi.smul_apply, smul_eq_mul, (ha e e').2.2 z hz]
      ring

/-- The coefficients of `∂̄u` in the charts. -/
def dbar (u : X → ℂ) (e : atlas ℂ X) : ℂ → ℂ :=
  e.1.target.indicator (wirtingerBar (u ∘ e.1.symm))

/-- The coefficients of `∂u` in the charts. -/
def del (u : X → ℂ) (e : atlas ℂ X) : ℂ → ℂ :=
  e.1.target.indicator (wirtinger (u ∘ e.1.symm))

/-- The `∂̄` of a constant vanishes. -/
theorem dbar_const (c : ℂ) : dbar (fun _ : X => c) = 0 := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · simp [dbar, indicator_of_mem hz, Function.comp_def,
      (wirtinger_of_differentiableAt (differentiableAt_const c)).2]
  · simp [dbar, indicator_of_notMem hz]

section Derivatives

variable [RiemannSurface X] {u v : X → ℂ}

/-- The derivatives of a function in two charts. -/
theorem dbar_transition (hu : IsSmoothFunction u) (e e' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e.1).source) :
    del u e' z = del u e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z ∧
      dbar u e' z =
        dbar u e ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z) := by
  have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  have hw : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz'.2
  have hev : u ∘ e'.1.symm =ᶠ[𝓝 z] (u ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) := by
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with y hy
    simp only [Function.comp_apply, symm_transition e e' hy]
  have hc := wirtinger_comp_holomorphic (hu.differentiableAt e hw)
    (differentiableAt_transition e e' hz)
  simp only [del, dbar, indicator_of_mem hz'.1, indicator_of_mem hw, (wirtinger_congr hev).1,
    (wirtinger_congr hev).2, hc, and_self]

/-- The `∂̄` of a smooth function is a smooth form of type `(0, 1)`. -/
theorem dbar_mem (hu : IsSmoothFunction u) : dbar u ∈ zeroOneForms X := fun e e' =>
  ⟨((contDiffOn_wirtinger e.1.open_target (hu e)).2).congr fun _ hz => indicator_of_mem hz _,
    fun _ hz => indicator_of_notMem hz _, fun _ hz => (dbar_transition hu e e' hz).2⟩

omit [RiemannSurface X] in
/-- `∂̄` is additive. -/
theorem dbar_add (hu : IsSmoothFunction u) (hv : IsSmoothFunction v) :
    dbar (u + v) = dbar u + dbar v ∧ del (u + v) = del u + del v := by
  constructor <;> funext e z <;> by_cases hz : z ∈ e.1.target <;>
    simp only [dbar, del, Pi.add_apply, indicator_of_mem, indicator_of_notMem, hz,
      not_false_eq_true, add_zero]
  exacts [(wirtinger_add (hu.differentiableAt e hz) (hv.differentiableAt e hz)).2,
    (wirtinger_add (hu.differentiableAt e hz) (hv.differentiableAt e hz)).1]

omit [RiemannSurface X] in
/-- `∂̄` is homogeneous. -/
theorem dbar_const_mul (c : ℂ) (hu : IsSmoothFunction u) :
    dbar (fun x => c * u x) = c • dbar u ∧ del (fun x => c * u x) = c • del u := by
  constructor <;> funext e z <;> by_cases hz : z ∈ e.1.target <;>
    simp only [dbar, del, Pi.smul_apply, smul_eq_mul, indicator_of_mem, indicator_of_notMem, hz,
      not_false_eq_true, mul_zero]
  exacts [(wirtinger_const_mul c (hu.differentiableAt e hz)).2,
    (wirtinger_const_mul c (hu.differentiableAt e hz)).1]

omit [RiemannSurface X] in
/-- The product rule for `∂̄` and `∂`. -/
theorem dbar_mul (hu : IsSmoothFunction u) (hv : IsSmoothFunction v) (e : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e.1.target) :
    del (u * v) e z = del u e z * v (e.1.symm z) + u (e.1.symm z) * del v e z ∧
      dbar (u * v) e z = dbar u e z * v (e.1.symm z) + u (e.1.symm z) * dbar v e z := by
  simp only [dbar, del, indicator_of_mem hz]
  exact wirtinger_mul (hu.differentiableAt e hz) (hv.differentiableAt e hz)

end Derivatives

section Support

variable [RiemannSurface X] (e : atlas ℂ X)

/-- A test function of a chart, moved to the surface. -/
theorem isSmoothFunction_indicator {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ e.1.target) :
    IsSmoothFunction (e.1.source.indicator (φ ∘ e.1)) ∧
      tsupport (e.1.source.indicator (φ ∘ e.1)) ⊆ e.1.symm '' tsupport φ := by
  set K := e.1.symm '' tsupport φ with hK
  have hKc : IsClosed K := (hc.isCompact.image_of_continuousOn
    (e.1.continuousOn_symm.mono hsub)).isClosed
  have hzero : ∀ x ∉ K, e.1.source.indicator (φ ∘ e.1) x = 0 := fun x hx => by
    by_cases hs : x ∈ e.1.source
    · rw [indicator_of_mem hs, Function.comp_apply, image_eq_zero_of_notMem_tsupport (f := φ)]
      exact fun h => hx ⟨e.1 x, h, e.1.left_inv hs⟩
    · exact indicator_of_notMem hs _
  refine ⟨fun e' z hz => ContDiffAt.contDiffWithinAt ?_,
    closure_minimal (fun x hx => by_contra fun h => hx (hzero x h)) hKc⟩
  by_cases h : e'.1.symm z ∈ e.1.source
  · have hz' : z ∈ (e'.1.symm.trans e.1).source := by simp [hz, h]
    have hw : ContDiffAt ℝ ∞ (e'.1.symm.trans e.1) z :=
      (((differentiableOn_transition e e').contDiffOn (e'.1.symm.trans e.1).open_source
        (n := ∞)).contDiffAt ((e'.1.symm.trans e.1).open_source.mem_nhds hz')).restrict_scalars ℝ
    refine (hφ.contDiffAt.comp z hw).congr_of_eventuallyEq ?_
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz'] with y hy
    have hy' : e'.1.symm y ∈ e.1.source := by
      simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hy
      exact hy.2
    simp [indicator_of_mem hy']
  · have hK' : e'.1.symm z ∉ K := fun hk => by
      obtain ⟨y, hy, hyz⟩ := hk
      exact h (hyz ▸ e.1.map_target (hsub hy))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(e'.1.continuousAt_symm hz).preimage_mem_nhds
      (hKc.isOpen_compl.mem_nhds hK')] with y hy
    exact hzero _ hy

omit [RiemannSurface X] in
/-- A smooth function supported in a chart, read in the plane. -/
theorem contDiff_indicator {u : X → ℂ} (hu : IsSmoothFunction u) (hc : IsCompact (tsupport u))
    (hsub : tsupport u ⊆ e.1.source) :
    ContDiff ℝ ∞ (e.1.target.indicator (u ∘ e.1.symm)) ∧
      HasCompactSupport (e.1.target.indicator (u ∘ e.1.symm)) ∧
      tsupport (e.1.target.indicator (u ∘ e.1.symm)) ⊆ e.1.target := by
  set K := e.1 '' tsupport u with hK
  have hKc : IsCompact K := hc.image_of_continuousOn (e.1.continuousOn.mono hsub)
  have hKt : K ⊆ e.1.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.1.map_source (hsub hx)
  have hzero : ∀ z ∉ K, e.1.target.indicator (u ∘ e.1.symm) z = 0 := fun z hz => by
    by_cases ht : z ∈ e.1.target
    · rw [indicator_of_mem ht, Function.comp_apply, image_eq_zero_of_notMem_tsupport (f := u)]
      exact fun h => hz ⟨_, h, e.1.right_inv ht⟩
    · exact indicator_of_notMem ht _
  have hts : tsupport (e.1.target.indicator (u ∘ e.1.symm)) ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h => hz (hzero z h)) hKc.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_,
    hKc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKt⟩
  by_cases hz : z ∈ K
  · refine ((hu e).contDiffAt (e.1.open_target.mem_nhds (hKt hz))).congr_of_eventuallyEq ?_
    filter_upwards [e.1.open_target.mem_nhds (hKt hz)] with y hy
    exact indicator_of_mem hy _
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hz] with y hy
    exact hzero y hy

omit [RiemannSurface X] in
/-- The derivatives of a function vanish off its support. -/
theorem dbar_eq_zero_of_notMem {u : X → ℂ} {z : ℂ} (hz : e.1.symm z ∉ tsupport u) :
    del u e z = 0 ∧ dbar u e z = 0 := by
  by_cases ht : z ∈ e.1.target
  · have h : u ∘ e.1.symm =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(e.1.continuousAt_symm ht).preimage_mem_nhds
        ((isClosed_tsupport u).isOpen_compl.mem_nhds hz)] with y hy
      exact image_eq_zero_of_notMem_tsupport (f := u) hy
    simp only [del, dbar, indicator_of_mem ht, (wirtinger_congr h).1, (wirtinger_congr h).2,
      wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ)), deriv_const', and_self]
  · simp [del, dbar, indicator_of_notMem ht]

end Support

variable (X) in
/-- A partition of unity by smooth functions, each supported in a chart. -/
structure Cutoffs where
  /-- The number of functions. -/
  num : ℕ
  /-- Their charts. -/
  chart : Fin num → atlas ℂ X
  /-- The functions. -/
  fn : Fin num → X → ℂ
  /-- They are smooth. -/
  smooth : ∀ j, IsSmoothFunction (fn j)
  /-- They are real and not negative. -/
  nonneg : ∀ j x, ∃ t : ℝ, 0 ≤ t ∧ fn j x = t
  /-- They add up to one. -/
  sum_eq_one : ∀ x, ∑ j, fn j x = 1
  /-- Each is supported in its chart. -/
  tsupport_subset : ∀ j, tsupport (fn j) ⊆ (chart j).1.source

variable [RiemannSurface X] [CompactSpace X]

variable (X) in
/-- A compact surface has a partition of unity. -/
theorem nonempty_cutoffs : Nonempty (Cutoffs X) := by
  classical
  have hb : ∀ x : X, ∃ b : X → ℂ, IsSmoothFunction b ∧ (∀ y, ∃ t : ℝ, 0 ≤ t ∧ b y = t) ∧
      b =ᶠ[𝓝 x] 1 ∧ tsupport b ⊆ (chartAt ℂ x).source := fun x => by
    set e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ with he
    obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 e.1.open_target _
      (e.1.map_source (mem_chart_source ℂ x))
    let φ : ContDiffBump (e.1 x) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
    have hts : tsupport (fun z => (φ z : ℂ)) ⊆ Metric.closedBall (e.1 x) (δ / 2) := by
      refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
      rw [← φ.tsupport_eq]
      exact subset_tsupport _ fun h => hz (by simp [h])
    have hsub := hts.trans ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδt)
    obtain ⟨hs, hsupp⟩ := isSmoothFunction_indicator e (φ := fun z => (φ z : ℂ))
      (ofRealCLM.contDiff.comp φ.contDiff)
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts) hsub
    refine ⟨_, hs, fun y => ?_, ?_, hsupp.trans ?_⟩
    · by_cases hy : y ∈ e.1.source
      · exact ⟨φ (e.1 y), φ.nonneg, by simp [indicator_of_mem hy]⟩
      · exact ⟨0, le_rfl, by simp [indicator_of_notMem hy]⟩
    · filter_upwards [(e.1.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        (show x ∈ e.1.source ∩ e.1 ⁻¹' Metric.ball (e.1 x) (δ / 4) from
          ⟨mem_chart_source ℂ x, Metric.mem_ball_self (by linarith)⟩)] with y hy
      simp [indicator_of_mem hy.1, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)]
    · rintro _ ⟨z, hz, rfl⟩
      exact e.1.map_target (hsub hz)
  choose b hb using hb
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => {y | b x y = 1})
    fun x => (hb x).2.2.1
  let c : Fin s.card → X := fun j => (s.equivFin.symm j).1
  choose t ht0 ht using fun j => (hb (c j)).2.1
  set S : X → ℝ := fun y => ∑ j, t j y with hS
  have hSpos : ∀ y, 0 < S y := fun y => by
    have hy : y ∈ ⋃ x ∈ s, {y | b x y = 1} := by rw [hs]; trivial
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
    refine Finset.sum_pos' (fun j _ => ht0 j y) ⟨s.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    have h1 := ht (s.equivFin ⟨x, hx⟩) y
    simp only [c, Equiv.symm_apply_apply] at h1
    rw [show b x y = 1 from hxy] at h1
    have h2 : t (s.equivFin ⟨x, hx⟩) y = 1 := by exact_mod_cast h1.symm
    rw [h2]
    exact zero_lt_one
  have hScast : ∀ y, (S y : ℂ) = ∑ j, b (c j) y := fun y => by simp [hS, ht]
  refine ⟨⟨s.card, fun j => ⟨chartAt ℂ (c j), chart_mem_atlas ℂ (c j)⟩,
    fun j y => b (c j) y / ∑ i, b (c i) y, fun j e => ?_, fun j y => ?_, fun y => ?_, fun j => ?_⟩⟩
  · have hsum : ContDiffOn ℝ ∞ (fun z => ∑ i, b (c i) (e.1.symm z)) e.1.target :=
      ContDiffOn.sum fun i _ => (hb (c i)).1 e
    refine (((hb (c j)).1 e).mul (hsum.inv fun z _ => ?_)).congr fun z _ => div_eq_mul_inv _ _
    rw [← hScast]
    exact_mod_cast (hSpos _).ne'
  · refine ⟨t j y / S y, div_nonneg (ht0 j y) (hSpos y).le, ?_⟩
    rw [ht, ← hScast]
    push_cast
    rfl
  · rw [← Finset.sum_div, div_self]
    rw [← hScast]
    exact_mod_cast (hSpos y).ne'
  · refine (closure_mono fun y hy => ?_).trans (hb (c j)).2.2.2
    simp only [Function.mem_support, div_ne_zero_iff] at hy
    exact hy.1

/-- A density: coefficients transforming by the squared norm of the derivative of a change of
charts, integrable on compact parts of the targets. -/
def IsDensity (D : atlas ℂ X → ℂ → ℂ) : Prop :=
  ∀ e e' : atlas ℂ X, LocallyIntegrableOn (D e) e.1.target ∧
    ∀ z ∈ (e'.1.symm.trans e.1).source,
      D e' z = D e ((e'.1.symm.trans e.1) z) * normSq (deriv (e'.1.symm.trans e.1) z)

omit [RiemannSurface X] [CompactSpace X] in
/-- A continuous coefficient vanishing outside a compact part of a chart is integrable. -/
theorem integrableOn_of_eq_zero (e : atlas ℂ X) {f : ℂ → ℂ} (hf : ContinuousOn f e.1.target)
    {K : Set X} (hK : IsCompact K) (hKe : K ⊆ e.1.source)
    (hzero : ∀ z ∈ e.1.target, e.1.symm z ∉ K → f z = 0) : IntegrableOn f e.1.target := by
  have hK' : IsCompact (e.1 '' K) := hK.image_of_continuousOn (e.1.continuousOn.mono hKe)
  have hKt : e.1 '' K ⊆ e.1.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.1.map_source (hKe hx)
  refine ((hf.mono hKt).integrableOn_compact hK').of_forall_sdiff_eq_zero
    e.1.open_target.measurableSet fun z hz => hzero z hz.1 fun h => hz.2 ?_
  exact ⟨_, h, e.1.right_inv hz.1⟩

omit [RiemannSurface X] in
/-- A density times a function, in a chart. -/
theorem integrableOn_mul_density {D : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D) {h : X → ℂ}
    (hh : Continuous h) (e : atlas ℂ X) (hsub : tsupport h ⊆ e.1.source) :
    IntegrableOn (fun z => h (e.1.symm z) * D e z) e.1.target := by
  set K := e.1 '' tsupport h
  have hK : IsCompact K :=
    (isClosed_tsupport h).isCompact.image_of_continuousOn (e.1.continuousOn.mono hsub)
  have hKt : K ⊆ e.1.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.1.map_source (hsub hx)
  have hi : IntegrableOn (fun z => h (e.1.symm z) * D e z) K :=
    ((hD e e).1.integrableOn_compact_subset hKt hK).continuousOn_mul
      (hh.comp_continuousOn (e.1.continuousOn_symm.mono hKt)) hK
  refine hi.of_forall_sdiff_eq_zero e.1.open_target.measurableSet fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport (fun h' => hz.2 ⟨_, h', e.1.right_inv hz.1⟩), zero_mul]

omit [CompactSpace X] in
/-- The integral of a function times a density may be computed in either of two charts that hold
the support of the function. -/
theorem setIntegral_mul_density_comm {D : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D) {h : X → ℂ}
    (e e' : atlas ℂ X) (hsub : tsupport h ⊆ e.1.source) (hsub' : tsupport h ⊆ e'.1.source) :
    ∫ z in e.1.target, h (e.1.symm z) * D e z = ∫ z in e'.1.target, h (e'.1.symm z) * D e' z := by
  set w := e'.1.symm.trans e.1 with hw
  have hwd : ∀ z ∈ w.source, DifferentiableAt ℂ w z := fun z hz =>
    differentiableAt_transition e e' hz
  have himage : w '' w.source = w.target := w.image_source_eq_target
  have hS : w.source ⊆ e'.1.target := fun z hz => by
    simp only [hw, OpenPartialHomeomorph.trans_source, mem_inter_iff] at hz
    exact hz.1
  have hT : w.target ⊆ e.1.target := fun z hz => by
    simp only [hw, OpenPartialHomeomorph.trans_target, mem_inter_iff] at hz
    exact hz.1
  have e1 : ∫ z in e.1.target, h (e.1.symm z) * D e z =
      ∫ z in w.target, h (e.1.symm z) * D e z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.1.open_target.measurableSet hT
      fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport (f := h) (fun h' => hz.2 ?_), zero_mul]
    simpa [hw, hz.1] using hsub' h'
  have e2 : ∫ z in e'.1.target, h (e'.1.symm z) * D e' z =
      ∫ z in w.source, h (e'.1.symm z) * D e' z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e'.1.open_target.measurableSet hS
      fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport (f := h) (fun h' => hz.2 ?_), zero_mul]
    simpa [hw, hz.1] using hsub h'
  rw [e1, e2, ← himage, integral_image_eq_integral_abs_det_fderiv_smul volume
    w.open_source.measurableSet
    (fun z hz => ((hwd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) w.injOn]
  refine setIntegral_congr_fun w.open_source.measurableSet fun z hz => ?_
  change |(fderiv ℝ w z).det| • (h (e.1.symm (w z)) * D e (w z)) = _
  rw [det_fderiv, (wirtinger_of_differentiableAt (hwd z hz)).1,
    (wirtinger_of_differentiableAt (hwd z hz)).2, map_zero, sub_zero,
    abs_of_nonneg (normSq_nonneg _), symm_transition e e' hz, (hD e e').2 z hz,
    Complex.real_smul]
  ring

/-- The sum of the integrals in the charts of a partition of unity. -/
def Cutoffs.integral (C : Cutoffs X) (D : atlas ℂ X → ℂ → ℂ) : ℂ :=
  ∑ j, ∫ z in (C.chart j).1.target, C.fn j ((C.chart j).1.symm z) * D (C.chart j) z

omit [RiemannSurface X] [CompactSpace X] in
/-- A smooth function is continuous. -/
theorem IsSmoothFunction.continuous {u : X → ℂ} (hu : IsSmoothFunction u) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  let e : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
  have hx : x ∈ e.1.source := mem_chart_source ℂ x
  have h : ContinuousAt ((u ∘ e.1.symm) ∘ e.1) x :=
    ((hu e).continuousOn.continuousAt (e.1.open_target.mem_nhds (e.1.map_source hx))).comp
      (e.1.continuousAt hx)
  refine h.congr ?_
  filter_upwards [e.1.open_source.mem_nhds hx] with y hy
  simp [e.1.left_inv hy]

/-- Any partition computes the integral of a function supported in a chart times a density. -/
theorem Cutoffs.integral_mul_eq (C : Cutoffs X) {D : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D)
    {h : X → ℂ} (hh : Continuous h) (e : atlas ℂ X) (hsub : tsupport h ⊆ e.1.source) :
    C.integral (fun e z => h (e.1.symm z) * D e z) =
      ∫ z in e.1.target, h (e.1.symm z) * D e z := by
  have hc : ∀ j, Continuous fun x => C.fn j x * h x := fun j =>
    (C.smooth j).continuous.mul hh
  have key : ∀ j,
      ∫ z in (C.chart j).1.target,
        C.fn j ((C.chart j).1.symm z) * (h ((C.chart j).1.symm z) * D (C.chart j) z) =
      ∫ z in e.1.target, C.fn j (e.1.symm z) * h (e.1.symm z) * D e z := fun j => by
    simp only [← mul_assoc]
    exact setIntegral_mul_density_comm hD (h := fun x => C.fn j x * h x) (C.chart j) e
      ((tsupport_mul_subset_left).trans (C.tsupport_subset j))
      ((tsupport_mul_subset_right).trans hsub)
  simp only [Cutoffs.integral, key]
  rw [← integral_finsetSum _ fun j _ => integrableOn_mul_density hD (hc j) e
    ((tsupport_mul_subset_right).trans hsub)]
  refine setIntegral_congr_fun e.1.open_target.measurableSet fun z _ => ?_
  simp only [← Finset.sum_mul, C.sum_eq_one, one_mul]

/-- The integral of a density over the surface. -/
def integralForm (D : atlas ℂ X → ℂ → ℂ) : ℂ :=
  (nonempty_cutoffs X).some.integral D

/-- A density vanishing outside a compact part of a chart is integrated in the chart. -/
theorem integralForm_eq_setIntegral {D : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D) (e : atlas ℂ X)
    {K : Set X} (hK : IsCompact K) (hKe : K ⊆ e.1.source)
    (hzero : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, e'.1.symm z ∉ K → D e' z = 0) :
    integralForm D = ∫ z in e.1.target, D e z := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV, hKV, hVc, hVsub⟩ : ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧
      closure V ⊆ e.1.source := by
    have hK' : IsCompact (e.1 '' K) := hK.image_of_continuousOn (e.1.continuousOn.mono hKe)
    have hKt : e.1 '' K ⊆ e.1.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.1.map_source (hKe hx)
    obtain ⟨η, hη, hηs⟩ := hK'.exists_cthickening_subset_open e.1.open_target hKt
    have hc : IsCompact (e.1.symm '' Metric.cthickening η (e.1 '' K)) :=
      hK'.cthickening.image_of_continuousOn (e.1.continuousOn_symm.mono hηs)
    have hsub : closure (e.1.source ∩ e.1 ⁻¹' Metric.thickening η (e.1 '' K)) ⊆
        e.1.symm '' Metric.cthickening η (e.1 '' K) :=
      closure_minimal (fun x hx => ⟨e.1 x, Metric.thickening_subset_cthickening _ _ hx.2,
        e.1.left_inv hx.1⟩) hc.isClosed
    refine ⟨_, e.1.isOpen_inter_preimage Metric.isOpen_thickening, fun x hx => ⟨hKe hx,
      Metric.self_subset_thickening hη _ (mem_image_of_mem e.1 hx)⟩,
      hc.of_isClosed_subset isClosed_closure hsub, hsub.trans ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact e.1.map_target (hηs hz)
  have : NormalSpace X := inferInstance
  obtain ⟨h, h1, h0, -⟩ := exists_continuous_one_zero_of_isCompact hK hV.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKV)
  set g : X → ℂ := fun x => (h x : ℂ) with hg
  have hgc : Continuous g := continuous_ofReal.comp h.continuous
  have hgs : tsupport g ⊆ e.1.source := by
    refine (closure_mono fun x hx => ?_).trans hVsub
    by_contra hxV
    exact hx (by simp [hg, h0 hxV])
  have key : ∀ e' : atlas ℂ X, ∀ z ∈ e'.1.target, g (e'.1.symm z) * D e' z = D e' z := by
    intro e' z hz
    by_cases hzK : e'.1.symm z ∈ K
    · simp [hg, h1 hzK]
    · rw [hzero e' z hz hzK, mul_zero]
  calc integralForm D = C.integral (fun e' z => g (e'.1.symm z) * D e' z) := by
        rw [hC]
        refine Finset.sum_congr rfl fun j _ =>
          setIntegral_congr_fun (C.chart j).1.open_target.measurableSet fun z hz => ?_
        simp only [key (C.chart j) z hz]
    _ = ∫ z in e.1.target, g (e.1.symm z) * D e z := C.integral_mul_eq hD hgc e hgs
    _ = ∫ z in e.1.target, D e z :=
        setIntegral_congr_fun e.1.open_target.measurableSet fun z hz => key e z hz

/-- The integral is additive. -/
theorem integralForm_add {D D' : atlas ℂ X → ℂ → ℂ} (hD : IsDensity D) (hD' : IsDensity D') :
    integralForm (D + D') = integralForm D + integralForm D' := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  simp only [hC, Cutoffs.integral, ← Finset.sum_add_distrib, Pi.add_apply, mul_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_add (integrableOn_mul_density hD (C.smooth j).continuous _ (C.tsupport_subset j))
    (integrableOn_mul_density hD' (C.smooth j).continuous _ (C.tsupport_subset j))

/-- The integral is homogeneous. -/
theorem integralForm_smul (c : ℂ) (D : atlas ℂ X → ℂ → ℂ) :
    integralForm (c • D) = c * integralForm D := by
  simp only [integralForm, Cutoffs.integral, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    ← integral_const_mul]
  simp only [mul_left_comm]

/-- The pairing of a form of type `(0, 1)` with a form of type `(1, 0)`. -/
def formPairing (σ θ : atlas ℂ X → ℂ → ℂ) : ℂ :=
  integralForm fun e z => σ e z * θ e z

omit [RiemannSurface X] [CompactSpace X] in
/-- The product of a `(0, 1)` form and a `(1, 0)` form transforms as a density. -/
theorem isDensity_mul {σ θ : atlas ℂ X → ℂ → ℂ}
    (hσ : ∀ e : atlas ℂ X, ContinuousOn (σ e) e.1.target)
    (hθ : ∀ e : atlas ℂ X, ContinuousOn (θ e) e.1.target)
    (tσ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      σ e' z = σ e ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z))
    (tθ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) :
    IsDensity fun e z => σ e z * θ e z := fun e e' =>
  ⟨((hσ e).mul (hθ e)).locallyIntegrableOn e.1.open_target.measurableSet, fun z hz => by
    simp only [tσ e e' z hz, tθ e e' z hz, normSq_eq_conj_mul_self]
    ring⟩

omit [RiemannSurface X] [CompactSpace X] in
/-- The pairing integrand of a smooth and a holomorphic form is a density. -/
theorem isDensity_zeroOne_mul {σ θ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hθ : θ ∈ holomorphicOneForms X) : IsDensity fun e z => σ e z * θ e z :=
  isDensity_mul (fun e => (hσ e e).1.continuousOn) (fun e => (hθ e e).1.continuousOn)
    (fun e e' => (hσ e e').2.2) fun e e' => (hθ e e').2.2

/-- A sum of densities whose values cancel has integral zero, each computed in its chart. -/
theorem sum_setIntegral_eq_zero {n : ℕ} {E : Fin n → atlas ℂ X → ℂ → ℂ}
    (hE : ∀ j, IsDensity (E j)) (c : Fin n → atlas ℂ X) {K : Fin n → Set X}
    (hK : ∀ j, IsCompact (K j)) (hKc : ∀ j, K j ⊆ (c j).1.source)
    (hzero : ∀ j (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∉ K j → E j e z = 0)
    (hsum : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, ∑ j, E j e z = 0) :
    ∑ j, ∫ z in (c j).1.target, E j (c j) z = 0 := by
  simp only [← integralForm_eq_setIntegral (hE _) (c _) (hK _) (hKc _) (hzero _)]
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  simp only [hC, Cutoffs.integral]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← integral_finsetSum _ fun j _ =>
    integrableOn_mul_density (hE j) (C.smooth i).continuous _ (C.tsupport_subset i)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  rw [← Finset.mul_sum, hsum _ z hz, mul_zero]

omit [RiemannSurface X] [CompactSpace X] in
/-- The derivatives of the members of a partition of unity cancel. -/
theorem Cutoffs.sum_dbar_eq_zero (C : Cutoffs X) (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target) :
    ∑ j, del (C.fn j) e z = 0 ∧ ∑ j, dbar (C.fn j) e z = 0 := by
  have h : ∀ s : Finset (Fin C.num),
      IsSmoothFunction (fun x => ∑ j ∈ s, C.fn j x) ∧
      del (fun x => ∑ j ∈ s, C.fn j x) e z = ∑ j ∈ s, del (C.fn j) e z ∧
      dbar (fun x => ∑ j ∈ s, C.fn j x) e z = ∑ j ∈ s, dbar (C.fn j) e z := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using isSmoothFunction_const (0 : ℂ), ?_, ?_⟩ <;>
        simp [del, dbar, indicator_of_mem hz, Function.comp_def,
          wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hadd := dbar_add (C.smooth a) ih.1
      refine ⟨(C.smooth a).add ih.1, ?_, ?_⟩
      · rw [← ih.2.1]; exact congrFun (congrFun hadd.2 e) z
      · rw [← ih.2.2]; exact congrFun (congrFun hadd.1 e) z
  obtain ⟨-, h1, h2⟩ := h Finset.univ
  simp only [C.sum_eq_one] at h1 h2
  rw [← h1, ← h2]
  simp [del, dbar, indicator_of_mem hz, Function.comp_def,
    wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))]

/-- **Stokes.** The `∂̄` of a function pairs to zero with a form which is holomorphic next to the
support of the function. -/
theorem formPairing_dbar_eq_zero_of_analyticAt {u : X → ℂ} (hu : IsSmoothFunction u)
    {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ tsupport u → AnalyticAt ℂ (θ e) z)
    (hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∈ tsupport u →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) :
    formPairing (dbar u) θ = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  set E : Fin C.num → atlas ℂ X → ℂ → ℂ := fun j e z =>
    dbar (C.fn j) e z * (u (e.1.symm z) * θ e z) with hE
  have hmul : ∀ (e : atlas ℂ X) (a : ℂ → ℂ), ContinuousOn a e.1.target →
      (∀ z, e.1.symm z ∉ tsupport u → a z = 0) →
      ContinuousOn (fun z => a z * θ e z) e.1.target := fun e a ha h0 z hz => by
    by_cases h : e.1.symm z ∈ tsupport u
    · exact (ha z hz).mul (hθ e z hz h).continuousAt.continuousWithinAt
    · refine (continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_).continuousWithinAt
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds
        ((isClosed_tsupport u).isOpen_compl.mem_nhds h)] with y hy
      rw [h0 y hy, zero_mul]
  have hcont : ∀ e : atlas ℂ X, ContinuousOn (fun z => u (e.1.symm z) * θ e z) e.1.target :=
    fun e => hmul e _ (hu e).continuousOn fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hdens : ∀ j, IsDensity (E j) := fun j => by
    refine isDensity_mul (fun e => (dbar_mem (C.smooth j) e e).1.continuousOn) hcont
      (fun e e' z hz => (dbar_transition (C.smooth j) e e' hz).2) fun e e' z hz => ?_
    rw [symm_transition e e' hz]
    by_cases h : e'.1.symm z ∈ tsupport u
    · rw [hθt e e' z hz h]
      ring
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hzero := sum_setIntegral_eq_zero hdens C.chart (K := fun j => tsupport (C.fn j))
    (fun j => (isClosed_tsupport _).isCompact) C.tsupport_subset
    (fun j e z _ hz => by simp [hE, (dbar_eq_zero_of_notMem e hz).2])
    fun e z hz => by simp [hE, ← Finset.sum_mul, (C.sum_dbar_eq_zero e hz).2]
  rw [formPairing, hC]
  change ∑ j, ∫ z in (C.chart j).1.target,
    C.fn j ((C.chart j).1.symm z) * (dbar u (C.chart j) z * θ (C.chart j) z) = 0
  rw [← neg_eq_zero, ← hzero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set e := C.chart j with he
  obtain ⟨hqd, hqc, hqs⟩ := contDiff_indicator e ((C.smooth j).mul hu)
    ((isClosed_tsupport _).isCompact) (tsupport_mul_subset_left.trans (C.tsupport_subset j))
  set q := e.1.target.indicator ((C.fn j * u) ∘ e.1.symm) with hq
  set f : ℂ → ℂ := fun z => q z * θ e z with hf
  have hf0 : ∀ z ∈ e.1.target, e.1.symm z ∉ tsupport u → f =ᶠ[𝓝 z] fun _ => 0 := fun z hz h => by
    filter_upwards [e.1.open_target.mem_nhds hz, (e.1.continuousAt_symm hz).preimage_mem_nhds
      ((isClosed_tsupport u).isOpen_compl.mem_nhds h)] with y hy hy'
    simp [hf, hq, indicator_of_mem hy, image_eq_zero_of_notMem_tsupport hy']
  have hfd : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport q
    · by_cases h : e.1.symm z ∈ tsupport u
      · exact ((hqd.of_le (by simp)).contDiffAt).mul
          (((hθ e z (hqs hz) h).contDiffAt (n := 1)).restrict_scalars ℝ)
      · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hf0 z (hqs hz) h)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [hf, hy]
  have hfc : HasCompactSupport f := hqc.mul_right
  have h0 := (integral_wirtinger_eq_zero hfd hfc).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.1.target) fun z hz => ?_] at h0
  swap
  · exact (wirtinger_of_notMem_tsupport fun h => hz (hqs (tsupport_mul_subset_left h))).2
  have hval : ∀ z ∈ e.1.target, wirtingerBar f z =
      C.fn j (e.1.symm z) * (dbar u e z * θ e z) + E j e z := by
    intro z hz
    by_cases hsu : e.1.symm z ∈ tsupport u
    · have hq' : q =ᶠ[𝓝 z] (C.fn j * u) ∘ e.1.symm := by
        filter_upwards [e.1.open_target.mem_nhds hz] with y hy
        exact indicator_of_mem hy _
      have hθd := (hθ e z hz hsu).differentiableAt
      rw [(wirtinger_mul ((hqd.differentiable (by simp)).differentiableAt)
        (hθd.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hθd).2, mul_zero,
        add_zero, (wirtinger_congr hq').2]
      have h := (dbar_mul (C.smooth j) hu e hz).2
      simp only [dbar, indicator_of_mem hz] at h
      rw [h]
      simp only [hE, dbar, indicator_of_mem hz]
      ring
    · simp [hE, (wirtinger_congr (hf0 z hz hsu)).2, (dbar_eq_zero_of_notMem e hsu).2,
        image_eq_zero_of_notMem_tsupport hsu,
        wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))]
  rw [setIntegral_congr_fun e.1.open_target.measurableSet hval, integral_add] at h0
  · linear_combination -h0
  · exact integrableOn_of_eq_zero e
      ((((C.smooth j) e).continuousOn).mul
        (hmul e _ (dbar_mem hu e e).1.continuousOn fun z hz => (dbar_eq_zero_of_notMem e hz).2))
      (isClosed_tsupport _).isCompact (C.tsupport_subset j)
      fun z _ hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  · exact integrableOn_of_eq_zero e
      ((dbar_mem (C.smooth j) e e).1.continuousOn.mul (hcont e))
      (isClosed_tsupport _).isCompact (C.tsupport_subset j)
      fun z _ hz => by simp [hE, (dbar_eq_zero_of_notMem e hz).2]

/-- **Stokes.** The `∂̄` of a function pairs to zero with every holomorphic form. -/
theorem formPairing_dbar_eq_zero {u : X → ℂ} (hu : IsSmoothFunction u)
    {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X) : formPairing (dbar u) θ = 0 :=
  formPairing_dbar_eq_zero_of_analyticAt hu
    (fun e _ hz _ => (hθ e e).1.analyticAt (e.1.open_target.mem_nhds hz))
    fun e e' z hz _ => (hθ e e').2.2 z hz

omit [CompactSpace X] in
/-- The squared norm of the derivatives is a density. -/
theorem isDensity_normSq {u : X → ℂ} (hu : IsSmoothFunction u) :
    IsDensity (fun e z => (normSq (del u e z) : ℂ)) ∧
      IsDensity fun e z => (normSq (dbar u e z) : ℂ) := by
  have hc : ∀ e : atlas ℂ X, ContinuousOn (del u e) e.1.target := fun e =>
    ((contDiffOn_wirtinger e.1.open_target (hu e)).1.continuousOn).congr
      fun z hz => indicator_of_mem hz _
  refine ⟨fun e e' => ⟨(continuous_ofReal.comp continuous_normSq).comp_continuousOn (hc e)
      |>.locallyIntegrableOn e.1.open_target.measurableSet, fun z hz => ?_⟩,
    fun e e' => ⟨(continuous_ofReal.comp continuous_normSq).comp_continuousOn
      (dbar_mem hu e e).1.continuousOn |>.locallyIntegrableOn e.1.open_target.measurableSet,
      fun z hz => ?_⟩⟩
  · simp only [(dbar_transition hu e e' hz).1, normSq_mul, ofReal_mul]
  · simp only [(dbar_transition hu e e' hz).2, normSq_mul, normSq_conj, ofReal_mul]

/-- **The energy identity.** `∫ |∂u|² = ∫ |∂̄u|²` on a compact surface. -/
theorem integralForm_normSq_del_eq {u : X → ℂ} (hu : IsSmoothFunction u) :
    integralForm (fun e z => (normSq (del u e z) : ℂ)) =
      integralForm fun e z => (normSq (dbar u e z) : ℂ) := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  set v : X → ℂ := fun x => conj (u x) with hvdef
  have hv : IsSmoothFunction v := hu.conj
  set E : Fin C.num → atlas ℂ X → ℂ → ℂ := fun j e z =>
    v (e.1.symm z) * (del u e z * dbar (C.fn j) e z - dbar u e z * del (C.fn j) e z) with hE
  have hc : ∀ (f : X → ℂ), IsSmoothFunction f → ∀ e : atlas ℂ X,
      ContinuousOn (del f e) e.1.target ∧ ContinuousOn (dbar f e) e.1.target := fun f hf e =>
    ⟨((contDiffOn_wirtinger e.1.open_target (hf e)).1.continuousOn).congr
      fun z hz => indicator_of_mem hz _, (dbar_mem hf e e).1.continuousOn⟩
  have hEc : ∀ j (e : atlas ℂ X), ContinuousOn (E j e) e.1.target := fun j e =>
    (hv e).continuousOn.mul (((hc u hu e).1.mul (hc _ (C.smooth j) e).2).sub
      ((hc u hu e).2.mul (hc _ (C.smooth j) e).1))
  have hdens : ∀ j, IsDensity (E j) := fun j e e' =>
    ⟨(hEc j e).locallyIntegrableOn e.1.open_target.measurableSet, fun z hz => by
      simp only [hE, (dbar_transition hu e e' hz).1, (dbar_transition hu e e' hz).2,
        (dbar_transition (C.smooth j) e e' hz).1, (dbar_transition (C.smooth j) e e' hz).2,
        symm_transition e e' hz, normSq_eq_conj_mul_self]
      ring⟩
  have hzero := sum_setIntegral_eq_zero hdens C.chart (K := fun j => tsupport (C.fn j))
    (fun j => (isClosed_tsupport _).isCompact) C.tsupport_subset
    (fun j e z _ hz => by simp [hE, (dbar_eq_zero_of_notMem e hz)])
    fun e z hz => by
      simp [hE, ← Finset.mul_sum, Finset.sum_sub_distrib, (C.sum_dbar_eq_zero e hz)]
  rw [hC, hC, ← sub_eq_zero, Cutoffs.integral, Cutoffs.integral, ← Finset.sum_sub_distrib,
    ← neg_eq_zero, ← hzero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set e := C.chart j with he
  have hD := isDensity_normSq hu
  rw [← integral_sub (integrableOn_mul_density hD.1 (C.smooth j).continuous e (C.tsupport_subset j))
    (integrableOn_mul_density hD.2 (C.smooth j).continuous e (C.tsupport_subset j))]
  obtain ⟨hbd, hbc, hbs⟩ := contDiff_indicator e ((C.smooth j).mul hv)
    ((isClosed_tsupport _).isCompact) (tsupport_mul_subset_left.trans (C.tsupport_subset j))
  have hG := integral_wirtinger_mul_sub_eq_zero e.1.open_target
    ((hu e).of_le (by simp)) (hbd.of_le (by simp)) hbc hbs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.1.target) fun z hz => ?_] at hG
  swap
  · simp [wirtinger_of_notMem_tsupport fun h => hz (hbs h)]
  have hi1 := (integrableOn_mul_density hD.1 (C.smooth j).continuous e (C.tsupport_subset j)).sub
    (integrableOn_mul_density hD.2 (C.smooth j).continuous e (C.tsupport_subset j))
  have hi2 := integrableOn_of_eq_zero e (hEc j e) (isClosed_tsupport _).isCompact
    (C.tsupport_subset j) fun z _ hz => by simp [hE, (dbar_eq_zero_of_notMem e hz)]
  simp only [Pi.sub_def] at hi1
  rw [neg_eq_iff_add_eq_zero, ← integral_add hi1 hi2, ← hG]
  refine setIntegral_congr_fun e.1.open_target.measurableSet fun z hz => ?_
  have hb : e.1.target.indicator ((C.fn j * v) ∘ e.1.symm) =ᶠ[𝓝 z] (C.fn j * v) ∘ e.1.symm := by
    filter_upwards [e.1.open_target.mem_nhds hz] with y hy
    exact indicator_of_mem hy _
  obtain ⟨h1, h2⟩ := dbar_mul (C.smooth j) hv e hz
  have h3 := wirtinger_conj (hu.differentiableAt e hz)
  simp only [del, dbar, indicator_of_mem hz] at h1 h2
  simp only [hE, del, dbar, indicator_of_mem hz,
    (wirtinger_congr hb).1, (wirtinger_congr hb).2, h1, h2]
  rw [show v ∘ e.1.symm = fun w => conj ((u ∘ e.1.symm) w) from rfl, h3.1, h3.2,
    normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
  ring

end

end StableMappingClass.Moduli
