/-
The primitive of a closed two-form vanishing on a subspace.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Poincaré lemma relative to a subspace, with parameters

Let `a` be an idempotent linear map of the fibre of a product of a parameter space and a fibre,
and contract a fibre point `z` to the kernel of `a` by `z + (t - 1) • a z`, `0 ≤ t ≤ 1`. A
holomorphic family of closed two-forms on the fibres, on an open set stable under the contraction,
which is zero on the vectors of the kernel at the points of the kernel, has the primitive
`∫ ω (a z, ·) dt` along the contraction. This primitive vanishes at the points of the kernel, and
to second order where moreover the form is zero: for a Lagrangian kernel it is the one-form
`p dq` of a chart, and with it Moser's argument gives relative Darboux coordinates.

## Main definitions

* `FarTopology.SkeinFloer.contraction`
* `FarTopology.SkeinFloer.coneIntegrand`
* `FarTopology.SkeinFloer.conePrimitive`: the primitive.

## Main results

* `FarTopology.SkeinFloer.hasFDerivAt_intervalIntegral`
* `FarTopology.SkeinFloer.conePrimitive_spec`
-/

open Set Filter Topology Metric MeasureTheory
open scoped Interval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.SkeinFloer

universe u

section Integral

variable {P G : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- An integral over `[0, 1]` of an analytic function of a parameter and a complex variable is
differentiated under the integral sign. -/
theorem hasFDerivAt_intervalIntegral {ψ : P × ℂ → G} {U : Set P} (hU : IsOpen U)
    (hψ : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ ψ (p, (t : ℂ))) {p₀ : P} (hp₀ : p₀ ∈ U) :
    HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, ψ (p, (t : ℂ)))
      (∫ t in (0 : ℝ)..1, (fderiv ℂ ψ (p₀, (t : ℂ))).comp (ContinuousLinearMap.inl ℂ P ℂ)) p₀ := by
  have := FiniteDimensional.complete ℂ G
  have := FiniteDimensional.proper ℂ P
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp₀)
  let F' : P → ℝ → P →L[ℂ] G := fun p t =>
    (fderiv ℂ ψ (p, (t : ℂ))).comp (ContinuousLinearMap.inl ℂ P ℂ)
  have hF' : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun q : P × ℝ => F' q.1 q.2) (p, t) := fun p hp t ht => by
    have h1 : ContinuousAt (fderiv ℂ ψ) (p, (t : ℂ)) := (hψ p hp t ht).fderiv.continuousAt
    exact (h1.comp_of_eq (f := fun q : P × ℝ => (q.1, (q.2 : ℂ))) (by fun_prop) rfl).clm_comp
      continuousAt_const
  have hcont : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun s : ℝ => ψ (p, (s : ℂ))) t := fun p hp t ht =>
    (hψ p hp t ht).continuousAt.comp_of_eq (by fun_prop) rfl
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ r).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn (f := fun q : P × ℝ => F' q.1 q.2)
      fun q hq => (hF' q.1 (hrU hq.1) q.2 hq.2).continuousWithinAt
  have hI : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun p t => ψ (p, (t : ℂ))) (F' := F')
    (bound := fun _ => C) (ball_mem_nhds p₀ hr)
    (by
      filter_upwards [hU.mem_nhds hp₀] with p hp
      exact ((continuousOn_of_forall_continuousAt (hcont p hp)).aestronglyMeasurable
        measurableSet_Icc).mono_set hI)
    ((continuousOn_of_forall_continuousAt (hcont p₀ hp₀)).intervalIntegrable_of_Icc zero_le_one)
    (((continuousOn_of_forall_continuousAt fun t ht =>
      (hF' p₀ hp₀ t ht).comp_of_eq (f := fun s : ℝ => (p₀, s)) (by fun_prop) rfl
        ).aestronglyMeasurable measurableSet_Icc).mono_set hI)
    (ae_of_all _ fun t ht p hp => hC (p, t) ⟨ball_subset_closedBall hp, hI ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht p hp => by
      have h := (hψ p (hrU (ball_subset_closedBall hp)) t (hI ht)).differentiableAt.hasFDerivAt
      exact h.comp p (hasFDerivAt_prodMk_left p (t : ℂ)))

end Integral

variable {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The contraction to the kernel of `a`, linear in the point. -/
def contraction (a : F →L[ℂ] F) (t : ℂ) : F →L[ℂ] F :=
  ContinuousLinearMap.id ℂ F + (t - 1) • a

/-- The integrand of the cone construction: `v ↦ ω_{(b, h_t z)} (a z, h_t v)`. -/
def coneIntegrand (a : F →L[ℂ] F) (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) (q : (P × F) × ℂ) : F →L[ℂ] ℂ :=
  (ω (q.1.1, contraction a q.2 q.1.2) (a q.1.2)).comp (contraction a q.2)

/-- The primitive `∫₀¹ ω_{(b, h_t z)} (a z, h_t ·) dt` of the cone construction. -/
def conePrimitive (a : F →L[ℂ] F) (ω : P × F → F →L[ℂ] F →L[ℂ] ℂ) (x : P × F) : F →L[ℂ] ℂ :=
  ∫ t in (0 : ℝ)..1, coneIntegrand a ω (x, (t : ℂ))

variable [FiniteDimensional ℂ P] [FiniteDimensional ℂ F]

/-- **The Poincaré lemma relative to a subspace, with parameters.** For a family of closed
two-forms which restrict to zero on the kernel of the idempotent `a`, the cone construction is, on
an open set stable under the contraction, a primitive vanishing at the points of the kernel, with
zero derivative where moreover the form is zero. -/
theorem conePrimitive_spec (a : F →L[ℂ] F) {U : Set (P × F)} (hU : IsOpen U)
    (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x.1, contraction a (t : ℂ) x.2) ∈ U)
    (ha : ∀ z, a (a z) = a z) {ω : P × F → F →L[ℂ] F →L[ℂ] ℂ} (hω : AnalyticOnNhd ℂ ω U)
    (hskew : ∀ x ∈ U, ∀ u v, ω x u v = -ω x v u)
    (hclosed : ∀ x ∈ U, ∀ u v w : F,
      fderiv ℂ ω x (0, u) v w + fderiv ℂ ω x (0, v) w u + fderiv ℂ ω x (0, w) u v = 0)
    (hker : ∀ x ∈ U, a x.2 = 0 → ∀ u v, a u = 0 → a v = 0 → ω x u v = 0) :
    AnalyticOnNhd ℂ (conePrimitive a ω) U ∧ (∀ x ∈ U, a x.2 = 0 → conePrimitive a ω x = 0) ∧
      (∀ x ∈ U, a x.2 = 0 → ω x = 0 → fderiv ℂ (conePrimitive a ω) x = 0) ∧
      ∀ x ∈ U, ∀ u v, fderiv ℂ (conePrimitive a ω) x (0, u) v -
        fderiv ℂ (conePrimitive a ω) x (0, v) u = ω x u v := by
  have := FiniteDimensional.complete ℂ (P × F)
  set ψ := coneIntegrand a ω with hψdef
  let h : ℂ → F →L[ℂ] F := contraction a
  -- the contraction of the total space
  let H : ℂ → (P × F) →L[ℂ] (P × F) := fun t =>
    (ContinuousLinearMap.fst ℂ P F).prod ((h t).comp (ContinuousLinearMap.snd ℂ P F))
  let aS : (P × F) →L[ℂ] F := a.comp (ContinuousLinearMap.snd ℂ P F)
  have hh : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ ψ (x, (t : ℂ)) := by
    intro x hx t ht
    have hc : AnalyticAt ℂ (fun q : (P × F) × ℂ => contraction a q.2) (x, (t : ℂ)) :=
      analyticAt_const.add ((analyticAt_snd.sub analyticAt_const).smul analyticAt_const)
    have hfib : AnalyticAt ℂ (fun q : (P × F) × ℂ => q.1.2) (x, (t : ℂ)) :=
      analyticAt_snd.comp analyticAt_fst
    have hp : AnalyticAt ℂ (fun q : (P × F) × ℂ => (q.1.1, contraction a q.2 q.1.2))
        (x, (t : ℂ)) :=
      (analyticAt_fst.comp analyticAt_fst).prod
        (((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp₂ hc hfib)
    have hωp : AnalyticAt ℂ (fun q : (P × F) × ℂ => ω (q.1.1, contraction a q.2 q.1.2))
        (x, (t : ℂ)) :=
      (hω _ (hstar x hx t ht)).comp (x := (x, (t : ℂ))) hp
    have haz : AnalyticAt ℂ (fun q : (P × F) × ℂ => a q.1.2) (x, (t : ℂ)) :=
      (a.analyticAt x.2).comp (x := (x, (t : ℂ))) hfib
    have hωa : AnalyticAt ℂ (fun q : (P × F) × ℂ => ω (q.1.1, contraction a q.2 q.1.2) (a q.1.2))
        (x, (t : ℂ)) :=
      ((ContinuousLinearMap.id ℂ (F →L[ℂ] F →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ hωp haz
    exact ((ContinuousLinearMap.compL ℂ F F ℂ).analyticAt_bilinear _).comp₂ hωa hc
  rw [show conePrimitive a ω = fun x => ∫ t in (0 : ℝ)..1, ψ (x, (t : ℂ)) from rfl]
  refine ⟨StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hU fun x hx =>
      (hasFDerivAt_intervalIntegral hU hh hx).differentiableAt.differentiableWithinAt,
    fun x _ hx0 => ?_, ?_⟩
  · have h0 : ∀ t : ℝ, ψ (x, (t : ℂ)) = 0 := fun t => by simp [ψ, coneIntegrand, hx0]
    simp [h0]
  -- the derivative of the integrand in the point
  have hpart : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c : P × F) (v : F),
      (fderiv ℂ ψ (x, (t : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × F) ℂ) c v =
        fderiv ℂ ω (x.1, h t x.2) (c.1, h t c.2) (a x.2) (h t v) +
          ω (x.1, h t x.2) (a c.2) (h t v) := by
    intro x hx t ht c v
    have hωt : DifferentiableAt ℂ ω (H t x) := (hω _ (hstar x hx t ht)).differentiableAt
    have h1 : HasFDerivAt (fun y => ω (H t y)) ((fderiv ℂ ω (H t x)).comp (H t)) x :=
      hωt.hasFDerivAt.comp x (H t).hasFDerivAt
    have h2 := (h1.clm_apply aS.hasFDerivAt).clm_comp (hasFDerivAt_const (h (t : ℂ)) x)
    have hc : HasFDerivAt (fun y => ψ (y, (t : ℂ)))
        ((fderiv ℂ ψ (x, (t : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × F) ℂ)) x :=
      HasFDerivAt.comp (g := ψ) x (hh x hx t ht).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) x (t : ℂ))
    have h3 := hc.unique h2
    rw [h3]
    simp [aS, H, add_comm]
  -- evaluation commutes with the integral
  have heval : ∀ x ∈ U, ∀ (c : P × F) (v : F),
      fderiv ℂ (fun y => ∫ t in (0 : ℝ)..1, ψ (y, (t : ℂ))) x c v =
        ∫ t in (0 : ℝ)..1, (fderiv ℂ ω (x.1, h t x.2) (c.1, h t c.2) (a x.2) (h t v) +
          ω (x.1, h t x.2) (a c.2) (h t v)) := by
    intro x hx c v
    rw [(hasFDerivAt_intervalIntegral hU hh hx).fderiv]
    have hF : ContinuousOn (fun t : ℝ =>
        (fderiv ℂ ψ (x, (t : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × F) ℂ)) (Icc 0 1) :=
      continuousOn_of_forall_continuousAt fun t ht =>
        ((hh x hx t ht).fderiv.continuousAt.comp_of_eq (f := fun s : ℝ => (x, (s : ℂ)))
          (by fun_prop) rfl).clm_comp continuousAt_const
    rw [ContinuousLinearMap.intervalIntegral_apply
        (hF.intervalIntegrable_of_Icc zero_le_one) c,
      ContinuousLinearMap.intervalIntegral_apply
        ((hF.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one) v]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact hpart x hx t ht c v
  refine ⟨fun x hx hx0 hω0 => ?_, fun x hx u v => ?_⟩
  · have hfix : ∀ t : ℝ, h (t : ℂ) x.2 = x.2 := fun t => by simp [h, contraction, hx0]
    ext c v <;> simp [heval x hx, hfix, hx0, hω0]
  rw [heval x hx, heval x hx]
  -- the antisymmetrised integrand is a derivative in `t`
  let φ : ℝ → ℂ := fun t => ω (x.1, h t x.2) (h t u) (h t v)
  have hphi : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (fderiv ℂ ω (x.1, h t x.2) (0, h t u) (a x.2) (h t v) + ω (x.1, h t x.2) (a u) (h t v) -
        (fderiv ℂ ω (x.1, h t x.2) (0, h t v) (a x.2) (h t u) +
          ω (x.1, h t x.2) (a v) (h t u))) t := by
    intro t ht
    have hw : ∀ w : F, HasDerivAt (fun s : ℂ => h s w) (a w) (t : ℂ) := fun w => by
      have h1 : HasDerivAt (fun s : ℂ => w + (s - 1) • a w) (a w) (t : ℂ) := by
        simpa using (((hasDerivAt_id (t : ℂ)).sub_const 1).smul_const (a w)).const_add w
      simpa [h, contraction] using h1
    have hωt : DifferentiableAt ℂ ω (x.1, h t x.2) := (hω _ (hstar x hx t ht)).differentiableAt
    have h1 : HasDerivAt (fun s : ℂ => ω (x.1, h s x.2))
        (fderiv ℂ ω (x.1, h t x.2) (0, a x.2)) (t : ℂ) :=
      hωt.hasFDerivAt.comp_hasDerivAt (t : ℂ)
        (((hasDerivAt_const (t : ℂ) x.1).prodMk (hw x.2) :
          HasDerivAt (fun s : ℂ => (x.1, h s x.2)) (0, a x.2) (t : ℂ)))
    have h2 := ((h1.clm_apply (hw u)).clm_apply (hw v)).comp_ofReal
    refine h2.congr_deriv ?_
    have hsw : ∀ (b : P × F) (c d : F), fderiv ℂ ω (x.1, h t x.2) b c d =
        -fderiv ℂ ω (x.1, h t x.2) b d c := by
      intro b c d
      have hev : (fun y => ω y c d) =ᶠ[𝓝 (x.1, h t x.2)] fun y => -ω y d c :=
        Filter.eventually_of_mem (hU.mem_nhds (hstar x hx t ht)) fun y hy => hskew y hy c d
      have e1 := ((hωt.hasFDerivAt.clm_apply (hasFDerivAt_const c (x.1, h t x.2))).clm_apply
        (hasFDerivAt_const d (x.1, h t x.2)))
      have e2 := ((hωt.hasFDerivAt.clm_apply (hasFDerivAt_const d (x.1, h t x.2))).clm_apply
        (hasFDerivAt_const c (x.1, h t x.2))).neg
      have e := congrArg (fun L : (P × F) →L[ℂ] ℂ => L b)
        (e1.unique (e2.congr_of_eventuallyEq hev))
      simpa using e
    simp only [_root_.add_apply]
    linear_combination hclosed (x.1, h t x.2) (hstar x hx t ht) (a x.2) (h t u) (h t v) -
      hsw (0, h t u) (a x.2) (h t v) +
      hskew (x.1, h t x.2) (hstar x hx t ht) (h t u) (a v)
  have hint : ∀ u v : F, ContinuousOn (fun t : ℝ =>
      fderiv ℂ ω (x.1, h t x.2) (0, h t u) (a x.2) (h t v) +
        ω (x.1, h t x.2) (a u) (h t v)) (Icc 0 1) := by
    intro u v
    refine continuousOn_of_forall_continuousAt fun t ht => ?_
    have hz' : ∀ w : F, ContinuousAt (fun s : ℝ => h (s : ℂ) w) t := fun w => by
      simp only [h, contraction, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply]
      fun_prop
    have hx' : ContinuousAt (fun s : ℝ => (x.1, h (s : ℂ) x.2)) t :=
      continuousAt_const.prodMk (hz' x.2)
    have hωc : ContinuousAt (fun s : ℝ => ω (x.1, h (s : ℂ) x.2)) t :=
      (hω _ (hstar x hx t ht)).continuousAt.comp_of_eq hx' rfl
    have hdc : ContinuousAt (fun s : ℝ => fderiv ℂ ω (x.1, h (s : ℂ) x.2)) t :=
      (hω _ (hstar x hx t ht)).fderiv.continuousAt.comp_of_eq hx' rfl
    exact (((hdc.clm_apply (continuousAt_const.prodMk (hz' u))).clm_apply
      continuousAt_const).clm_apply (hz' v)).add
        ((hωc.clm_apply continuousAt_const).clm_apply (hz' v))
  rw [← intervalIntegral.integral_sub
      ((hint u v).intervalIntegrable_of_Icc zero_le_one)
      ((hint v u).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hphi t (by rwa [uIcc_of_le zero_le_one] at ht))
      (((hint u v).sub (hint v u)).intervalIntegrable_of_Icc zero_le_one)]
  have hzero : ∀ w, a (h 0 w) = 0 := fun w => by simp [h, contraction, ha]
  have hmem : (x.1, h 0 x.2) ∈ U := by simpa [h] using hstar x hx 0 (left_mem_Icc.2 zero_le_one)
  have hφ0 : φ 0 = 0 := by
    simpa [φ] using hker _ hmem (hzero x.2) (h 0 u) (h 0 v) (hzero u) (hzero v)
  rw [hφ0, sub_zero]
  simp [φ, h, contraction]

end FarTopology.SkeinFloer
