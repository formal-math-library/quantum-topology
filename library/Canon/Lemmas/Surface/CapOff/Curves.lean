/-
Curves moved into a capped surface.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.Surface.CapOff.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Curves in a capped surface

A holomorphic map with a holomorphic inverse multiplies the velocity of a smooth curve by a
non-zero complex number that depends only on the point.  So a capped surface keeps smoothly
embedded circles and their transverse crossings.

## Main results

* `Surface.CapOff.IsCapOff.velocity_comp`, `Surface.CapOff.IsCapOff.transverse_comp`
* `Surface.CapOff.IsCapOff.isSmoothEmbedding_comp`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate

namespace Surface.CapOff

variable {S Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {K : Set S}
  {ι : OpenPartialHomeomorph S Y}

/-- The derivative of `f` at `p`, read in the charts at `p` and at `f p`. -/
def chartFactor (f : S → Y) (p : S) : ℂ :=
  deriv (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)

omit [RiemannSurface S] [RiemannSurface Y] in
theorem hasDerivAt_chartFactor {f : S → Y} {p : S} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    HasDerivAt (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartFactor f p) (chartAt ℂ p p) := by
  obtain ⟨-, hd⟩ := (mdifferentiableAt_iff _ _).1 hf
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, mfld_simps] at hd
  exact DifferentiableAt.hasDerivAt (differentiableWithinAt_univ.1 hd)

omit [RiemannSurface S] [RiemannSurface Y] in
theorem IsCapOff.chartFactor_ne_zero (hι : IsCapOff K ι) {p : S} (hp : p ∈ ι.source) :
    chartFactor ι p ≠ 0 := by
  have h1 := hasDerivAt_chartFactor
    ((hι.mdifferentiableOn p hp).mdifferentiableAt (ι.open_source.mem_nhds hp))
  have h2 := hasDerivAt_chartFactor
    ((hι.mdifferentiableOn_symm (ι p) (ι.map_source hp)).mdifferentiableAt
      (ι.open_target.mem_nhds (ι.map_source hp)))
  rw [show ι.symm (ι p) = p from ι.left_inv hp] at h2
  set e := chartAt ℂ p
  set e' := chartAt ℂ (ι p)
  have hep : p ∈ e.source := mem_chart_source ℂ p
  have hep' : ι p ∈ e'.source := mem_chart_source ℂ _
  have h3 : HasDerivAt ((e ∘ ι.symm ∘ e'.symm) ∘ (e' ∘ ι ∘ e.symm))
      (chartFactor ι.symm (ι p) * chartFactor ι p) (e p) := by
    refine h2.comp_of_eq (e p) h1 ?_
    show e' (ι p) = e' (ι (e.symm (e p)))
    rw [e.left_inv hep]
  have hev : (e ∘ ι.symm ∘ e'.symm) ∘ (e' ∘ ι ∘ e.symm) =ᶠ[𝓝 (e p)] id := by
    have hc : ContinuousAt e.symm (e p) := e.continuousAt_symm (e.map_source hep)
    have hmem : ∀ᶠ u in 𝓝 (e p), e.symm u ∈ ι.source ∧ ι (e.symm u) ∈ e'.source := by
      refine hc.eventually (p := fun y => y ∈ ι.source ∧ ι y ∈ e'.source) ?_
      rw [e.left_inv hep]
      exact Filter.Eventually.and (ι.open_source.mem_nhds hp)
        ((ι.continuousAt hp).eventually (e'.open_source.mem_nhds hep'))
    filter_upwards [hmem, e.open_target.mem_nhds (e.map_source hep)] with u hu hu'
    show e (ι.symm (e'.symm (e' (ι (e.symm u))))) = u
    rw [e'.left_inv hu.2, ι.left_inv hu.1, e.right_inv hu']
  intro h0
  have h4 := (h3.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (e p))
  rw [h0, mul_zero] at h4
  exact zero_ne_one h4

omit [RiemannSurface Y] in
/-- The velocity of a curve in the open part is multiplied by the chart factor. -/
theorem IsCapOff.velocity_comp (hι : IsCapOff K ι) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {s : Circle} (hs : c s ∈ ι.source) :
    HeegaardFloer.velocity (ι ∘ c) s = chartFactor ι (c s) * HeegaardFloer.velocity c s := by
  set e := chartAt ℂ (c s)
  set r : ℝ → S := fun θ => c (s * Circle.exp θ)
  have hr0 : r 0 = c s := by simp [r]
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ r :=
    hc.comp (contMDiff_const.mul contMDiff_circleExp)
  have hrd : HasDerivAt (e ∘ r) (HeegaardFloer.velocity c s) 0 := by
    refine DifferentiableAt.hasDerivAt (f := e ∘ r) ?_
    have hmd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (e ∘ r) 0 := by
      refine ContMDiffAt.comp 0 ?_ (hr 0)
      rw [hr0]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source ℂ _))
    exact (contMDiffAt_iff_contDiffAt.1 hmd).differentiableAt (by simp)
  have h1 := hasDerivAt_chartFactor
    ((hι.mdifferentiableOn _ hs).mdifferentiableAt (ι.open_source.mem_nhds hs))
  have h1' : HasFDerivAt (chartAt ℂ (ι (c s)) ∘ ι ∘ e.symm)
      ((ContinuousLinearMap.toSpanSingleton ℂ (chartFactor ι (c s))).restrictScalars ℝ)
      ((e ∘ r) 0) := by
    rw [show (e ∘ r) 0 = e (c s) from congrArg e hr0]
    exact h1.hasFDerivAt.restrictScalars ℝ
  have h2 := h1'.comp_hasDerivAt 0 hrd
  refine (h2.congr_of_eventuallyEq ?_).deriv.trans (by simp [mul_comm])
  filter_upwards [hr.continuous.continuousAt.eventually_mem
    (e.open_source.mem_nhds (by rw [hr0]; exact mem_chart_source ℂ (c s)))] with θ hθ
  show chartAt ℂ (ι (c s)) (ι (r θ)) = chartAt ℂ (ι (c s)) (ι (e.symm (e (r θ))))
  rw [e.left_inv hθ]

omit [RiemannSurface Y] in
/-- Transverse crossings stay transverse. -/
theorem IsCapOff.transverse_comp (hι : IsCapOff K ι) {c c' : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') {s t : Circle}
    (hs : c s ∈ ι.source) (hst : c s = c' t)
    (h : (conj (HeegaardFloer.velocity c s) * HeegaardFloer.velocity c' t).im ≠ 0) :
    (conj (HeegaardFloer.velocity (ι ∘ c) s) * HeegaardFloer.velocity (ι ∘ c') t).im ≠ 0 := by
  rw [hι.velocity_comp hc hs, hι.velocity_comp hc' (hst ▸ hs), ← hst, map_mul, mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
  exact mul_ne_zero (fun h0 => hι.chartFactor_ne_zero hs (Complex.normSq_eq_zero.1 h0)) h

/-- The open part sits smoothly in the capped surface. -/
theorem IsCapOff.contMDiffOn (hι : IsCapOff K ι) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι ι.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι.symm ι.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn ι.open_source
      hι.mdifferentiableOn,
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn ι.open_target
      hι.mdifferentiableOn_symm⟩

/-- A smoothly embedded circle in the open part is one in the capped surface. -/
theorem IsCapOff.isSmoothEmbedding_comp (hι : IsCapOff K ι) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hsub : range c ⊆ ι.source) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ι ∘ c) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hι.contMDiffOn.1.comp_contMDiff h1 fun x => hsub (mem_range_self x),
      fun s t hst => h2 (ι.injOn (hsub (mem_range_self s)) (hsub (mem_range_self t)) hst),
      fun x => ?_⟩
  have hx : c x ∈ ι.source := hsub (mem_range_self x)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι (c x) :=
    (hι.contMDiffOn.1.contMDiffAt (ι.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [mfderiv_comp x hd (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι (c x)) ?_ (h3 x)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι.symm (ι (c x)) :=
    (hι.contMDiffOn.2.contMDiffAt (ι.open_target.mem_nhds (ι.map_source hx))).mdifferentiableAt
      (by simp)
  have hev : ι.symm ∘ ι =ᶠ[𝓝 (c x)] id := by
    filter_upwards [ι.open_source.mem_nhds hx] with q hq
    exact ι.left_inv hq
  have h := mfderiv_comp (c x) hd' hd
  rw [hev.mfderiv_eq, mfderiv_id] at h
  exact LeftInverse.injective (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι.symm (ι (c x))) fun v =>
    (congrArg (fun L => L v) h).symm

end Surface.CapOff
