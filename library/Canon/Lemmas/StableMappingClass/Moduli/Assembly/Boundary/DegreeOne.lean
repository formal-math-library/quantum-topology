/-
Functions of degree one on compact Riemann surfaces.
-/
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SimplePole
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Functions of degree one

A function on a connected compact surface with one simple pole and no other takes every value
once, so with the value `∞` at the pole it is a biholomorphism onto the sphere.

## Main results

* `exists_biholomorph_sphere`.
-/

namespace StableMappingClass.Moduli

open Set Filter Metric RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Topology Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **A function with one simple pole is a biholomorphism onto the sphere.** -/
theorem exists_biholomorph_sphere [PreconnectedSpace X] {f : X → ℂ} {p : X}
    (hf : RiemannSurface.MeromorphicOn f univ) (hfd : ∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hp : RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) :
    ∃ e : Biholomorph X (OnePoint ℂ), e.toEquiv p = OnePoint.infty ∧
      ∀ x ≠ p, e.toEquiv x = (f x : OnePoint ℂ) := by
  classical
  set F : X → OnePoint ℂ := fun x => if x = p then OnePoint.infty else (f x : OnePoint ℂ) with hF
  have hex := existsUnique_eq_of_order_eq_neg_one hf hfd hp
  have hbij : Function.Bijective F := by
    refine ⟨fun x y hxy => ?_, fun q => ?_⟩
    · by_cases hx : x = p <;> by_cases hy : y = p
      · rw [hx, hy]
      · simp [hF, hx, hy] at hxy
      · simp [hF, hx, hy] at hxy
      · simp only [hF, if_neg hx, if_neg hy, OnePoint.coe_eq_coe] at hxy
        exact (hex (f y)).unique ⟨hx, hxy⟩ ⟨hy, rfl⟩
    · induction q using OnePoint.rec with
      | infty => exact ⟨p, if_pos rfl⟩
      | coe v =>
        obtain ⟨x, ⟨hx, hxv⟩, -⟩ := hex v
        exact ⟨x, by simp [hF, hx, hxv]⟩
  have hFd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := fun x => by
    by_cases hx : x = p
    · subst hx
      set φ := chartAt ℂ x
      set g : ℂ → ℂ := fun w => chartInfty (F (φ.symm w)) with hg
      have hcob : Tendsto (f ∘ φ.symm) (𝓝[≠] φ x) (Bornology.cobounded ℂ) :=
        tendsto_cobounded_of_meromorphicOrderAt_neg (by
          rw [show meromorphicOrderAt (f ∘ φ.symm) (φ x) = _ from hp]
          exact WithTop.coe_lt_coe.2 (by norm_num))
      have hev : ∀ᶠ w in 𝓝[≠] φ x, f (φ.symm w) ≠ 0 ∧ φ.symm w ≠ x ∧ w ∈ φ.target := by
        refine (hcob.eventually (Bornology.isBounded_singleton (x := (0 : ℂ))).compl).and
          (Eventually.and ?_ (mem_nhdsWithin_of_mem_nhds
            (φ.open_target.mem_nhds (mem_chart_target ℂ x))))
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (φ.open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt h
        exact hw (mem_singleton_iff.2 ((φ.right_inv hwt).symm.trans (congrArg φ h)))
      have hgeq : ∀ᶠ w in 𝓝[≠] φ x, g w = (f (φ.symm w))⁻¹ := hev.mono fun w hw => by
        simp [g, hF, if_neg hw.2.1, chartInfty_apply, sphereInv_coe_of_ne hw.1]
      have hg0 : g (φ x) = 0 := by
        simp [g, hF, φ, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), chartInfty_apply]
      have hgc : ContinuousAt g (φ x) := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg0]
        exact (tendsto_inv₀_cobounded.comp hcob).congr' (hgeq.mono fun w hw => hw.symm)
      have hga : AnalyticAt ℂ g (φ x) := by
        refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hgc
        filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 hgeq, hev] with w hw hw'
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hw
        refine DifferentiableAt.inv ?_ hw'.1
        exact (analyticAt_comp_symm ⟨φ, chart_mem_atlas ℂ x⟩ hw'.2.2
          (eventually_of_mem (isOpen_ne.mem_nhds hw'.2.1) hfd)).differentiableAt
      refine (((mdifferentiableAt_atlas_symm chartInfty_mem_atlas
        (show g (φ x) ∈ chartInfty.target by simp [chartInfty_target])).comp (φ x)
        (mdifferentiableAt_iff_differentiableAt.2 hga.differentiableAt)).comp x
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) (mem_chart_source ℂ x))
        ).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ x),
        (φ.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
          (eventually_nhdsWithin_iff.1 hev)] with y hy hy'
      have hFy : F y ∈ chartInfty.source := by
        by_cases hyx : y = x
        · simp [hF, hyx, chartInfty_source]
        · have h0 := (hy' fun h => hyx (φ.injOn hy (mem_chart_source ℂ x) h)).1
          rw [φ.left_inv hy] at h0
          simp [hF, hyx, chartInfty_source, sphereInv_coe_of_ne h0]
      simp [g, φ.left_inv hy, chartInfty.left_inv hFy]
    · refine ((mdifferentiableAt_atlas_symm chartZero_mem_atlas
        (show f x ∈ chartZero.target by simp [chartZero_target])).comp x (hfd x hx)
        ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      simp [hF, hy]
  let E : X ≃ OnePoint ℂ := Equiv.ofBijective F hbij
  have hEc : Continuous E.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := E) hFd.continuous).symm.continuous
  refine ⟨⟨E, hFd, fun y => ?_⟩, if_pos rfl, fun x hx => if_neg hx⟩
  exact (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ isOpen_univ
    hFd.mdifferentiableOn (bijOn_univ.2 hbij)
    ⟨fun a _ => E.symm_apply_apply a, fun b _ => E.apply_symm_apply b⟩
    hEc.continuousOn y trivial).mdifferentiableAt univ_mem

end

end StableMappingClass.Moduli
