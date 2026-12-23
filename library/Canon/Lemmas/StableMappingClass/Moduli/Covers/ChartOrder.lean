/-
Orders of functions on a Riemann surface read in a chart about a nearby point.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Orders in a chart

Near a point `x` of a Riemann surface the order of a function at `y` and whether it is holomorphic
at `y` are read in the chart at `x`, the order in any chart of the maximal atlas about `y`; a
holomorphic function is of local degree one at `y` exactly when its derivative in that chart is not
zero there, and of degree at most two when one of the first two derivatives is not zero.  A
meromorphic function has a representative that is holomorphic where its order is not negative and
zero at its poles.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
variable {x y : X} {f : X → ℂ}

/-- A function holomorphic near a point of a chart is analytic in the chart. -/
theorem analyticAt_chart (hy : y ∈ (chartAt ℂ x).source)
    (hf : ∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) := by
  set φ := chartAt ℂ x
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hsymm : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rwa [ContinuousAt, φ.left_inv hy] at this
  filter_upwards [hsymm.eventually hf, φ.open_target.mem_nhds (φ.map_source hy)] with w hw hwt
  exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w hw
    (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).mdifferentiableOn
      (n := ω) (by simp) w hwt).mdifferentiableAt (φ.open_target.mem_nhds hwt)))

/-- The order of a function in any chart about the point. -/
theorem order_eq_meromorphicOrderAt_of_mem_atlas (f : X → ℂ) {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hy : y ∈ φ.source) :
    RiemannSurface.order f y = meromorphicOrderAt (f ∘ φ.symm) (φ y) := by
  set χ := chartAt ℂ y
  have hyc : y ∈ χ.source := mem_chart_source ℂ y
  have hφd : ∀ᶠ v in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ v :=
    eventually_of_mem (φ.open_source.mem_nhds hy) fun v hv =>
      (contMDiffAt_of_mem_maximalAtlas (n := ω) hφ hv).mdifferentiableAt (by simp)
  have hτ : AnalyticAt ℂ (φ ∘ χ.symm) (χ y) := analyticAt_chart hyc hφd
  have hτ' : AnalyticAt ℂ (χ ∘ φ.symm) (φ y) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hy), (φ.tendsto_symm hy).eventually
      (χ.open_source.mem_nhds hyc)] with v hv hvs
    exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) v
      ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas y)
        hvs).mdifferentiableAt (by simp))
      (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (n := ω) (by simp) v
        hv).mdifferentiableAt (φ.open_target.mem_nhds hv)))
  have hpt : (φ ∘ χ.symm) (χ y) = φ y := by simp [χ.left_inv hyc]
  have hnear : ∀ᶠ v in 𝓝 (χ y), χ.symm v ∈ φ.source ∧ v ∈ χ.target :=
    ((χ.tendsto_symm hyc).eventually (φ.open_source.mem_nhds hy)).and
      (χ.open_target.mem_nhds (χ.map_source hyc))
  have hderiv : deriv (φ ∘ χ.symm) (χ y) ≠ 0 := by
    have hev : (χ ∘ φ.symm) ∘ (φ ∘ χ.symm) =ᶠ[𝓝 (χ y)] id := hnear.mono fun v hv => by
      simp [φ.left_inv hv.1, χ.right_inv hv.2]
    have h1 : deriv ((χ ∘ φ.symm) ∘ (φ ∘ χ.symm)) (χ y) = 1 := by rw [hev.deriv_eq, deriv_id]
    rw [deriv_comp _ (by rw [hpt]; exact hτ'.differentiableAt) hτ.differentiableAt] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have heq : f ∘ χ.symm =ᶠ[𝓝 (χ y)] (f ∘ φ.symm) ∘ (φ ∘ χ.symm) := hnear.mono fun v hv => by
    simp [φ.left_inv hv.1]
  change meromorphicOrderAt (f ∘ χ.symm) (χ y) = _
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_comp_of_deriv_ne_zero hτ hderiv, hpt]

/-- The order at a point of a chart, read in the chart. -/
theorem order_eq_meromorphicOrderAt (f : X → ℂ) (hy : y ∈ (chartAt ℂ x).source) :
    RiemannSurface.order f y = meromorphicOrderAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) :=
  order_eq_meromorphicOrderAt_of_mem_atlas f (IsManifold.chart_mem_maximalAtlas x) hy

/-- A holomorphic function unramified at a point has non-zero derivative in any chart there. -/
theorem deriv_comp_symm_ne_zero {φ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hy : y ∈ φ.source)
    (ha : AnalyticAt ℂ (f ∘ φ.symm) (φ y))
    (h1 : RiemannSurface.order (fun v => f v - f y) y = ((1 : ℤ) : WithTop ℤ)) :
    deriv (f ∘ φ.symm) (φ y) ≠ 0 := by
  have hb : AnalyticAt ℂ (fun w => (f ∘ φ.symm) w - (f ∘ φ.symm) (φ y)) (φ y) :=
    ha.sub analyticAt_const
  rw [order_eq_meromorphicOrderAt_of_mem_atlas _ hφ hy,
    show ((fun v => f v - f y) ∘ φ.symm) =
      fun w => (f ∘ φ.symm) w - (f ∘ φ.symm) (φ y) by
        funext w; simp [φ.left_inv hy],
    hb.meromorphicOrderAt_eq,
    ← ha.analyticOrderAt_deriv_add_one] at h1
  generalize hk : analyticOrderAt (deriv (f ∘ φ.symm)) (φ y) = k at h1
  cases k with
  | top => simp at h1
  | coe k =>
    have : k = 0 := by
      rw [show ((k : ℕ∞) + 1 : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) by push_cast; rfl] at h1
      simp only [ENat.map_natCast] at h1
      have : ((k + 1 : ℕ) : ℤ) = 1 := by exact_mod_cast h1
      omega
    subst this
    exact ha.deriv.analyticOrderAt_eq_zero.1 hk

/-- The order of the increment of a holomorphic function, read in the chart. -/
theorem order_sub_eq_analyticOrderAt (hy : y ∈ (chartAt ℂ x).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)) :
    RiemannSurface.order (fun z => f z - f y) y =
      (analyticOrderAt (fun w => (f ∘ (chartAt ℂ x).symm) w -
        (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)) (chartAt ℂ x y)).map Nat.cast := by
  have ha : AnalyticAt ℂ (fun w => (f ∘ (chartAt ℂ x).symm) w -
      (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)) (chartAt ℂ x y) := hf.sub analyticAt_const
  rw [order_eq_meromorphicOrderAt _ hy, ← ha.meromorphicOrderAt_eq]
  simp only [Function.comp_def, (chartAt ℂ x).left_inv hy]

/-- A holomorphic function is unramified where its derivative in a chart is not zero. -/
theorem order_sub_eq_one (hy : y ∈ (chartAt ℂ x).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y))
    (h : deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) ≠ 0) :
    RiemannSurface.order (fun z => f z - f y) y = ((1 : ℤ) : WithTop ℤ) := by
  rw [order_sub_eq_analyticOrderAt hy hf, hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero h]
  rfl

/-- A holomorphic function is at most simply ramified where one of its first two derivatives in a
chart is not zero. -/
theorem order_sub_le_two (hy : y ∈ (chartAt ℂ x).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y))
    (h : ¬(deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) = 0 ∧
      deriv (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x y) = 0)) :
    RiemannSurface.order (fun z => f z - f y) y ≤ ((2 : ℤ) : WithTop ℤ) := by
  set F := f ∘ (chartAt ℂ x).symm
  set w := chartAt ℂ x y
  rw [order_sub_eq_analyticOrderAt hy hf]
  have hd : ∀ i, i ≠ 0 → iteratedDeriv i (fun z => F z - F w) = iteratedDeriv i F := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp only [iteratedDeriv_succ']
    congr 1
    funext z
    exact deriv_sub_const _
  have h3 : ¬((3 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => F z - F w) w := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (show AnalyticAt ℂ (fun z => F z - F w) w from hf.sub analyticAt_const)]
    intro h'
    refine h ⟨?_, ?_⟩
    · have := h' 1 (by norm_num)
      rwa [hd 1 one_ne_zero, iteratedDeriv_one] at this
    · have := h' 2 (by norm_num)
      rwa [hd 2 (by norm_num), iteratedDeriv_succ, iteratedDeriv_one] at this
  generalize analyticOrderAt (fun z => F z - F w) w = r at h3
  cases r with
  | top => exact absurd le_top h3
  | coe r =>
    have hr : r ≤ 2 := by
      by_contra hr
      exact h3 (by exact_mod_cast (Nat.succ_le_of_lt (not_le.1 hr) : 3 ≤ r))
    simp only [ENat.map_natCast]
    exact_mod_cast hr

/-- A meromorphic function has a representative, of the same orders, that is holomorphic where
the order is not negative and zero at the poles. -/
theorem exists_holomorphic_representative (hf : RiemannSurface.MeromorphicOn f univ) :
    ∃ g : X → ℂ, (∀ z, RiemannSurface.order g z = RiemannSurface.order f z) ∧
      (∀ z, RiemannSurface.MeromorphicAt g z) ∧
      (∀ z, 0 ≤ RiemannSurface.order f z → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) ∧
      ∀ z, RiemannSurface.order f z < 0 → g z = 0 := by
  classical
  set g : X → ℂ := fun z =>
    if 0 ≤ RiemannSurface.order f z then
      limUnder (𝓝[≠] (chartAt ℂ z z)) (f ∘ (chartAt ℂ z).symm) else 0 with hg
  -- next to every point the function is holomorphic and equal to the representative
  have hnext : ∀ z, ∀ᶠ w in 𝓝[≠] (chartAt ℂ z z),
      (g ∘ (chartAt ℂ z).symm) w = (f ∘ (chartAt ℂ z).symm) w := by
    intro z
    filter_upwards [(hf z trivial).eventually_analyticAt, mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ z).open_target.mem_nhds ((chartAt ℂ z).map_source (mem_chart_source ℂ z)))]
      with w hw hwt
    set u := (chartAt ℂ z).symm w with hu
    have hus : u ∈ (chartAt ℂ z).source := (chartAt ℂ z).map_target hwt
    have huw : chartAt ℂ z u = w := (chartAt ℂ z).right_inv hwt
    have ho : 0 ≤ RiemannSurface.order f u := by
      rw [order_eq_meromorphicOrderAt f hus, huw]
      exact hw.meromorphicOrderAt_nonneg
    have hcont : ContinuousAt f u := by
      have h := hw.continuousAt
      rw [← huw] at h
      have := h.comp ((chartAt ℂ z).continuousAt hus)
      refine this.congr ?_
      filter_upwards [(chartAt ℂ z).open_source.mem_nhds hus] with v hv
      simp [(chartAt ℂ z).left_inv hv]
    change g u = f u
    rw [hg]
    simp only [ho, if_true]
    refine Tendsto.limUnder_eq ?_
    have hs := (chartAt ℂ u).continuousAt_symm ((chartAt ℂ u).map_source (mem_chart_source ℂ u))
    rw [ContinuousAt, (chartAt ℂ u).left_inv (mem_chart_source ℂ u)] at hs
    exact (hcont.tendsto.comp hs).mono_left nhdsWithin_le_nhds
  have hord : ∀ z, RiemannSurface.order g z = RiemannSurface.order f z := fun z =>
    meromorphicOrderAt_congr (hnext z)
  have hmer : ∀ z, RiemannSurface.MeromorphicAt g z := fun z =>
    (hf z trivial).congr ((hnext z).mono fun w hw => hw.symm)
  have hz0 : ∀ z, 0 ≤ RiemannSurface.order f z →
      AnalyticAt ℂ (g ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
    intro z hz
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf z trivial) hz
    refine (hmer z).analyticAt (continuousAt_iff_punctured_nhds.2 ?_)
    have : g z = c := by
      simp only [hg, hz, if_true]
      exact hc.limUnder_eq
    rw [Function.comp_apply, (chartAt ℂ z).left_inv (mem_chart_source ℂ z), this]
    exact hc.congr' ((hnext z).mono fun w hw => hw.symm)
  refine ⟨g, hord, hmer, fun z hz => ?_, fun z hz => by simp [hg, not_le.2 hz]⟩
  have hzc := mem_chart_source ℂ z
  have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((g ∘ (chartAt ℂ z).symm) ∘ chartAt ℂ z) z :=
    (mdifferentiableAt_iff_differentiableAt.2 (hz0 z hz).differentiableAt).comp z
      ((contMDiffAt_of_mem_maximalAtlas (n := ω) (IsManifold.chart_mem_maximalAtlas z) hzc
        ).mdifferentiableAt (by simp))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ z).open_source.mem_nhds hzc] with w hw
  simp [(chartAt ℂ z).left_inv hw]

end StableMappingClass.Moduli
