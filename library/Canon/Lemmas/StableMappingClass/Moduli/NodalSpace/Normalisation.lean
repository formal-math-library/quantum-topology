/-
The normalisation of a complex curve with nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Axial
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The normalisation of a complex curve with nodes

The normalisation of a complex curve with nodes `S` is a Riemann surface `X` with a map onto `S`
which near every point of `X` is a holomorphic coordinate on an axis of the charts of `S`.  Its
points are the branches of `S`, so it is unique.

## Main definition

* `StableMappingClass.NodalSpace.IsNormalisation`.

## Main results

* `StableMappingClass.NodalSpace.isAxialAt_of_analyticAt`: an injective holomorphic map to a curve
  with nodes is a coordinate on an axis.
* `StableMappingClass.NodalSpace.isNormalisation_of_finite`: a holomorphic map that is injective
  apart from finitely many points is the normalisation of its image.
* `StableMappingClass.NodalSpace.IsNormalisation.exists_biholomorph`: the normalisation is unique.
* `StableMappingClass.NodalSpace.IsNormalisation.structomorph_comp`: isomorphic curves have the same
  normalisation.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

variable {X S : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace S]

/-- **An injective holomorphic map to a curve with nodes is a coordinate on an axis.** -/
theorem isAxialAt_of_analyticAt {ν : X → S} {c : OpenPartialHomeomorph S Node} {x : X}
    (h : AnalyticAt ℂ (fun z => (c (ν ((chartAt ℂ x).symm z)) : ℂ × ℂ)) (chartAt ℂ x x))
    {U : Set X} (hU : U ∈ 𝓝 x) (hinj : InjOn (fun y => c (ν y)) U) : ∃ i, IsAxialAt ν c i x := by
  let φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have hu : ∀ i, AnalyticAt ℂ (fun z => coord i (c (ν (φ.symm z)))) (φ x) := by
    rintro (_ | _)
    exacts [analyticAt_fst.comp h, analyticAt_snd.comp h]
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ z in 𝓝 (φ x), coord (!i) (c (ν (φ.symm z))) = 0 := by
    by_contra hne
    have h1 := fun i => (hu (!i)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h => hne ⟨i, h⟩
    obtain ⟨z, hz0, hz1⟩ := ((h1 true).and (h1 false)).exists
    exact hz1 (coord_not_eq_zero hz0)
  have hφ : Tendsto φ (𝓝 x) (𝓝 (φ x)) := φ.continuousAt hx
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ φ.source ∧
      AnalyticAt ℂ (fun z => coord i (c (ν (φ.symm z)))) (φ y) ∧ coord (!i) (c (ν y)) = 0 := by
    filter_upwards [hU, φ.open_source.mem_nhds hx, hφ.eventually (hu i).eventually_analyticAt,
      hφ.eventually hi] with y h1 h2 h3 h4
    rw [φ.left_inv h2] at h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hev
  have hax : ∀ y ∈ V, c (ν y) = axis i (coord i (c (ν y))) := fun y hy =>
    (axis_coord (hV y hy).2.2.2).symm
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => coord i (c (ν y))) V := fun y hy => by
    have h1 := (hV y hy).2.2.1.differentiableAt.mdifferentiableAt.comp y
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (hV y hy).2.1)
    refine (h1.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [φ.open_source.mem_nhds (hV y hy).2.1] with z hz
    rw [comp_apply, φ.left_inv hz]
  obtain ⟨e, he, hes, -, hval⟩ := Moduli.Necks.exists_chart_of_injOn hVo hd
    (fun y hy z hz hyz => hinj (hV y hy).1 (hV z hz).1 (by
      simp only at hyz ⊢
      rw [hax y hy, hax z hz, hyz])) ⟨x, hxV⟩
  exact ⟨i, e, he, hes ▸ hxV, by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    rw [hval, ← hax y hy]⟩

variable [ChartedSpace Node S]

/-- The Riemann surface `X` is the **normalisation** of the complex curve with nodes `S`, by the
map `ν`: this map is closed and surjective, near every point it is a holomorphic coordinate on an
axis of each chart, and different points of `X` give different branches of `S`. -/
structure IsNormalisation (ν : X → S) : Prop where
  continuous : Continuous ν
  isClosedMap : IsClosedMap ν
  surjective : Surjective ν
  isAxialAt : ∀ c ∈ atlas Node S, ∀ x, ν x ∈ c.source → ∃ i, IsAxialAt ν c i x
  injective : Injective fun x => map ν (𝓝 x)

/-- **A holomorphic map onto a curve with nodes is its normalisation** if it is injective apart from
finitely many points. -/
theorem isNormalisation_of_finite [T2Space S] {ν : X → S} (hν : Continuous ν) (hc : IsClosedMap ν)
    (hs : Surjective ν) (ha : ∀ c ∈ atlas Node S, ∀ x, ν x ∈ c.source →
      AnalyticAt ℂ (fun z => (c (ν ((chartAt ℂ x).symm z)) : ℂ × ℂ)) (chartAt ℂ x x))
    {E : Set X} (hE : E.Finite) (h : ∀ x y, ν x = ν y → x ≠ y → x ∈ E) : IsNormalisation ν := by
  have hEx : ∀ x, (E \ {x})ᶜ ∈ 𝓝 x := fun x =>
    (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hEy : ∀ {x y}, y ∈ E → y ∈ (E \ {x})ᶜ → y = x := fun hy h => by
    by_contra hne
    exact h ⟨hy, hne⟩
  refine ⟨hν, hc, hs, fun c hc x hx => isAxialAt_of_analyticAt (ha c hc x hx)
    (inter_mem (hν.continuousAt (c.open_source.mem_nhds hx)) (hEx x)) fun y hy z hz hyz => ?_,
    fun x y hxy => ?_⟩
  · by_contra hne
    have hyz := c.injOn hy.1 hz.1 hyz
    exact hne ((hEy (h y z hyz hne) hy.2).trans (hEy (h z y hyz.symm (Ne.symm hne)) hz.2).symm)
  · by_contra hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    have h1 : ν '' U ∈ map ν (𝓝 x) := image_mem_map (hU.mem_nhds hxU)
    rw [show map ν (𝓝 x) = map ν (𝓝 y) from hxy, mem_map] at h1
    have h2 : (𝓝[≠] y).NeBot := by
      rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
      intro h2
      have h3 := (chartAt ℂ y).isOpen_image_of_subset_source h2
        (singleton_subset_iff.2 (mem_chart_source ℂ y))
      rw [image_singleton] at h3
      exact not_isOpen_singleton _ h3
    obtain ⟨w, ⟨⟨⟨v, hv, hvw⟩, hwV⟩, hwE⟩, hwy⟩ := h2.nonempty_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (inter_mem (inter_mem h1 (hV.mem_nhds hyV)) (hEx y)))
        self_mem_nhdsWithin)
    refine hwy (hEy (h w v hvw.symm ?_) hwE)
    rintro rfl
    exact disjoint_left.1 hUV hv hwV

namespace IsNormalisation

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X']
  {ν : X → S} {ν' : X' → S}

omit [RiemannSurface X] [RiemannSurface X'] in
/-- A normalisation is locally the same as another one. -/
theorem exists_local (hν : IsNormalisation ν) (hν' : IsNormalisation ν') (x : X) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∃ φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X',
      x ∈ φ.source ∧ φ x ∈ φ'.target ∧ ∀ᶠ y in 𝓝 x, ν' (φ'.symm (φ y)) = ν y ∧
        map ν' (𝓝 (φ'.symm (φ y))) = map ν (𝓝 y) := by
  let c := chartAt Node (ν x)
  have hc : c ∈ atlas Node S := chart_mem_atlas Node _
  have hx : ν x ∈ c.source := mem_chart_source Node _
  obtain ⟨i, hi⟩ := hν.isAxialAt c hc x hx
  obtain ⟨φ, hφ, hxφ, hφx, hφν, hφs⟩ := hi.eventually_symm hν.continuous.continuousAt hx
  obtain ⟨x', hx', hi'⟩ := exists_isAxialAt hν'.isClosedMap hν'.surjective (hν'.isAxialAt c hc) hx
    (i := i) (by rw [hφν.self_of_nhds, coord_not_axis])
  obtain ⟨φ', hφ', hxφ', hφx', -, hφs'⟩ :=
    hi'.eventually_symm hν'.continuous.continuousAt (hx' ▸ hx)
  have he : φ' x' = φ x := by rw [hφx', hφx, hx']
  have ht : φ x ∈ φ'.target := he ▸ φ'.map_source hxφ'
  refine ⟨φ, hφ, φ', hφ', hxφ, ht, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, ν' (φ'.symm (φ y)) = ν y := by
    rw [he] at hφs'
    filter_upwards [φ.open_source.mem_nhds hxφ, (φ.continuousAt hxφ).eventually hφs,
      (φ.continuousAt hxφ).eventually hφs'] with y hy h2 h3
    rw [← h3, h2, φ.left_inv hy]
  filter_upwards [h1, h1.eventually_nhds, φ.open_source.mem_nhds hxφ,
    (φ.continuousAt hxφ).eventually (φ'.open_target.mem_nhds ht)] with y h2 h3 h4 h5
  refine ⟨h2, ?_⟩
  rw [← φ'.symm.map_nhds_eq h5, ← φ.map_nhds_eq h4, map_map, map_map]
  exact map_congr h3

omit [RiemannSurface X] [RiemannSurface X'] in
/-- The points of two normalisations with the same branch correspond holomorphically. -/
theorem exists_mdifferentiable (hν : IsNormalisation ν) (hν' : IsNormalisation ν') :
    ∃ e : X → X', MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧
      ∀ x, ν' (e x) = ν x ∧ map ν' (𝓝 (e x)) = map ν (𝓝 x) := by
  have hex : ∀ x, ∃ x', ν' x' = ν x ∧ map ν' (𝓝 x') = map ν (𝓝 x) := fun x => by
    obtain ⟨φ, -, φ', -, -, -, h⟩ := hν.exists_local hν' x
    exact ⟨_, h.self_of_nhds⟩
  choose e he using hex
  refine ⟨e, fun x => ?_, he⟩
  obtain ⟨φ, hφ, φ', hφ', hx, ht, h⟩ := hν.exists_local hν' x
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => φ'.symm (φ y)) x :=
    ((contMDiffAt_symm_of_mem_maximalAtlas hφ' ht).comp x
      (contMDiffAt_of_mem_maximalAtlas hφ hx)).mdifferentiableAt (by simp)
  exact h1.congr_of_eventuallyEq (h.mono fun y hy => hν'.injective ((he y).2.trans hy.2.symm))

/-- **The normalisation is unique.** -/
theorem exists_biholomorph (hν : IsNormalisation ν) (hν' : IsNormalisation ν') :
    ∃ e : RiemannSurface.Biholomorph X X', ∀ x, ν' (e.toEquiv x) = ν x := by
  obtain ⟨e, he, h⟩ := hν.exists_mdifferentiable hν'
  obtain ⟨e', he', h'⟩ := hν'.exists_mdifferentiable hν
  exact ⟨⟨⟨e, e', fun x => hν.injective ((h' _).2.trans (h x).2),
    fun x => hν'.injective ((h _).2.trans (h' x).2)⟩, he, he'⟩, fun x => (h x).1⟩

/-- **Isomorphic curves with nodes have the same normalisation.** -/
theorem structomorph_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace Node S']
    (hν : IsNormalisation ν) (f : Structomorph nodeGroupoid S S') :
    IsNormalisation fun x => f.toHomeomorph (ν x) where
  continuous := f.toHomeomorph.continuous.comp hν.continuous
  isClosedMap := f.toHomeomorph.isClosedMap.comp hν.isClosedMap
  surjective := f.toHomeomorph.surjective.comp hν.surjective
  injective := fun x y h => hν.injective (map_injective f.toHomeomorph.injective h)
  isAxialAt := fun c' hc' x hx => by
    let c := chartAt Node (ν x)
    let φ := chartAt ℂ x
    have hxc : ν x ∈ c.source := mem_chart_source Node _
    have hxφ : x ∈ φ.source := mem_chart_source ℂ x
    obtain ⟨i, ψ, hψ, hxψ, h⟩ := hν.isAxialAt c (chart_mem_atlas Node _) x hxc
    obtain ⟨F, hF, hFc⟩ := (mem_nodeGroupoid_iff.1 (f.mem_groupoid c c' (chart_mem_atlas Node _)
      hc')).1 (c (ν x)) (by simpa [c.left_inv hxc] using ⟨c.map_source hxc, hx⟩)
    have hνx := hν.continuous.continuousAt (x := x)
    have hc : Tendsto (fun y => c (ν y)) (𝓝 x) (𝓝 (c (ν x))) := (c.continuousAt hxc).comp hνx
    have h1 : ∀ᶠ y in 𝓝 x, (c' (f.toHomeomorph (ν y)) : ℂ × ℂ) = F (axis i (ψ y)) := by
      filter_upwards [h, hc.eventually hFc, hνx.eventually_mem (c.open_source.mem_nhds hxc)]
        with y h2 h3 h4
      rw [← h2, ← h3]
      simp [c.left_inv h4]
    refine isAxialAt_of_analyticAt (U := {y | c (ν y) = axis i (ψ y) ∧ y ∈ ψ.source ∧
      f.toHomeomorph (ν y) ∈ c'.source}) ?_ ?_ ?_
    · have h2 : AnalyticAt ℂ (fun z => F (axis i (ψ (φ.symm z)))) (φ x) := by
        refine AnalyticAt.comp (g := F) (f := fun z => (axis i (ψ (φ.symm z)) : ℂ × ℂ)) ?_
          (AnalyticAt.comp (g := fun z => (axis i z : ℂ × ℂ)) (f := fun z => ψ (φ.symm z))
            (analyticAt_axis i _) (analyticAt_transition
              (IsManifold.chart_mem_maximalAtlas x) hψ hxφ hxψ))
        rwa [φ.left_inv hxφ, ← h.self_of_nhds]
      refine h2.congr ?_
      have h3 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
        simpa only [ContinuousAt, φ.left_inv hxφ] using φ.continuousAt_symm (φ.map_source hxφ)
      exact (h3.eventually h1).mono fun z hz => hz.symm
    · filter_upwards [h, ψ.open_source.mem_nhds hxψ,
        (f.toHomeomorph.continuous.continuousAt.comp hνx).eventually_mem
          (c'.open_source.mem_nhds hx)] with y h2 h3 h4 using ⟨h2, h3, h4⟩
    · intro y hy z hz hyz
      have h2 : ν y = ν z := f.toHomeomorph.injective (c'.injOn hy.2.2 hz.2.2 hyz)
      have h3 := congrArg (coord i) (hy.1.symm.trans ((congrArg c h2).trans hz.1))
      rw [coord_axis, coord_axis] at h3
      exact ψ.injOn hy.2.1 hz.2.1 h3

end IsNormalisation

end StableMappingClass.NodalSpace
