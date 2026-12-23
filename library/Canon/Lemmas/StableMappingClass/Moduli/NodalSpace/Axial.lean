/-
Charts of a complex curve with nodes, read on a Riemann surface over it.
-/
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Model
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Charts with values in the node and holomorphic coordinates

Let a Riemann surface `X` be mapped onto a space `S`.  A chart of `S` with values in the node is
compatible with the map if near every point of `X` it is a holomorphic coordinate of `X` on one of
the two axes.  Two such charts differ by a holomorphic map between parts of the node.

## Main definition

* `StableMappingClass.NodalSpace.IsAxialAt`: near a point of `X` the chart is a holomorphic
  coordinate on an axis.

## Main results

* `StableMappingClass.NodalSpace.exists_isAxialAt`: each axis through the value of a chart comes
  from a point of `X`.
* `StableMappingClass.NodalSpace.symm_trans_mem_nodeGroupoid`: the changes of charts are
  holomorphic.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

variable {X S : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace S]

/-- The changes of coordinates of a Riemann surface are holomorphic. -/
theorem analyticAt_transition [RiemannSurface X] {φ φ' : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {x : X} (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) :
    AnalyticAt ℂ (fun z => φ' (φ.symm z)) (φ x) := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm (φ x) :=
    contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hx)
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ' (φ.symm (φ x)) :=
    contMDiffAt_of_mem_maximalAtlas hφ' (by rwa [φ.left_inv hx])
  exact (contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)).analyticAt

/-- Near the point `x` of the Riemann surface `X` the map `ν`, read in the chart `c`, is a
holomorphic coordinate on the axis `i`. -/
def IsAxialAt (ν : X → S) (c : OpenPartialHomeomorph S Node) (i : Bool) (x : X) : Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, x ∈ φ.source ∧ ∀ᶠ y in 𝓝 x, c (ν y) = axis i (φ y)

variable {ν : X → S} {c c' : OpenPartialHomeomorph S Node} {i : Bool} {x : X} {q : S}

/-- **Each axis through the value of a chart comes from a point of the Riemann surface.** -/
theorem exists_isAxialAt (hν : IsClosedMap ν) (hs : Surjective ν)
    (hc : ∀ x, ν x ∈ c.source → ∃ i, IsAxialAt ν c i x) (hq : q ∈ c.source)
    (hi : coord (!i) (c q) = 0) : ∃ x, ν x = q ∧ IsAxialAt ν c i x := by
  by_contra hne
  push Not at hne
  have h1 : ∀ᶠ r in 𝓝 q, ∀ x ∈ ν ⁻¹' {r}, coord i (c (ν x)) = 0 := by
    refine hν.eventually_nhds_fiber q fun x hx => ?_
    obtain ⟨j, hj⟩ := hc x (by rwa [show ν x = q from hx])
    have hij : i ≠ j := by
      rintro rfl
      exact hne x hx hj
    obtain ⟨φ, -, -, h⟩ := hj
    exact h.mono fun y hy => by rw [hy, coord_axis_of_ne hij]
  have h2 : Tendsto (fun z => c.symm (axis i z)) (𝓝 (coord i (c q))) (𝓝 q) := by
    have h3 : ContinuousAt c.symm (axis i (coord i (c q))) := by
      rw [axis_coord hi]
      exact c.continuousAt_symm (c.map_source hq)
    have h4 := h3.comp (continuous_axis i).continuousAt
    rw [ContinuousAt, comp_apply, axis_coord hi, c.left_inv hq] at h4
    exact h4
  have h3 : ∀ᶠ z in 𝓝 (coord i (c q)), axis i z ∈ c.target := by
    refine (continuous_axis i).continuousAt.eventually_mem (c.open_target.mem_nhds ?_)
    rw [axis_coord hi]
    exact c.map_source hq
  have h4 : ∀ᶠ z in 𝓝 (coord i (c q)), z = 0 := by
    filter_upwards [h2.eventually h1, h3] with z hz hzt
    obtain ⟨x, hx⟩ := hs (c.symm (axis i z))
    have := hz x hx
    rwa [hx, c.right_inv hzt, coord_axis] at this
  have h5 : coord i (c q) = 0 := h4.self_of_nhds
  rw [h5] at h4
  obtain ⟨z, hz0, hz⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact hz hz0

/-- A chart that is a coordinate on an axis near `x` gives the coordinate back. -/
theorem IsAxialAt.eventually_symm (h : IsAxialAt ν c i x) (hν : ContinuousAt ν x)
    (hx : ν x ∈ c.source) : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, x ∈ φ.source ∧
      φ x = coord i (c (ν x)) ∧ (∀ᶠ y in 𝓝 x, c (ν y) = axis i (φ y)) ∧
        ∀ᶠ z in 𝓝 (φ x), c.symm (axis i z) = ν (φ.symm z) := by
  obtain ⟨φ, hφ, hxφ, h⟩ := h
  refine ⟨φ, hφ, hxφ, by rw [h.self_of_nhds, coord_axis], h, ?_⟩
  have h1 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa only [ContinuousAt, φ.left_inv hxφ] using φ.continuousAt_symm (φ.map_source hxφ)
  filter_upwards [h1.eventually h, h1.eventually (hν.eventually_mem (c.open_source.mem_nhds hx)),
    φ.open_target.mem_nhds (φ.map_source hxφ)] with z hz hzc hzt
  rw [← c.left_inv hzc, hz, φ.right_inv hzt]

/-- **The changes of charts are holomorphic** if the charts are holomorphic coordinates on the axes
near the points of a Riemann surface. -/
theorem symm_trans_mem_nodeGroupoid [RiemannSurface X] (hνc : Continuous ν) (hν : IsClosedMap ν)
    (hs : Surjective ν) (hc : ∀ x, ν x ∈ c.source → ∃ i, IsAxialAt ν c i x)
    (hc' : ∀ x, ν x ∈ c'.source → ∃ i, IsAxialAt ν c' i x) :
    c.symm ≫ₕ c' ∈ nodeGroupoid := by
  have key : ∀ {c c' : OpenPartialHomeomorph S Node},
      (∀ x, ν x ∈ c.source → ∃ i, IsAxialAt ν c i x) →
      (∀ x, ν x ∈ c'.source → ∃ i, IsAxialAt ν c' i x) →
      ∀ p ∈ (c.symm ≫ₕ c').source, IsHolomorphicAt (c.symm ≫ₕ c') p := by
    intro c c' hc hc' p hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp
    refine isHolomorphicAt_iff.2 fun i hi => ?_
    obtain ⟨x, hx, hxi⟩ := exists_isAxialAt hν hs hc (c.map_target hp.1)
      (by rwa [c.right_inv hp.1])
    have hxc : ν x ∈ c.source := hx ▸ c.map_target hp.1
    have hxc' : ν x ∈ c'.source := hx ▸ hp.2
    obtain ⟨φ, hφ, hxφ, hφx, -, hφs⟩ := hxi.eventually_symm hνc.continuousAt hxc
    obtain ⟨j, φ', hφ', hxφ', hj⟩ := hc' x hxc'
    have hpx : φ x = coord i p := by rw [hφx, hx, c.right_inv hp.1]
    have h1 : AnalyticAt ℂ (fun z => (axis j (φ' (φ.symm z)) : ℂ × ℂ)) (φ x) :=
      AnalyticAt.comp (g := fun z => (axis j z : ℂ × ℂ)) (f := fun z => φ' (φ.symm z))
        (analyticAt_axis j _) (analyticAt_transition hφ hφ' hxφ hxφ')
    rw [← hpx]
    refine h1.congr ?_
    have h2 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa only [ContinuousAt, φ.left_inv hxφ] using φ.continuousAt_symm (φ.map_source hxφ)
    filter_upwards [hφs, h2.eventually hj] with z hz hzj
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, hz, hzj]
  refine mem_nodeGroupoid_iff.2 ⟨key hc hc', fun p hp => ?_⟩
  have h := key hc' hc p
  have e : (c.symm ≫ₕ c').symm = c'.symm ≫ₕ c := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [e]
  exact h (by rwa [← e])

end StableMappingClass.NodalSpace
