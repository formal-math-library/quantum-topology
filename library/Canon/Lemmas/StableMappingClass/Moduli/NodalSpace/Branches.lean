/-
The Riemann surface of the branches of a complex curve with nodes.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSurface
import Canon.Lemmas.StableMappingClass.Moduli.NodalSpace.Normalisation

/-!
# Every complex curve with nodes has a normalisation

A branch of a complex curve with nodes `S` at a point is the filter of the neighbourhoods of the
point in an axis of a chart.  The branches of `S` are the points of a Riemann surface, the
normalisation of `S`.

## Main definition

* `StableMappingClass.NodalSpace.branch`: the branches of a complex curve with nodes.

## Main results

* `StableMappingClass.NodalSpace.exists_branch_eq`: the branches in different charts.
* `StableMappingClass.NodalSpace.exists_isNormalisation`: the normalisation exists.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.NodalSpace

universe u

variable {S : Type u} [TopologicalSpace S] {c c' : OpenPartialHomeomorph S Node} {i j : Bool}
  {z w : ℂ}

/-- The **branch** of a curve with nodes along the axis `i` of a chart: a point with the filter of
its neighbourhoods in the axis. -/
def branch (c : OpenPartialHomeomorph S Node) (i : Bool) (z : ℂ) : S × Filter S :=
  (c.symm (axis i z), map (fun w => c.symm (axis i w)) (𝓝 z))

/-- The points of an axis near a point of a chart belong to the chart. -/
theorem eventually_axis_mem (hz : axis i z ∈ c.target) : ∀ᶠ w in 𝓝 z, axis i w ∈ c.target :=
  (continuous_axis i).continuousAt.eventually_mem (c.open_target.mem_nhds hz)

/-- **Different points of the axes of a chart give different branches.** -/
theorem branch_injective (hz : axis i z ∈ c.target) (hw : axis j w ∈ c.target)
    (h : branch c i z = branch c j w) : i = j ∧ z = w := by
  have h1 : axis i z = axis j w := c.symm.injOn hz hw (congrArg Prod.fst h)
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, by simpa using congrArg (coord i) h1⟩
  · have h2 : ∀ᶠ r in map (fun w => c.symm (axis j w)) (𝓝 w), coord i (c r) = 0 := by
      rw [eventually_map]
      filter_upwards [eventually_axis_mem hw] with w' hw'
      rw [c.right_inv hw', coord_axis_of_ne hij]
    rw [← show map (fun w => c.symm (axis i w)) (𝓝 z) = map (fun w => c.symm (axis j w)) (𝓝 w)
      from congrArg Prod.snd h, eventually_map] at h2
    have h3 : ∀ᶠ z' in 𝓝 z, z' = 0 := by
      filter_upwards [h2, eventually_axis_mem hz] with z' h3 h4
      rwa [c.right_inv h4, coord_axis] at h3
    have h4 : z = 0 := h3.self_of_nhds
    subst h4
    obtain ⟨z', h5, h6⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
    exact (h6 h5).elim

/-- **The branches in different charts**: near each of its points an axis of a chart is an axis of
any other chart, up to a change of coordinate. -/
theorem exists_branch_eq (h : c.symm ≫ₕ c' ∈ nodeGroupoid) (hz : axis i z ∈ c.target)
    (hzc : c.symm (axis i z) ∈ c'.source) : ∃ j, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z ∧
      ∀ᶠ w in 𝓝 z, axis j (ψ w) ∈ c'.target ∧ branch c' j (ψ w) = branch c i w := by
  have h1 := isHolomorphicAt_iff.1 ((mem_nodeGroupoid_iff.1 h).1 (axis i z)
    (by simpa using ⟨hz, hzc⟩)) i (coord_not_axis i z)
  rw [coord_axis] at h1
  have h2 : ∀ᶠ w in 𝓝 z, c.symm (axis i w) ∈ c'.source :=
    ((c.continuousAt_symm hz).comp (continuous_axis i).continuousAt).eventually_mem
      (c'.open_source.mem_nhds hzc)
  obtain ⟨j, φ, hφ, hzφ, h3⟩ := isAxialAt_of_analyticAt (ν := fun w => c.symm (axis i w)) (c := c')
    h1 ((eventually_axis_mem hz).and h2) (fun w hw w' hw' h => by
      have h3 := c.symm.injOn hw.1 hw'.1 (c'.injOn hw.2 hw'.2 h)
      simpa using congrArg (coord i) h3)
  refine ⟨j, φ, ?_, ?_⟩
  · exact analyticAt_transition (IsManifold.chart_mem_maximalAtlas z) hφ (mem_chart_source ℂ z) hzφ
  · have h4 : ∀ᶠ w in 𝓝 z, c'.symm (axis j (φ w)) = c.symm (axis i w) := by
      filter_upwards [h2, h3] with w h4 h5
      rw [← h5, c'.left_inv h4]
    filter_upwards [h2, h3, h4.eventually_nhds, φ.open_source.mem_nhds hzφ] with w h5 h6 h7 h8
    refine ⟨h6 ▸ c'.map_source h5, Prod.ext h7.self_of_nhds ?_⟩
    rw [branch, branch, ← φ.map_nhds_eq h8, map_map]
    exact map_congr h7

variable (S) in
/-- The branches of a complex curve with nodes are the points of a Riemann surface, and the
coordinates on the axes of the charts are holomorphic coordinates. -/
theorem exists_branchSurface [ChartedSpace Node S] [HasGroupoid S nodeGroupoid] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (β : X → S × Filter S),
      IsManifold 𝓘(ℂ) ω X ∧ Injective β ∧ ∀ c ∈ atlas Node S,
        (∀ i z, axis i z ∈ c.target → ∃ x, β x = branch c i z) ∧
        ∀ x, (β x).1 ∈ c.source → ∃ i, ∃ e ∈ atlas ℂ X, x ∈ e.source ∧
          (∀ z, z ∈ e.target ↔ axis i z ∈ c.target) ∧
            ∀ z ∈ e.target, β (e.symm z) = branch c i z := by
  obtain ⟨X, β, hβ, hr⟩ : ∃ (X : Type u) (β : X → S × Filter S), Injective β ∧
      range β = {b | ∃ c ∈ atlas Node S, ∃ i z, axis i z ∈ c.target ∧ branch c i z = b} :=
    ⟨_, _, Subtype.val_injective, Subtype.range_coe⟩
  have hex : ∀ c ∈ atlas Node S, ∀ i z, axis i z ∈ c.target → ∃ x, β x = branch c i z :=
    fun c hc i z hz => hr.ge ⟨c, hc, i, z, hz, rfl⟩
  let ι := {a : OpenPartialHomeomorph S Node × Bool × ℂ //
    a.1 ∈ atlas Node S ∧ axis a.2.1 a.2.2 ∈ a.1.target}
  have hq : ∀ (a : ι) (z : ℂ), ∃ x, axis a.1.2.1 z ∈ a.1.1.target → β x = branch a.1.1 a.1.2.1 z :=
    fun a z => by
      by_cases hz : axis a.1.2.1 z ∈ a.1.1.target
      · obtain ⟨x, hx⟩ := hex _ a.2.1 _ z hz
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(hex _ a.2.1 _ _ a.2.2).choose, fun h => (hz h).elim⟩
  choose q hq using hq
  have hrep : ∀ c ∈ atlas Node S, ∀ x, (β x).1 ∈ c.source →
      ∃ i z, axis i z ∈ c.target ∧ β x = branch c i z := by
    intro c hc x hx
    obtain ⟨c₀, hc₀, i, z, hz, hb⟩ := hr.le ⟨x, rfl⟩
    rw [← hb] at hx
    obtain ⟨j, ψ, -, h⟩ := exists_branch_eq (HasGroupoid.compatible hc₀ hc) hz hx
    exact ⟨j, ψ z, h.self_of_nhds.1, hb.symm.trans h.self_of_nhds.2.symm⟩
  obtain ⟨_, _, hX, -, hat⟩ := EmbeddedContact.exists_chartedSpace (q := q)
    (U := fun a => {z | axis a.1.2.1 z ∈ a.1.1.target})
    (fun a => a.1.1.open_target.preimage (continuous_axis _))
    (fun a z hz w hw h => (branch_injective hz hw (by rw [← hq a z hz, ← hq a w hw, h])).2)
    (fun x => by
      obtain ⟨c, hc, i, z, hz, hb⟩ := hr.le ⟨x, rfl⟩
      exact ⟨⟨(c, i, z), hc, hz⟩, z, hz, hβ ((hq _ z hz).trans hb)⟩)
    (fun a b z hz w hw h => by
      have h1 : branch a.1.1 a.1.2.1 z = branch b.1.1 b.1.2.1 w := by
        rw [← hq a z hz, ← hq b w hw, h]
      obtain ⟨j, ψ, hψ, h2⟩ := exists_branch_eq (HasGroupoid.compatible a.2.1 b.2.1) hz
        (by rw [show a.1.1.symm (axis a.1.2.1 z) = _ from congrArg Prod.fst h1]
            exact b.1.1.map_target hw)
      obtain ⟨rfl, h3⟩ := branch_injective h2.self_of_nhds.1 hw (h2.self_of_nhds.2.trans h1)
      refine ⟨ψ, hψ, h3, ?_⟩
      filter_upwards [h2, eventually_axis_mem hz] with z' h4 h5
      exact hβ ((hq b _ h4.1).trans (h4.2.trans (hq a _ h5).symm)))
  refine ⟨X, _, _, β, hX, hβ, fun c hc => ⟨hex c hc, fun x hx => ?_⟩⟩
  obtain ⟨i, z, hz, hxz⟩ := hrep c hc x hx
  obtain ⟨e, he, het, hes⟩ := hat ⟨(c, i, z), hc, hz⟩
  have ht : ∀ w, w ∈ e.target ↔ axis i w ∈ c.target := fun w => by
    rw [het]
    rfl
  refine ⟨i, e, he, ?_, ht, fun w hw => ?_⟩
  · have h1 : e.symm z = x := hβ ((congrArg β (hes hz)).trans ((hq _ z hz).trans hxz.symm))
    exact h1 ▸ e.map_target ((ht z).2 hz)
  · exact (congrArg β (hes ((ht w).1 hw))).trans (hq _ w ((ht w).1 hw))

/-- **Every complex curve with nodes has a normalisation.** -/
theorem exists_isNormalisation (S : Type u) [TopologicalSpace S] [T2Space S] [ChartedSpace Node S]
    [HasGroupoid S nodeGroupoid] : ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X)
      (_ : RiemannSurface X) (ν : X → S), IsNormalisation ν := by
  obtain ⟨X, _, _, β, hX, hβ, h⟩ := exists_branchSurface S
  -- the coordinates on the axes of a chart, near a point of `X`
  have hloc : ∀ c ∈ atlas Node S, ∀ x, (β x).1 ∈ c.source → ∃ i, ∃ e ∈ atlas ℂ X, x ∈ e.source ∧
      ∀ y ∈ e.source, axis i (e y) ∈ c.target ∧ β y = branch c i (e y) ∧
        c (β y).1 = axis i (e y) := by
    intro c hc x hx
    obtain ⟨i, e, he, hxe, ht, hb⟩ := (h c hc).2 x hx
    refine ⟨i, e, he, hxe, fun y hy => ?_⟩
    have h1 := (ht _).1 (e.map_source hy)
    have h2 := hb _ (e.map_source hy)
    rw [e.left_inv hy] at h2
    exact ⟨h1, h2, by rw [h2]; exact c.right_inv h1⟩
  have hc : Continuous fun x => (β x).1 := continuous_iff_continuousAt.2 fun x => by
    let c := chartAt Node (β x).1
    obtain ⟨i, e, -, hx, he⟩ := hloc c (chart_mem_atlas Node _) x (mem_chart_source Node _)
    have h1 : ContinuousAt (fun y => axis i (e y)) x :=
      (continuous_axis i).continuousAt.comp (e.continuousAt hx)
    refine (ContinuousAt.comp (g := c.symm) (f := fun y => axis i (e y))
      (c.continuousAt_symm (he x hx).1) h1).congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [(he y hy).2.1]
    rfl
  have hmap : ∀ x, β x = ((β x).1, map (fun x => (β x).1) (𝓝 x)) := fun x => by
    let c := chartAt Node (β x).1
    obtain ⟨i, e, -, hx, he⟩ := hloc c (chart_mem_atlas Node _) x (mem_chart_source Node _)
    refine Prod.ext rfl ?_
    rw [(he x hx).2.1, branch, ← e.map_nhds_eq hx, map_map]
    refine Filter.map_congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [(he y hy).2.1]
    rfl
  have hT : T2Space X := ⟨fun x y hxy => by
    by_cases hν : (β x).1 = (β y).1
    · let c := chartAt Node (β x).1
      have hc := chart_mem_atlas Node (β x).1
      obtain ⟨i, e, -, hx, he⟩ := hloc c hc x (mem_chart_source Node _)
      obtain ⟨j, e', -, hy, he'⟩ := hloc c hc y (hν ▸ mem_chart_source Node _)
      refine ⟨e.source, e'.source, e.open_source, e'.open_source, hx, hy, ?_⟩
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨rfl, -⟩ := branch_injective (he w hw).1 (he' w hw').1
        ((he w hw).2.1.symm.trans (he' w hw').2.1)
      have h1 : axis i (e x) = axis i (e' y) := by rw [← (he x hx).2.2, ← (he' y hy).2.2, hν]
      have h2 : e x = e' y := by simpa using congrArg (coord i) h1
      exact hxy (hβ (by rw [(he x hx).2.1, (he' y hy).2.1, h2]))
    · exact separated_by_continuous hc hν⟩
  refine ⟨X, _, _, ⟨⟩, fun x => (β x).1, hc, fun A hA => ?_, fun r => ?_, fun c hc x hx => ?_,
    fun x y hxy => ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun r hr => ?_)
    let c := chartAt Node r
    have hrc : r ∈ c.source := mem_chart_source Node r
    have hcA : c ∈ atlas Node S := chart_mem_atlas Node r
    have h1 : ∀ i, ∀ᶠ s in 𝓝 r, ∀ x ∈ A, (β x).1 = s → ∀ z, β x = branch c i z →
        axis i z ∉ c.target := by
      intro i
      have hcs : ∀ {x z}, β x = branch c i z → axis i z ∈ c.target → c (β x).1 = axis i z :=
        fun h hz => by
          rw [h]
          exact c.right_inv hz
      have hci := ((continuous_coord i).continuousAt.comp (c.continuousAt hrc)).tendsto
      by_cases hi : coord (!i) (c r) = 0
      · have h2 : axis i (coord i (c r)) ∈ c.target := by
          rw [axis_coord hi]
          exact c.map_source hrc
        obtain ⟨x, hx⟩ := (h c hcA).1 i _ h2
        have hxr : (β x).1 = r := by
          rw [hx, branch, axis_coord hi]
          exact c.left_inv hrc
        obtain ⟨j, e, -, hxe, ht, he⟩ := (h c hcA).2 x (hxr ▸ hrc)
        have h3 := he _ (e.map_source hxe)
        rw [e.left_inv hxe, hx] at h3
        obtain ⟨rfl, h4⟩ := branch_injective h2 ((ht _).1 (e.map_source hxe)) h3
        have h5 : ∀ᶠ z in 𝓝 (coord i (c r)), z ∈ e.target ∧ e.symm z ∉ A := by
          rw [h4]
          refine (e.open_target.eventually_mem (e.map_source hxe)).and
            ((e.continuousAt_symm (e.map_source hxe)).eventually_mem
              (hA.isOpen_compl.mem_nhds ?_))
          rw [e.left_inv hxe]
          exact fun hxA => hr ⟨x, hxA, hxr⟩
        filter_upwards [hci.eventually h5] with s hs y hy hys z hz hzt
        have h6 : coord i (c s) = z := by rw [← hys, hcs hz hzt, coord_axis]
        rw [comp_apply, h6] at hs
        exact hs.2 (hβ ((he z hs.1).trans hz.symm) ▸ hy)
      · filter_upwards [((continuous_coord (!i)).continuousAt.comp
          (c.continuousAt hrc)).eventually_ne hi] with s hs y hy hys z hz hzt
        refine hs ?_
        rw [comp_apply, ← hys, hcs hz hzt, coord_not_axis]
    filter_upwards [h1 false, h1 true, c.open_source.mem_nhds hrc] with s h2 h3 h4
    rintro ⟨x, hx, rfl⟩
    obtain ⟨i, e, -, hxe, he⟩ := hloc c hcA x h4
    cases i
    exacts [h2 x hx rfl _ (he x hxe).2.1 (he x hxe).1, h3 x hx rfl _ (he x hxe).2.1 (he x hxe).1]
  · obtain ⟨i, hi⟩ := exists_coord_eq_zero (chartAt Node r r)
    have h1 := (chartAt Node r).map_source (mem_chart_source Node r)
    rw [← axis_coord hi] at h1
    obtain ⟨x, hx⟩ := (h _ (chart_mem_atlas Node r)).1 i _ h1
    refine ⟨x, ?_⟩
    simp only [hx, branch, axis_coord hi]
    exact (chartAt Node r).left_inv (mem_chart_source Node r)
  · obtain ⟨i, e, he, hxe, hb⟩ := hloc c hc x hx
    exact ⟨i, e, IsManifold.subset_maximalAtlas he, hxe, by
      filter_upwards [e.open_source.mem_nhds hxe] with y hy using (hb y hy).2.2⟩
  · refine hβ ?_
    rw [hmap x, hmap y]
    refine Prod.ext (tendsto_nhds_unique (f := id) (l := map (fun x => (β x).1) (𝓝 x))
      hc.continuousAt ?_) hxy
    simp only at hxy
    rw [hxy]
    exact hc.continuousAt

end StableMappingClass.NodalSpace
