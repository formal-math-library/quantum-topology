/-
The points at which an embedding keeps the orientation form a closed set.
-/
import Canon.Lemmas.OrientedStratified.LocalDegreeSign

/-!
# Where an embedding keeps the orientation

An injective continuous map between open parts of `ℝ^j` has a local degree at each point, and it is
locally constant.  So the points at which an open embedding of oriented topological manifolds keeps
the orientation form a closed set.

## Main result

* `MaximalAtlas.isIsoAt_of_frequently`
-/

open Set Filter Topology SignedModel OrientedStratified

namespace MaximalAtlas

variable {j : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : MaximalAtlas (degreeGroupoid (fullSpace j)) X}
  {b : MaximalAtlas (degreeGroupoid (fullSpace j)) Y} {h : X → Y} {x : X}
  {c : OpenPartialHomeomorph X (SignedModel (fullSpace j))}
  {c' : OpenPartialHomeomorph Y (SignedModel (fullSpace j))}

/-- An injective continuous map is read in two charts as such a map. -/
theorem exists_readIn (hh : Continuous h) (hi : h.Injective) (hx : x ∈ c.source)
    (hx' : h x ∈ c'.source) :
    ∃ U, IsOpen U ∧ ((c x).2 : Fin j → ℝ) ∈ U ∧ ContinuousOn (readIn c c' (c x).1 h) U ∧
      InjOn (readIn c c' (c x).1 h) U := by
  let m : (Fin j → ℝ) → SignedModel (fullSpace j) := fun v => ((c x).1, ⟨v, trivial⟩)
  have hm : Continuous m := continuous_const.prodMk (continuous_id.subtype_mk _)
  let F : (Fin j → ℝ) → Y := fun v => h (c.symm (m v))
  have hF : ContinuousOn F (m ⁻¹' c.target) :=
    hh.comp_continuousOn (c.continuousOn_symm.comp hm.continuousOn fun v hv => hv)
  have hsh : IsOpen {q : SignedModel (fullSpace j) | q.1 = (c' (h x)).1} :=
    (isOpen_discrete {(c' (h x)).1}).preimage continuous_fst
  refine ⟨_, hF.isOpen_inter_preimage (c.open_target.preimage hm) (c'.isOpen_inter_preimage hsh),
    ⟨c.map_source hx, ?_⟩, ?_, fun v hv w hw hvw => ?_⟩
  · rw [mem_preimage, show F (c x).2 = h x from congrArg h (c.left_inv hx)]
    exact ⟨hx', rfl⟩
  · exact (continuous_subtype_val.comp continuous_snd).comp_continuousOn
      (c'.continuousOn.comp (hF.mono inter_subset_left) fun v hv => hv.2.1)
  · have h1 : F v = F w := c'.injOn hv.2.1 hw.2.1 (Prod.ext (hv.2.2.trans hw.2.2.symm)
      (Subtype.ext hvw))
    exact congrArg (fun p : SignedModel (fullSpace j) => (p.2 : Fin j → ℝ))
      (c.symm.injOn hv.1 hw.1 (hi h1))

/-- The points at which an embedding keeps the orientation form a closed set. -/
theorem isIsoAt_of_frequently (hh : Continuous h) (hi : h.Injective)
    (hx : ∃ᶠ y in 𝓝 x, a.IsIsoAt b h y) : a.IsIsoAt b h x := by
  obtain ⟨c, hc, hxc⟩ := a.exists_mem_source x
  obtain ⟨c', hc', hxc'⟩ := b.exists_mem_source (h x)
  obtain ⟨U, hU, hxU, hcU, hiU⟩ := exists_readIn (c := c) (c' := c') hh hi hxc hxc'
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hcU hiU hxU
  rw [isIsoAt_iff_hasLocalDegree hc hxc hc' hxc' isOpen_univ trivial hh.continuousOn hi.injOn]
  have hcoord : Tendsto (fun y => ((c y).2 : Fin j → ℝ)) (𝓝 x) (𝓝 (c x).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (c.continuousAt hxc)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ h y ∈ c'.source ∧ (c y).1 = (c x).1 ∧
      (c' (h y)).1 = (c' (h x)).1 ∧ HasLocalDegree τ (readIn c c' (c x).1 h) (c y).2 := by
    filter_upwards [c.open_source.mem_nhds hxc,
      hh.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hxc'),
      (continuous_fst.continuousAt.comp (c.continuousAt hxc)).preimage_mem_nhds
        ((isOpen_discrete {(c x).1}).mem_nhds rfl),
      (continuous_fst.continuousAt.comp ((c'.continuousAt hxc').comp
        hh.continuousAt)).preimage_mem_nhds ((isOpen_discrete {(c' (h x)).1}).mem_nhds rfl),
      hcoord.eventually (hτ.eventually hU hcU hiU hxU)] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨y, hy, hyc, hyc', hy1, hy2, hyτ⟩ := (hx.and_eventually hev).exists
  have h1 := (isIsoAt_iff_hasLocalDegree hc hyc hc' hyc' isOpen_univ trivial hh.continuousOn
    hi.injOn).1 hy
  rw [hy1, hy2] at h1
  rwa [h1.unique hyτ]

end MaximalAtlas
