/-
The points between the link and the triple lines are surface points.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LinkArcs
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Rays

/-!
# The surface points of the polyhedron of a fundamental shadow link

The rays from the link without their ends fill an open part of the polyhedron.  As the link is
covered by open arcs, this part is a surface, and its boundary is the link.

## Main results

* `FundamentalShadowLink.mem_plane_of_rays`: the points inside the rays are surface points.
* `FundamentalShadowLink.mem_boundaryPlane_of_rays`: the points of the link are boundary points.
-/

noncomputable section

open Set Topology Filter SimplePolyhedron

namespace SimplePolyhedron

/-- The kind of a point of a part that is also an open part of a model. -/
theorem mem_pointsOf_of_isOpenEmbedding {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {m : LocalModel} {f : Z → X} {c : Z → m.carrier} (hf : IsOpenEmbedding f)
    (hc : IsOpenEmbedding c) {z : Z} (hz : (c z : Fin 3 → ℝ) = 0) : f z ∈ pointsOf X m := by
  have : Nonempty Z := ⟨z⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans (hc.toOpenPartialHomeomorph c), ?_, ?_⟩
  · simp
  · simpa [hf.toOpenPartialHomeomorph_left_inv] using hz

/-- A strip in a plane or half-plane, moved so that `(t, u)` becomes the origin. -/
theorem isOpenEmbedding_strip {m : LocalModel} {J : Set ℝ} {t u : ℝ}
    (hm : ∀ y : m.carrier, (y : Fin 3 → ℝ) 2 = 0)
    (h : ∀ p : ℝ × J, ![p.1 - t, p.2 - u, 0] ∈ m.carrier)
    (ho : IsOpen {y : m.carrier | (y : Fin 3 → ℝ) 1 + u ∈ J}) :
    IsOpenEmbedding fun p : ℝ × J => (⟨_, h p⟩ : m.carrier) := by
  have hc : Continuous fun p : ℝ × J => (⟨_, h p⟩ : m.carrier) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    exacts [continuous_fst.sub continuous_const,
      (continuous_subtype_val.comp continuous_snd).sub continuous_const, continuous_const]
  have hg : Continuous fun y : m.carrier => ((y : Fin 3 → ℝ) 0 + t, (y : Fin 3 → ℝ) 1 + u) :=
    ((continuous_coord_carrier m 0).add continuous_const).prodMk
      ((continuous_coord_carrier m 1).add continuous_const)
  refine ⟨.of_comp hc hg ?_, ?_⟩
  · convert IsEmbedding.id.prodMap (IsEmbedding.subtypeVal (p := (· ∈ J))) using 1
    funext p
    simp [Prod.map]
  · convert ho
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      simp
    · intro hy
      refine ⟨((y : Fin 3 → ℝ) 0 + t, ⟨_, hy⟩), Subtype.ext (funext fun i => ?_)⟩
      fin_cases i <;> simp [hm y]

end SimplePolyhedron

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The rays without their ends are an open part of the polyhedron. -/
theorem isOpen_rays : IsOpen (D.rays (Ico 0 1)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, b, ⟨i, j, hb⟩, u, hu, rfl⟩
  refine mem_nhds_of_cell fun v p hp h => ?_
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  obtain ⟨i, j, b, hb, rfl⟩ : ∃ i j b', IsOnStrand i j b' ∧ ray b' u = p := by
    rcases (cell_eq_cell_iff hp (hb.ray_mem hu')).1 h with ⟨-, h⟩ | ⟨k, -, -, h⟩
    · exact ⟨i, j, b, hb, h.symm⟩
    · refine ⟨_, _, _, hb.comp (D.gluing (v, k)).symm, ?_⟩
      rw [ray_comp, ← h]
      funext n
      simp
  obtain ⟨-, ho, -, -, hi⟩ := hb.ray_spec hu'
  obtain ⟨-, -, -, -, hj⟩ := hb.symm.ray_spec hu'
  have hc : ∀ k l : Fin 4, ray b u k < ray b u l → ∀ᶠ r in 𝓝[spread] (ray b u), r k < r l :=
    fun k l hkl => ((continuous_apply k).continuousAt.eventually_lt
      (continuous_apply l).continuousAt hkl).filter_mono inf_le_left
  have h1 : ∀ᶠ r in 𝓝[spread] (ray b u), ∀ k, k ≠ i → k ≠ j → r k < r i ∧ r k < r j := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k ≠ i ∧ k ≠ j
    · have h2 := ho k hk.1 hk.2
      filter_upwards [hc k i (h2 ▸ hi hu.2), hc k j (h2 ▸ hj hu.2)] with r h3 h4 _ _ using ⟨h3, h4⟩
    · exact Eventually.of_forall fun r h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hrs
  obtain ⟨b', hb', u', hu', rfl⟩ := exists_ray hrs hb.ne hr
  exact ⟨v, b', ⟨i, j, hb'⟩, u', hu', rfl⟩

/-- **The strips of the polyhedron**: a point of a ray lies in a strip over an open arc. -/
theorem exists_strip {x : D.polyhedron} {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hx : x ∈ D.rays {u}) :
    ∃ f : ℝ × Ico (0 : ℝ) 1 → D.polyhedron, IsOpenEmbedding f ∧ ∃ t, f (t, ⟨u, hu⟩) = x := by
  obtain ⟨v, b, hb, _, rfl, rfl⟩ := hx
  obtain ⟨h, hh⟩ := D.exists_rays (J := Ico 0 1) subset_rfl
  obtain ⟨G, hG, t, ht⟩ := D.exists_isOpenEmbedding_link (D.linkPoint v ⟨b, hb⟩)
  refine ⟨fun p => h (G p.1, p.2), D.isOpen_rays.isOpenEmbedding_subtypeVal.comp
    (h.isOpenEmbedding.comp (hG.prodMap .id)), t, ?_⟩
  simp only [ht, hh]

variable {D} {x : D.polyhedron}

/-- **The points inside the rays are surface points.** -/
theorem mem_plane_of_rays (hx : x ∈ D.rays (Ioo 0 1)) : x ∈ pointsOf D.polyhedron .plane := by
  obtain ⟨v, b, hb, u, hu, hx⟩ := hx
  obtain ⟨f, hf, t, rfl⟩ := D.exists_strip (Ioo_subset_Ico_self hu) ⟨v, b, hb, u, rfl, hx⟩
  have hi : IsOpenEmbedding (inclusion (Ioo_subset_Ico_self (a := (0 : ℝ)) (b := 1))) :=
    ⟨.inclusion _, by
      rw [range_inclusion]
      exact isOpen_Ioo.preimage continuous_subtype_val⟩
  exact mem_pointsOf_of_isOpenEmbedding (z := (t, ⟨u, hu⟩)) (hf.comp (.prodMap .id hi))
    (isOpenEmbedding_strip (t := t) (u := u) (fun y => mem_plane_carrier_iff.1 y.2)
      (fun p => mem_plane_carrier_iff.2 rfl) (isOpen_Ioo.preimage
        ((continuous_coord_carrier _ 1).add continuous_const))) (by simp)

/-- **The points of the link are boundary points of the surface.** -/
theorem mem_boundaryPlane_of_rays (hx : x ∈ D.rays {0}) :
    x ∈ pointsOf D.polyhedron .boundaryPlane := by
  obtain ⟨f, hf, t, rfl⟩ := D.exists_strip ⟨le_rfl, one_pos⟩ hx
  refine mem_pointsOf_of_isOpenEmbedding hf (isOpenEmbedding_strip (t := t) (u := 0)
    (fun y => (mem_boundaryPlane_carrier_iff.1 y.2).1)
      (fun p => mem_boundaryPlane_carrier_iff.2 ⟨rfl, by simpa using p.2.2.1⟩) ?_) ?_
  · convert (isOpen_Iio (a := (1 : ℝ))).preimage (continuous_coord_carrier .boundaryPlane 1) using 1
    ext y
    simp [(mem_boundaryPlane_carrier_iff.1 y.2).2]
  · simp

end FundamentalShadowLink
