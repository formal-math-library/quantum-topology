/-
The homeomorphisms of a space glued from ideal triangles that keep the cusps keep the boundary
sides.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.Incidence
import Canon.Lemmas.TopManifold.Boundary

/-!
# Homeomorphisms that keep the cusps keep the boundary sides

Let `X = Surface.IdealRealization side` be glued from ideal triangles.  The sides glued to no
other side are the *boundary sides*: their union is the boundary of the surface `X`, and they
are its connected components.  A homeomorphism of `X` therefore permutes the boundary sides
(`Surface.IdealRealization.exists_image_sideSet_eq_of_isBoundarySide`).

When the missing vertices are named by cusps (`Surface.IdealRealization.IsVertexLabelling`) and
a side is determined by the pair of the cusps at its two ends, a homeomorphism that keeps every
cusp maps every boundary side onto itself
(`Surface.IdealRealization.image_sideSet_of_isBoundarySide`): a side reaches the cusps at its two
ends and no other cusp, so the image of a boundary side is a boundary side with the same ends.

## Main statements

* `Surface.IdealRealization.subset_sideSet_of_isPreconnected`: a connected set of points of
  sides lies in one side.
* `Surface.IdealRealization.mem_boundary_iff_exists_sideSet`: the boundary points are the points
  of the boundary sides.
* `Surface.IdealRealization.exists_image_sideSet_eq_of_isBoundarySide`: a homeomorphism maps a
  boundary side onto a boundary side.
* `Surface.IdealRealization.image_sideSet_of_isBoundarySide`: a homeomorphism that keeps the
  cusps maps every boundary side onto itself.
-/

open Set Filter Topology

namespace Surface

namespace IdealRealization

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-! ### Connected sets of points of sides -/

/-- A side of a triangle lies in the neighbourhood of its edge. -/
theorem sideSet_subset_edgeNhd (side : F → Fin 3 → E) (a : F) (k : Fin 3) :
    sideSet side a k ⊆ edgeNhd side (side a k) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨a, x, k, rfl, nearSide_of_side x.2 hx, rfl⟩

/-- A connected set of points of sides lies in one side: the side of any of its points. -/
theorem subset_sideSet_of_isPreconnected (hs : SideLeTwo side)
    {A : Set (IdealRealization side)} (hA : IsPreconnected A)
    (hsub : ∀ z ∈ A, ∃ (a : F) (k : Fin 3), z ∈ sideSet side a k)
    {a : F} {k : Fin 3} {z₀ : IdealRealization side} (hz₀ : z₀ ∈ A)
    (hz₀s : z₀ ∈ sideSet side a k) : A ⊆ sideSet side a k := by
  -- the neighbourhoods of the edges are open and pairwise disjoint
  have hAU : A ⊆ edgeNhd side (side a k) := by
    refine hA.subset_left_of_subset_union (isOpen_edgeNhd hs _)
      (isOpen_iUnion fun e => isOpen_iUnion fun _ : e ≠ side a k => isOpen_edgeNhd hs e) ?_ ?_
      ⟨z₀, hz₀, sideSet_subset_edgeNhd side a k hz₀s⟩
    · refine Set.disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨e, hz'⟩ := mem_iUnion.1 hz'
      obtain ⟨hne, hz'⟩ := mem_iUnion.1 hz'
      exact hne (edgeNhd_disjoint hs hz' hz)
    · intro z hz
      obtain ⟨a', k', hz'⟩ := hsub z hz
      by_cases e : side a' k' = side a k
      · exact Or.inl (e ▸ sideSet_subset_edgeNhd side a' k' hz')
      · exact Or.inr (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨e, sideSet_subset_edgeNhd side a' k' hz'⟩⟩)
  intro z hz
  obtain ⟨a', k', hz'⟩ := hsub z hz
  have e : side a' k' = side a k :=
    edgeNhd_disjoint hs (sideSet_subset_edgeNhd side a' k' hz') (hAU hz)
  rwa [← sideSet_eq_of_side_eq hs e]

/-! ### The boundary sides are permuted by the homeomorphisms -/

/-- The boundary points of the glued space are the points of the sides glued to no other
side. -/
theorem mem_boundary_iff_exists_sideSet (hs : SideLeTwo side) {z : IdealRealization side} :
    z ∈ TopManifold.boundary 2 (IdealRealization side) ↔
      ∃ (a : F) (k : Fin 3), IsBoundarySide side a k ∧ z ∈ sideSet side a k := by
  have : Fact (SideLeTwo side) := ⟨hs⟩
  rw [TopManifold.boundary_eq_modelBoundary, boundary_eq]
  constructor
  · rintro ⟨g, x, j, rfl, hx, hb⟩
    exact ⟨g, j, hb, x, hx, rfl⟩
  · rintro ⟨a, k, hb, x, hx, rfl⟩
    exact ⟨a, x, k, rfl, hx, hb⟩

/-- A homeomorphism of the glued space maps a side glued to no other side onto a side glued to
no other side. -/
theorem exists_image_sideSet_eq_of_isBoundarySide (hs : SideLeTwo side)
    (Φ : IdealRealization side ≃ₜ IdealRealization side) {c : F} {m : Fin 3}
    (hb : IsBoundarySide side c m) :
    ∃ (c' : F) (m' : Fin 3), IsBoundarySide side c' m' ∧
      Φ '' sideSet side c m = sideSet side c' m' := by
  obtain ⟨z₀, hz₀⟩ : (sideSet side c m).Nonempty := (isConnected_side m).nonempty.image _
  -- a homeomorphism maps the points of the boundary sides to points of boundary sides
  have hbd : ∀ (Θ : IdealRealization side ≃ₜ IdealRealization side) (a : F) (k : Fin 3),
      IsBoundarySide side a k → ∀ z ∈ Θ '' sideSet side a k,
        ∃ (a' : F) (k' : Fin 3), IsBoundarySide side a' k' ∧ z ∈ sideSet side a' k' := by
    rintro Θ a k hak _ ⟨y, hy, rfl⟩
    refine (mem_boundary_iff_exists_sideSet hs).1 ?_
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding Θ.isOpenEmbedding]
    exact (mem_boundary_iff_exists_sideSet hs).2 ⟨a, k, hak, hy⟩
  obtain ⟨c', m', hb', hz₀'⟩ := hbd Φ c m hb (Φ z₀) ⟨z₀, hz₀, rfl⟩
  have h1 : Φ '' sideSet side c m ⊆ sideSet side c' m' :=
    subset_sideSet_of_isPreconnected hs
      ((isPreconnected_sideSet side c m).image _ Φ.continuous.continuousOn)
      (fun z hz => by
        obtain ⟨a', k', -, h⟩ := hbd Φ c m hb z hz
        exact ⟨a', k', h⟩)
      ⟨z₀, hz₀, rfl⟩ hz₀'
  have h2 : Φ.symm '' sideSet side c' m' ⊆ sideSet side c m :=
    subset_sideSet_of_isPreconnected hs
      ((isPreconnected_sideSet side c' m').image _ Φ.symm.continuous.continuousOn)
      (fun z hz => by
        obtain ⟨a', k', -, h⟩ := hbd Φ.symm c' m' hb' z hz
        exact ⟨a', k', h⟩)
      ⟨Φ z₀, hz₀', Φ.symm_apply_apply z₀⟩ hz₀
  refine ⟨c', m', hb', h1.antisymm fun z hz => ?_⟩
  exact ⟨Φ.symm z, h2 ⟨z, hz, rfl⟩, Φ.apply_symm_apply z⟩

/-! ### The cusps at the ends of a side -/

namespace IsVertexLabelling

/-- A side of a triangle contains points arbitrarily high at the cusp at its first end. -/
theorem exists_mem_sideSet_lt_cuspHeight (h : IsVertexLabelling side vert) (c : F) (m : Fin 3)
    {r : ℝ} (hr : r < 1) : ∃ z ∈ sideSet side c m, r < h.cuspHeight (vert c m) z := by
  have h0 := max_lt hr zero_lt_one
  have h1 := le_max_right r 0
  have h2 := le_max_left r 0
  refine ⟨IdealRealization.mk side c
    ⟨sideAt m ((1 - max r 0) / 2), sideAt_mem m (by linarith) (by linarith)⟩,
    ⟨_, sideAt_add_two m _, rfl⟩, ?_⟩
  rw [h.cuspHeight_mk_of_eq rfl]
  change r < sideAt m ((1 - max r 0) / 2) m
  rw [sideAt_self]
  linarith

/-- A side of a triangle contains points arbitrarily high at the cusp at its second end. -/
theorem exists_mem_sideSet_lt_cuspHeight_add_one (h : IsVertexLabelling side vert) (c : F)
    (m : Fin 3) {r : ℝ} (hr : r < 1) :
    ∃ z ∈ sideSet side c m, r < h.cuspHeight (vert c (m + 1)) z := by
  have h0 := max_lt hr zero_lt_one
  have h1 := le_max_right r 0
  have h2 := le_max_left r 0
  refine ⟨IdealRealization.mk side c
    ⟨sideAt m ((1 + max r 0) / 2), sideAt_mem m (by linarith) (by linarith)⟩,
    ⟨_, sideAt_add_two m _, rfl⟩, ?_⟩
  rw [h.cuspHeight_mk_of_eq rfl]
  change r < sideAt m ((1 + max r 0) / 2) (m + 1)
  rw [sideAt_add_one]
  linarith

/-- The height at a cusp vanishes on the sides of which the cusp is not an end. -/
theorem cuspHeight_eq_zero_of_mem_sideSet (h : IsVertexLabelling side vert) {v : C} {c : F}
    {m : Fin 3} (hv : v ≠ vert c m) (hv' : v ≠ vert c (m + 1)) {z : IdealRealization side}
    (hz : z ∈ sideSet side c m) : h.cuspHeight v z = 0 := by
  obtain ⟨x, hx, rfl⟩ := hz
  by_cases hex : ∃ k, vert c k = v
  · obtain ⟨k, hk⟩ := hex
    have key : k = m ∨ k = m + 1 ∨ k = m + 2 := by
      fin_cases k <;> fin_cases m <;> simp
    rw [h.cuspHeight_mk_of_eq hk]
    rcases key with rfl | rfl | rfl
    · exact absurd hk.symm hv
    · exact absurd hk.symm hv'
    · exact hx
  · push Not at hex
    exact h.cuspHeight_mk_of_ne hex x

end IsVertexLabelling

/-! ### The boundary sides are kept -/

/-- **A homeomorphism that keeps the cusps keeps the boundary sides.**  In a space glued from
ideal triangles whose missing vertices are named by cusps, let every side be determined by the
pair of the cusps at its two ends.  A homeomorphism of the glued space along which the
neighbourhoods of every cusp tend to that cusp maps every side glued to no other side onto
itself. -/
theorem image_sideSet_of_isBoundarySide (hV : IsVertexLabelling side vert)
    (hpair : ∀ (c c' : F) (m m' : Fin 3),
      s(vert c m, vert c (m + 1)) = s(vert c' m', vert c' (m' + 1)) → side c m = side c' m')
    (Φ : IdealRealization side ≃ₜ IdealRealization side)
    (hΦ : ∀ v : C, Tendsto Φ (hV.cusp v) (hV.cusp v)) {c : F} {m : Fin 3}
    (hb : IsBoundarySide side c m) : Φ '' sideSet side c m = sideSet side c m := by
  have hs := hV.sideLeTwo
  obtain ⟨c', m', -, himg⟩ := exists_image_sideSet_eq_of_isBoundarySide hs Φ hb
  -- a cusp reached by the side is an end of the image of the side
  have hend : ∀ v : C, (∀ r : ℝ, r < 1 → ∃ z ∈ sideSet side c m, r < hV.cuspHeight v z) →
      v = vert c' m' ∨ v = vert c' (m' + 1) := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have hmem : Φ ⁻¹' {w | 0 < hV.cuspHeight v w} ∈ hV.cusp v :=
      hΦ v (preimage_mem_comap (Ioi_mem_nhds zero_lt_one))
    obtain ⟨t, ht, hts⟩ := hmem
    obtain ⟨r, hr, hrt⟩ := exists_Ioc_subset_of_mem_nhds ht ⟨0, zero_lt_one⟩
    obtain ⟨z, hz, hrz⟩ := hv r hr
    have hpos : 0 < hV.cuspHeight v (Φ z) := hts (hrt ⟨hrz, hV.cuspHeight_le_one v z⟩)
    have hzero : hV.cuspHeight v (Φ z) = 0 :=
      hV.cuspHeight_eq_zero_of_mem_sideSet hcon.1 hcon.2 (himg ▸ mem_image_of_mem Φ hz)
    exact hpos.ne' hzero
  have e1 := hend (vert c m) fun r hr => hV.exists_mem_sideSet_lt_cuspHeight c m hr
  have e2 := hend (vert c (m + 1)) fun r hr =>
    hV.exists_mem_sideSet_lt_cuspHeight_add_one c m hr
  have hne := hV.ne_add_one c m
  have hside : side c m = side c' m' := by
    refine hpair c c' m m' (Sym2.eq_iff.2 ?_)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exact absurd (e1.trans e2.symm) hne
  rw [himg, sideSet_eq_of_side_eq hs hside]

end IdealRealization

end Surface
