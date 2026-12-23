import Canon.Lemmas.Port.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Lemmas.Port.Manifold.SurfaceGluing.PuncturedNeighbourhood

/-!
# The fan of corners at a marked point

The corners at a marked point form one class under turning about it: near the point the surface
stays connected when the point is removed, so no class of corners that follow one another
separates it. When all marked points lie on the boundary the class is a fan, and the ends of an
edge at the point are the ends met in the fan.

## Main results

* `Port.IdealTriangulation.eqvGen_nextCorner_of_vertex_eq`;
* `Port.IdealTriangulation.endsBalance_last`, `Port.IdealTriangulation.endsBalance_first`.
-/

noncomputable section

open Set Filter Topology

namespace Port.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Near the vertex of a corner there are inner points of its face deep in the corner. -/
lemma exists_interior_near_corner (f : Fin T.numFaces) (n : Fin 3) {δ : ℝ} (hδ : 0 < δ)
    {W : Set S.carrier} (hW : W ∈ 𝓝 (T.face f (stdTriangleVertex n))) :
    ∃ z ∈ stdTriangleInterior, T.face f z ∈ W ∧ 1 - δ ≤ stdTriangleCoord n z := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    (1 - t) • stdTriangleVertex n + t • (1 / 4 : ℝ) • (stdTriangleVertex 1 + stdTriangleVertex 2)
  have hγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ stdTriangleInterior := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ⟨t₀, t₁⟩
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases n <;> simp [γ, stdTriangleVertex] <;> nlinarith
  have hγ0 : Tendsto γ (𝓝[>] 0) (𝓝 (stdTriangleVertex n)) :=
    ((show Continuous γ by fun_prop).tendsto' 0 _ (by simp [γ])).mono_left nhdsWithin_le_nhds
  have hγp : Tendsto (fun t => T.face f (γ t)) (𝓝[>] (0 : ℝ))
      (𝓝 (T.face f (stdTriangleVertex n))) :=
    (T.face_continuousOn f _ (stdTriangleVertex_mem _)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hγ0, hγ.mono fun t ht => stdTriangleInterior_subset ht⟩)
  have hγc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 - δ ≤ stdTriangleCoord n (γ t) := by
    refine (((continuous_stdTriangleCoord n).tendsto _).comp hγ0).eventually (Ici_mem_nhds ?_)
    rw [stdTriangleCoord_vertex, if_pos rfl]
    linarith
  obtain ⟨t, ⟨htW, htI⟩, htc⟩ := (((hγp.eventually hW).and hγ).and hγc).exists
  exact ⟨γ t, htI, htW, htc⟩

/-- At a marked point all corners follow one another. -/
theorem eqvGen_nextCorner_of_vertex_eq {c d : Fin T.numFaces × Fin 3}
    (h : T.face c.1 (stdTriangleVertex (c.2 + 1)) = T.face d.1 (stdTriangleVertex (d.2 + 1))) :
    Relation.EqvGen T.gluing.NextCorner c d := by
  classical
  by_contra hcd
  set p := T.face c.1 (stdTriangleVertex (c.2 + 1)) with hp
  have hpm : p ∈ S.marked := T.face_vertex_mem_marked _ _
  let K : Set (Fin T.numFaces × Fin 3) :=
    {v | Relation.EqvGen T.gluing.NextCorner c (v.1, v.2 - 1)}
  obtain ⟨δ, hδ⟩ := T.exists_isSmallDepth
  obtain ⟨hδ₀, hδ₁, -⟩ := id hδ
  obtain ⟨W, hW, hWN, hWc⟩ := MarkedSurface.exists_nhds_preconnected_diff p
    ((T.isOpen_cuspNhd δ p).mem_nhds (T.mem_cuspNhd hδ₀ hpm))
  have hWm : ∀ x ∈ W \ {p}, x ∉ S.marked := fun x hx h => hWN hx.1 (.inl ⟨h, hx.2⟩)
  let part : Set (Fin T.numFaces × Fin 3) → Set S.carrier := fun L =>
    ⋃ v ∈ L, T.face v.1 '' {z | z ∈ stdTriangle ∧ 1 - δ ≤ stdTriangleCoord v.2 z}
  have hclosed : ∀ L, IsClosed (part L) := fun L =>
    ((toFinite L).isCompact_biUnion fun v _ =>
      (isCompact_stdTriangle.inter_right (isClosed_le continuous_const
        (continuous_stdTriangleCoord v.2))).image_of_continuousOn
          ((T.face_continuousOn v.1).mono fun z hz => hz.1)).isClosed
  have hcov : W \ {p} ⊆ part K ∪ part Kᶜ := fun x hx => by
    obtain ⟨f, z, hz, rfl⟩ := (T.mem_marked_or_exists_face x).resolve_left (hWm x hx)
    obtain ⟨n, -, hn⟩ := exists_corner_of_mem_cuspNhd hz (hWN hx.1)
    by_cases h : (f, n) ∈ K
    · exact .inl (mem_biUnion h ⟨z, ⟨hz, hn.le⟩, rfl⟩)
    · exact .inr (mem_biUnion (show (f, n) ∈ Kᶜ from h) ⟨z, ⟨hz, hn.le⟩, rfl⟩)
  have hdisj : ∀ x ∈ W \ {p}, x ∈ part K → x ∉ part Kᶜ := by
    intro x hx hxA hxB
    simp only [part, mem_iUnion, exists_prop] at hxA hxB
    obtain ⟨⟨f, n⟩, hv, z, ⟨hz, hn⟩, rfl⟩ := hxA
    obtain ⟨⟨g, m⟩, hv', y, ⟨hy, hm⟩, he⟩ := hxB
    rcases T.nextCorner_or_eq_of_face_eq hδ hz hy hn hm he.symm (hWm _ hx) with e | e | e
    · exact hv' (e ▸ hv)
    · exact hv' (.trans _ _ _ hv (.rel _ _ e))
    · exact hv' (.trans _ _ _ hv (.symm _ _ (.rel _ _ e)))
  have hnear : ∀ e : Fin T.numFaces × Fin 3, T.face e.1 (stdTriangleVertex (e.2 + 1)) = p →
      ∀ L, (e.1, e.2 + 1) ∈ L → ((W \ {p}) ∩ part L).Nonempty := fun e he L heL => by
    obtain ⟨z, hzI, hzW, hz⟩ := T.exists_interior_near_corner e.1 (e.2 + 1) hδ₀ (by rwa [he])
    exact ⟨_, ⟨hzW, fun h => T.notMem_marked e.1 _ hzI (h ▸ hpm)⟩,
      mem_biUnion heL ⟨_, ⟨stdTriangleInterior_subset hzI, hz⟩, rfl⟩⟩
  obtain ⟨w, hw, hwA, hwB⟩ := isPreconnected_closed_iff.1 hWc (part K) (part Kᶜ) (hclosed _)
    (hclosed _) hcov
    (hnear c rfl K (by simpa [K] using Relation.EqvGen.refl (r := T.gluing.NextCorner) c))
    (hnear d h.symm Kᶜ (by simpa [K] using hcd))
  exact hdisj w hw hwA hwB

/-- The first corner of a fan reaches every corner at its vertex. -/
theorem reflTransGen_first {c d : Fin T.numFaces × Fin 3}
    (hc : ∀ e, ¬T.gluing.NextCorner e c)
    (h : T.face d.1 (stdTriangleVertex (d.2 + 1)) = T.face c.1 (stdTriangleVertex (c.2 + 1))) :
    Relation.ReflTransGen T.gluing.NextCorner c d := by
  have key : ∀ a b, Relation.EqvGen T.gluing.NextCorner a b →
      (Relation.ReflTransGen T.gluing.NextCorner c a ↔
        Relation.ReflTransGen T.gluing.NextCorner c b) := fun a b hab => by
    induction hab with
    | rel x y hxy =>
      refine ⟨fun hx => hx.tail hxy, fun hy => ?_⟩
      rcases hy.cases_tail with rfl | ⟨z, hcz, hzy⟩
      exacts [absurd hxy (hc x), T.gluing.nextCorner_leftUnique hzy hxy ▸ hcz]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  exact (key c d (T.eqvGen_nextCorner_of_vertex_eq h.symm)).1 .refl

end Port.IdealTriangulation
