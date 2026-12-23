import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.PuncturedNeighbourhood

/-!
# The fan of corners at a marked point

The corners at a marked point form one class under turning about it: near the point the surface
stays connected when the point is removed, so no class of corners that follow one another
separates it. When all marked points lie on the boundary the class is a fan, and the ends of an
edge at the point are the ends met in the fan.

## Main results

* `Canon.IdealTriangulation.eqvGen_nextCorner_of_vertex_eq`;
* `Canon.IdealTriangulation.endsBalance_last`, `Canon.IdealTriangulation.endsBalance_first`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.IdealTriangulation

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

/-- The last corner of a fan is reached from every corner at its vertex. -/
theorem reflTransGen_last {c d : Fin T.numFaces × Fin 3}
    (hc : ∀ e, ¬T.gluing.NextCorner c e)
    (h : T.face d.1 (stdTriangleVertex (d.2 + 1)) = T.face c.1 (stdTriangleVertex (c.2 + 1))) :
    Relation.ReflTransGen T.gluing.NextCorner d c := by
  have key : ∀ a b, Relation.EqvGen T.gluing.NextCorner a b →
      (Relation.ReflTransGen T.gluing.NextCorner a c ↔
        Relation.ReflTransGen T.gluing.NextCorner b c) := fun a b hab => by
    induction hab with
    | rel x y hxy =>
      refine ⟨fun hx => ?_, fun hy => hy.head hxy⟩
      rcases hx.cases_head with rfl | ⟨z, hz, hzc⟩
      exacts [absurd hxy (hc y), T.gluing.nextCorner_rightUnique hz hxy ▸ hzc]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  exact (key c d (T.eqvGen_nextCorner_of_vertex_eq h.symm)).1 .refl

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

/-- A reached corner has the same vertex. -/
lemma face_vertex_eq_of_reflTransGen {c d : Fin T.numFaces × Fin 3}
    (h : Relation.ReflTransGen T.gluing.NextCorner c d) :
    T.face c.1 (stdTriangleVertex (c.2 + 1)) = T.face d.1 (stdTriangleVertex (d.2 + 1)) := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (T.face_vertex_eq_of_nextCorner h)

/-- The points at the two ends of an edge are those at the two ends of a side on it. -/
lemma single_edge_ends {h : Fin T.numFaces × Fin 3} {x : Fin T.numEdges}
    (hx : T.side h.1 h.2 = x) :
    Finsupp.single ((T.edge x).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge x).toFun 1) 1 =
      Finsupp.single (T.face h.1 (stdTriangleVertex h.2)) 1 +
        Finsupp.single (T.face h.1 (stdTriangleVertex (h.2 + 1))) 1 := by
  have h0 := T.edge_sideParam h.1 h.2 (left_mem_Icc.2 zero_le_one)
  have h1 := T.edge_sideParam h.1 h.2 (right_mem_Icc.2 zero_le_one)
  simp only [sidePath, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add, hx] at h0 h1
  rcases (T.sideParam_bijOn_and_ends h.1 h.2).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at h0 <;>
    rw [b] at h1
  · rw [← h0, ← h1]
  · rw [← h0, ← h1, add_comm]

open Classical in
/-- Each end of an edge is the start of one of its sides or the far end of a boundary side, and
likewise with start and far end exchanged. -/
lemma edge_ends_eq_sum_sides (x : Fin T.numEdges) :
    (Finsupp.single ((T.edge x).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge x).toFun 1) 1 =
      ∑ h ∈ Finset.univ.filter (fun h : Fin T.numFaces × Fin 3 => T.side h.1 h.2 = x),
        (Finsupp.single (T.face h.1 (stdTriangleVertex h.2)) 1 +
          if T.gluing.IsBoundaryEdge x
            then Finsupp.single (T.face h.1 (stdTriangleVertex (h.2 + 1))) 1 else 0)) ∧
    (Finsupp.single ((T.edge x).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge x).toFun 1) 1 =
      ∑ h ∈ Finset.univ.filter (fun h : Fin T.numFaces × Fin 3 => T.side h.1 h.2 = x),
        (Finsupp.single (T.face h.1 (stdTriangleVertex (h.2 + 1))) 1 +
          if T.gluing.IsBoundaryEdge x
            then Finsupp.single (T.face h.1 (stdTriangleVertex h.2)) 1 else 0)) := by
  have hS : ∀ s : Finset (Fin T.numFaces × Fin 3),
      (s : Set (Fin T.numFaces × Fin 3)) = T.gluing.incidences x →
      Finset.univ.filter (fun h => T.side h.1 h.2 = x) = s := fun s hs => Finset.ext fun h => by
    rw [← Finset.mem_coe (s := s), hs]
    simp [TriangleGluing.incidences, gluing]
  rcases T.gluing.ncard_incidences x with h1 | h2
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h1
    have hax : T.side a.1 a.2 = x := ha.superset (mem_singleton a)
    rw [hS {a} (by rw [Finset.coe_singleton]; exact ha.symm), Finset.sum_singleton,
      Finset.sum_singleton, if_pos (show T.gluing.IsBoundaryEdge x from h1),
      if_pos (show T.gluing.IsBoundaryEdge x from h1)]
    exact ⟨T.single_edge_ends hax, (T.single_edge_ends hax).trans (add_comm _ _)⟩
  · obtain ⟨a, b, hab, hx⟩ := Set.ncard_eq_two.1 h2
    have hax : T.side a.1 a.2 = x := hx.superset (mem_insert a _)
    have hbx : T.side b.1 b.2 = x := hx.superset (mem_insert_of_mem a rfl)
    have hb : ¬T.gluing.IsBoundaryEdge x := fun h => by
      rw [TriangleGluing.IsBoundaryEdge, TriangleGluing.incidences, h2] at h
      exact absurd h (by norm_num)
    rw [hS {a, b} (by rw [Finset.coe_insert, Finset.coe_singleton]; exact hx.symm),
      Finset.sum_pair hab, Finset.sum_pair hab]
    simp only [if_neg hb, add_zero]
    rw [T.single_edge_ends hax,
      T.face_vertex_eq_of_side_eq (p := b) (q := a) hab.symm (hbx.trans hax.symm),
      T.face_vertex_eq_of_side_eq (p := a) (q := b) hab (hax.trans hbx.symm)]
    exact ⟨rfl, add_comm _ _⟩

open Classical in
/-- At the last corner of a fan the ends before less those after count the ends at the vertex,
less two for the edge that the fan ends with. -/
theorem endsBalance_last {h : Fin T.numFaces × Fin 3}
    (hbd : T.gluing.IsBoundaryEdge (T.side h.1 h.2)) (x : Fin T.numEdges) :
    T.gluing.endsBalance x h =
      (Finsupp.single ((T.edge x).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge x).toFun 1) 1 :
        S.carrier →₀ ℤ) (T.face h.1 (stdTriangleVertex (h.2 + 1))) -
        if T.side h.1 h.2 = x then 2 else 0 := by
  set p := T.face h.1 (stdTriangleVertex (h.2 + 1))
  have hlast : ∀ e, ¬T.gluing.NextCorner h e := fun e he => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hbd
    exact he.2 ((ha.subset (show (e.1, e.2 + 1) ∈ T.gluing.incidences _ from he.1)).trans
      (ha.subset (show h ∈ T.gluing.incidences (T.side h.1 h.2) from rfl)).symm)
  have hA : T.gluing.endsAfter x h = if T.side h.1 h.2 = x then {h} else ∅ :=
    Finset.ext fun q => by
      simp only [TriangleGluing.endsAfter, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hq, hs⟩ => ?_, ?_⟩
      · rcases hq.cases_head with rfl | ⟨b, hb, -⟩
        · rw [if_pos (show T.side h.1 h.2 = x from hs)]
          exact Finset.mem_singleton_self _
        · exact absurd hb (hlast b)
      · split_ifs with hi <;> simp only [Finset.mem_singleton, Finset.notMem_empty,
          IsEmpty.forall_iff]
        rintro rfl
        exact ⟨.refl, hi⟩
  have hB : (T.gluing.endsBefore x h).card = ((Finset.univ.filter
      fun q : Fin T.numFaces × Fin 3 => T.side q.1 q.2 = x).filter
        fun q => T.face q.1 (stdTriangleVertex q.2) = p).card := by
    refine Finset.card_nbij' (fun q => (q.1, q.2 + 1)) (fun q => (q.1, q.2 - 1)) ?_ ?_
      (fun q _ => by simp) (fun q _ => by simp)
    · intro q hq
      simp only [TriangleGluing.endsBefore, Finset.coe_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq] at hq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
      exact ⟨hq.2, T.face_vertex_eq_of_reflTransGen hq.1⟩
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq] at hq
      simp only [TriangleGluing.endsBefore, Finset.coe_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq, sub_add_cancel]
      exact ⟨T.reflTransGen_last hlast (by simpa using hq.2), hq.1⟩
  have huniq : ∀ q, T.side q.1 q.2 = x → T.gluing.IsBoundaryEdge x →
      T.face q.1 (stdTriangleVertex (q.2 + 1)) = p → q = h := fun q hq hqb hp => by
    rcases (T.reflTransGen_last hlast hp).cases_head with e | ⟨b, hb', -⟩
    · exact e
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hqb
    exact absurd
      ((ha.subset (show (b.1, b.2 + 1) ∈ T.gluing.incidences x from hb'.1.trans hq)).trans
      (ha.subset (show q ∈ T.gluing.incidences x from hq)).symm) hb'.2
  rw [(T.edge_ends_eq_sum_sides x).1, Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply, apply_ite (fun f : S.carrier →₀ ℤ => f p), Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.single_apply, Finset.sum_add_distrib, Finset.sum_boole]
  rw [TriangleGluing.endsBalance, hA, hB]
  by_cases hx : T.side h.1 h.2 = x
  · subst hx
    rw [if_pos rfl, if_pos rfl, Finset.sum_eq_single_of_mem h (by simp) (fun q hq hne => ?_)]
    · simp [hbd, p]; ring
    · rw [if_pos hbd, if_neg fun hp => hne (huniq q (Finset.mem_filter.1 hq).2 hbd hp)]
  · rw [if_neg hx, if_neg hx, Finset.sum_eq_zero (fun q hq => ?_)]
    · simp
    · by_cases hxb : T.gluing.IsBoundaryEdge x
      · rw [if_pos hxb, if_neg fun hp => hx ?_]
        rw [← huniq q (Finset.mem_filter.1 hq).2 hxb hp]
        exact (Finset.mem_filter.1 hq).2
      · rw [if_neg hxb]

open Classical in
/-- At the first corner of a fan the ends before less those after are minus the ends at the vertex,
plus two for the edge that the fan begins with. -/
theorem endsBalance_first {h : Fin T.numFaces × Fin 3}
    (hbd : T.gluing.IsBoundaryEdge (T.side h.1 h.2)) (x : Fin T.numEdges) :
    T.gluing.endsBalance x (h.1, h.2 - 1) =
      (if T.side h.1 h.2 = x then 2 else 0) -
      (Finsupp.single ((T.edge x).toFun 0) (1 : ℤ) + Finsupp.single ((T.edge x).toFun 1) 1 :
        S.carrier →₀ ℤ) (T.face h.1 (stdTriangleVertex h.2)) := by
  set p := T.face h.1 (stdTriangleVertex h.2)
  have hside : T.side h.1 (h.2 - 1 + 1) = T.side h.1 h.2 := by rw [sub_add_cancel]
  have hfirst : ∀ e, ¬T.gluing.NextCorner e (h.1, h.2 - 1) := fun e he => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hbd
    refine he.2 ?_
    simp only [sub_add_cancel, Prod.mk.eta]
    exact (ha.subset (show h ∈ T.gluing.incidences (T.side h.1 h.2) from rfl)).trans
      (ha.subset (show e ∈ T.gluing.incidences (T.side h.1 h.2) from
        he.1.symm.trans hside)).symm
  have hB : T.gluing.endsBefore x (h.1, h.2 - 1) =
      if T.side h.1 h.2 = x then {(h.1, h.2 - 1)} else ∅ :=
    Finset.ext fun q => by
      simp only [TriangleGluing.endsBefore, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hq, hs⟩ => ?_, ?_⟩
      · rcases hq.cases_tail with e | ⟨b, -, hb⟩
        · subst e
          rw [if_pos (hside.symm.trans hs)]
          exact Finset.mem_singleton_self _
        · exact absurd hb (hfirst b)
      · split_ifs with hi <;> simp only [Finset.mem_singleton, Finset.notMem_empty,
          IsEmpty.forall_iff]
        rintro rfl
        exact ⟨.refl, hside.trans hi⟩
  have hA : (T.gluing.endsAfter x (h.1, h.2 - 1)).card = ((Finset.univ.filter
      fun q : Fin T.numFaces × Fin 3 => T.side q.1 q.2 = x).filter
        fun q => T.face q.1 (stdTriangleVertex (q.2 + 1)) = p).card := by
    refine Finset.card_nbij' id id ?_ ?_ (fun q _ => rfl) (fun q _ => rfl)
    · intro q hq
      simp only [TriangleGluing.endsAfter, Finset.coe_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq] at hq
      simp only [id, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq]
      exact ⟨hq.2, (T.face_vertex_eq_of_reflTransGen hq.1).symm.trans (by simp [p])⟩
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq] at hq
      simp only [id, TriangleGluing.endsAfter, Finset.coe_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq]
      exact ⟨T.reflTransGen_first hfirst (by simpa [p] using hq.2), hq.1⟩
  have huniq : ∀ q, T.side q.1 q.2 = x → T.gluing.IsBoundaryEdge x →
      T.face q.1 (stdTriangleVertex q.2) = p → q = h := fun q hq hqb hp => by
    have hr := T.reflTransGen_first hfirst (d := (q.1, q.2 - 1)) (by simpa [p] using hp)
    rcases hr.cases_tail with e | ⟨b, -, hb'⟩
    · simpa [Prod.ext_iff] using e
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hqb
    refine absurd ?_ hb'.2
    have hb₁ := hb'.1
    simp only [sub_add_cancel, Prod.mk.eta] at hb₁ ⊢
    exact (ha.subset (show q ∈ T.gluing.incidences x from hq)).trans
      (ha.subset (show b ∈ T.gluing.incidences x from hb₁.symm.trans hq)).symm
  rw [(T.edge_ends_eq_sum_sides x).2, Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply, apply_ite (fun f : S.carrier →₀ ℤ => f p), Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.single_apply, Finset.sum_add_distrib, Finset.sum_boole]
  rw [TriangleGluing.endsBalance, hB, hA]
  by_cases hx : T.side h.1 h.2 = x
  · subst hx
    rw [if_pos rfl, if_pos rfl, Finset.sum_eq_single_of_mem h (by simp) (fun q hq hne => ?_)]
    · simp [hbd, p]; ring
    · rw [if_pos hbd, if_neg fun hp => hne (huniq q (Finset.mem_filter.1 hq).2 hbd hp)]
  · rw [if_neg hx, if_neg hx, Finset.sum_eq_zero (fun q hq => ?_)]
    · simp
    · by_cases hxb : T.gluing.IsBoundaryEdge x
      · rw [if_pos hxb, if_neg fun hp => hx ?_]
        rw [← huniq q (Finset.mem_filter.1 hq).2 hxb hp]
        exact (Finset.mem_filter.1 hq).2
      · rw [if_neg hxb]

end Canon.IdealTriangulation
