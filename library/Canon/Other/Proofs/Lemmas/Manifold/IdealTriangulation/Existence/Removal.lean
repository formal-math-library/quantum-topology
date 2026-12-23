import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Replace
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.StarPolygon

/-!
# Removing an interior vertex

A vertex of the interior that is not to stay marked, with at least three corners and joined by an
edge to a point that is, is removed together with the faces at it: they fill a polygon, which is
cut again into a fan from that point.

## Main definitions

* `Canon.IdealTriangulation.IsRemovalSite`: what is kept while vertices are removed.

## Main results

* `Canon.IdealTriangulation.IsRemovalSite.exists_remove_interior`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {V : Finset S.carrier}

/-- Edges are loops only at points of `M`, and the vertex `v`, outside `M`, is joined to `M`. -/
structure IsRemovalSite (T : IdealTriangulation (S.withMarked V)) (M : Finset S.carrier)
    (v : S.carrier) : Prop where
  mem : v ∈ V
  notMem : v ∉ M
  loop : ∀ i, T.edge i 0 = T.edge i 1 → T.edge i 0 ∈ M
  adj : ∃ i, (T.edge i 0 = v ∧ T.edge i 1 ∈ M) ∨ (T.edge i 1 = v ∧ T.edge i 0 ∈ M)

section Sides

variable {S : MarkedSurface} {T : IdealTriangulation S} {v : S.carrier}

/-- The side opposite a corner has no end at its point. -/
lemma side_add_two_notMem_edgesAt (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    {c : Fin T.numFaces × Fin 3} (hc : T.cornerPoint c = v) :
    T.side c.1 (c.2 + 2) ∉ T.edgesAt v := by
  obtain ⟨h0, h2⟩ := vertex_ne_of_not_loop hloop hc
  have e : c.2 + 2 + 1 = c.2 := by rw [add_assoc]; exact add_zero _
  intro hm
  rcases T.edge_ends_eq c.1 (c.2 + 2) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [e] at b <;>
    rcases hm with h | h <;>
      first
        | exact h0 (b.symm.trans h)
        | exact h2 (a.symm.trans h)

/-- A face with a side that ends at a point has a corner there. -/
lemma exists_corner_of_side_mem {f : Fin T.numFaces} {n : Fin 3}
    (h : T.side f n ∈ T.edgesAt v) : ∃ m, T.cornerPoint (f, m) = v := by
  rcases T.edge_ends_eq f n with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with h | h
  · exact ⟨n - 1, by simpa [cornerPoint] using a.symm.trans h⟩
  · exact ⟨n, b.symm.trans h⟩
  · exact ⟨n, b.symm.trans h⟩
  · exact ⟨n - 1, by simpa [cornerPoint] using a.symm.trans h⟩

/-- The far end of an edge at the point of a run is the far end of a side at one of its corners. -/
lemma IsRunAt.exists_far_end {k : ℕ} {c : ℕ → Fin T.numFaces × Fin 3} (h : T.IsRunAt v k c)
    (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v) {i : Fin T.numEdges} {w : S.carrier}
    (hi : (T.edge i 0 = v ∧ T.edge i 1 = w) ∨ (T.edge i 1 = v ∧ T.edge i 0 = w)) :
    (∃ j < k, T.face (c j).1 (stdTriangleVertex (c j).2) = w) ∨
      T.face (c 0).1 (stdTriangleVertex ((c 0).2 + 2)) = w := by
  have hmem : i ∈ T.edgesAt v := hi.imp And.left And.left
  rw [h.edgesAt_eq] at hmem
  rcases hmem with rfl | ⟨j, hj, rfl⟩
  · refine .inr ?_
    obtain ⟨-, hne⟩ := vertex_ne_of_not_loop hloop (h.point 0 h.pos)
    have e : (c 0).2 + 1 + 1 = (c 0).2 + 2 := by rw [add_assoc]; rfl
    rcases T.edge_ends_eq (c 0).1 ((c 0).2 + 1) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [e] at b <;>
      rcases hi with ⟨p, q⟩ | ⟨p, q⟩ <;>
        first
          | exact absurd (b.symm.trans p) hne
          | exact b.symm.trans q
  · refine .inl ⟨j, hj, ?_⟩
    obtain ⟨hne, -⟩ := vertex_ne_of_not_loop hloop (h.point j hj)
    rcases T.edge_ends_eq (c j).1 (c j).2 with ⟨a, -⟩ | ⟨a, -⟩ <;>
      rcases hi with ⟨p, q⟩ | ⟨p, q⟩ <;>
        first
          | exact absurd (a.symm.trans p) hne
          | exact a.symm.trans q

end Sides

namespace IsRemovalSite

variable {T : IdealTriangulation (S.withMarked V)} {M : Finset S.carrier} {v : S.carrier}

lemma not_loop (h : T.IsRemovalSite M v) : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v :=
  fun i h0 h1 => h.notMem (h0 ▸ h.loop i (h0.trans h1.symm))

open scoped Classical in
lemma kept_ends {i : Fin T.numEdges} (hi : i ∉ T.edgesAt v) :
    T.edge i 0 ∈ V.erase v ∧ T.edge i 1 ∈ V.erase v :=
  ⟨Finset.mem_erase.2 ⟨fun e => hi (.inl e), (T.edge i).zero_mem⟩,
    Finset.mem_erase.2 ⟨fun e => hi (.inr e), (T.edge i).one_mem⟩⟩

open scoped Classical in
/-- An interior vertex with at least three corners is removed. -/
theorem exists_remove_interior (h : T.IsRemovalSite M v) (hi : v ∈ S.interior)
    (h3 : 3 ≤ (T.edgesAt v).ncard) :
    ∃ T' : IdealTriangulation (S.withMarked (V.erase v)),
      ∀ i, T'.edge i 0 = T'.edge i 1 → T'.edge i 0 ∈ M := by
  have hl := h.not_loop
  obtain ⟨k, c, hrun, hcyc⟩ := exists_run_of_mem_interior (T := T) h.mem hi hl
  rw [hrun.ncard_edgesAt_of_cycle hl hcyc] at h3
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 0 < m := by omega
  -- a corner after which the rim is at `M`
  obtain ⟨j₀, hw⟩ : ∃ j₀ : Fin (m + 2),
      T.face (c j₀).1 (stdTriangleVertex ((c j₀).2 + 2)) ∈ M := by
    obtain ⟨i, hi'⟩ := h.adj
    obtain ⟨w, hw, hiw⟩ : ∃ w ∈ M, (T.edge i 0 = v ∧ T.edge i 1 = w) ∨
        (T.edge i 1 = v ∧ T.edge i 0 = w) := by
      rcases hi' with ⟨a, b⟩ | ⟨a, b⟩
      exacts [⟨_, b, .inl ⟨a, rfl⟩⟩, ⟨_, b, .inr ⟨a, rfl⟩⟩]
    rcases hrun.exists_far_end hl hiw with ⟨j, hj, e⟩ | e
    · obtain ⟨l, hl', hnext⟩ : ∃ l < m + 2, T.gluing.NextCorner (c j) (c l) := by
        rcases (Nat.succ_le_of_lt hj).eq_or_lt with e' | e'
        · exact ⟨0, by omega, by rwa [show j = m + 2 - 1 by omega]⟩
        · exact ⟨j + 1, e', hrun.next j e'⟩
      refine ⟨⟨l, hl'⟩, ?_⟩
      have he := T.face_vertex_eq_of_side_eq (p := c j) (q := ((c l).1, (c l).2 + 1))
        hnext.2.symm hnext.1.symm
      rw [show (c l).2 + 1 + 1 = (c l).2 + 2 by rw [add_assoc]; rfl, e] at he
      exact he ▸ hw
    · exact ⟨0, e ▸ hw⟩
  have hβ : IsRimLoop (((m + 2 : ℕ)) : ℝ) (polygonRim ((m : ℝ) + 2)) := by
    push_cast
    exact isRimLoop_polygonRim (by simpa using hm)
  obtain ⟨H₁, h1c, h1i, h1im, h1mark, h1piece⟩ := hrun.exists_cyclePolygon hcyc hβ
  obtain ⟨H, hc, hHi, him, hmark, hpiece⟩ := exists_polygon_shift hm
    (isRimLoop_polygonRim (by simpa using hm)) h1c _ h1piece j₀.2
  let σ : Fin (m + 2) → Fin (m + 2) := fun p => p + j₀
  let r : Fin (m + 2) → Fin T.numFaces × Fin 3 := fun p => ((c (σ p)).1, (c (σ p)).2 + 2)
  have hr : ∀ p, T.side (r p).1 (r p).2 ∉ T.edgesAt v := fun p =>
    side_add_two_notMem_edgesAt hl (hrun.point _ (σ p).2)
  let F : Set (Fin T.numFaces) := (fun j => (c j).1) '' Iio (m + 2)
  have hD : (⋃ i ∈ T.edgesAt v, (T.edge i).inner) =
      ⋃ j < m + 2, (T.edge (T.side (c j).1 (c j).2)).inner := by
    have hmem : T.side (c 0).1 ((c 0).2 + 1) ∈
        (fun j => T.side (c j).1 (c j).2) '' Iio (m + 2) :=
      ⟨m + 2 - 1, by simp, hcyc.1.symm⟩
    rw [hrun.edgesAt_eq, insert_eq_of_mem hmem, biUnion_image]
    simp only [mem_Iio]
  obtain ⟨T', e, he, -, hchord⟩ := T.exists_replace_region (Finset.erase_subset v V) (κ := Empty)
    isEmptyElim (fun x => x.elim) F (T.edgesAt v) (fun i hi => kept_ends hi)
    (fun f hf n hn => by
      obtain ⟨l, hl'⟩ := exists_corner_of_side_mem hn
      obtain ⟨j, hj, e⟩ := hrun.all (f, l) hl'
      exact hf ⟨j, hj, congrArg Prod.fst e⟩)
    hm (fun p => .inl ⟨_, hr p⟩) hc (hHi h1i)
    (fun z hz => by
      obtain ⟨y, hy, he⟩ := him.subset (mem_image_of_mem H hz)
      rw [← he]
      rcases h1im.subset (mem_image_of_mem H₁ hy) with h' | h' | h'
      · exact h' ▸ hi
      · obtain ⟨j, -, w, hw, e⟩ := mem_iUnion₂.1 h'
        exact e ▸ T.face_mem_interior _ hw
      · obtain ⟨j, hj, hy'⟩ := mem_iUnion₂.1 h'
        refine ((T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_) hy'
        have hbd := (T.gluing_isBoundaryEdge_iff _).2 hb
        exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hi
          (hrun.point j hj ▸ (mem_boundary_of_isBoundaryEdge hbd).2))
    (by simp)
    (by
      rw [iUnion_of_empty, empty_union, him, h1im, hD, biUnion_image,
        show ((V : Set S.carrier) \ (V.erase v : Finset S.carrier)) = {v} by
          ext y; by_cases hy : y = v <;> simp [hy, h.mem]]
      simp only [mem_Iio, union_singleton])
    (fun p hp => by
      rw [hmark p hp]
      have hlt : (p + j₀) % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
      rw [h1mark _ hlt]
      exact Finset.mem_erase.2 ⟨(vertex_ne_of_not_loop hl (hrun.point _ hlt)).2,
        T.face_vertex_mem_marked _ _⟩)
    (fun p => by
      have := hpiece p p.2
      simpa [σ, r, Fin.val_add] using this)
    (fun i => by
      have key : {x : Fin T.numFaces × Fin 3 | x.1 ∈ F ∧ T.side x.1 x.2 = i} =
          r '' {p | (Sum.inl ⟨_, hr p⟩ : {i // i ∉ T.edgesAt v} ⊕ Empty) = .inl i} := by
        refine subset_antisymm ?_ ?_
        · rintro ⟨f, n⟩ ⟨⟨j, hj, rfl⟩, hx⟩
          have hcov : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
          have hmem := T.side_mem_edgesAt (c j)
          rw [hrun.point j hj] at hmem
          rcases hcov (c j).2 n with rfl | rfl | rfl
          · exact absurd (hx ▸ hmem.1) i.2
          · exact absurd (hx ▸ hmem.2) i.2
          · have e : σ (⟨j, hj⟩ - j₀) = ⟨j, hj⟩ := sub_add_cancel _ _
            refine ⟨⟨j, hj⟩ - j₀, congrArg Sum.inl (Subtype.ext ?_), ?_⟩
            · simpa [r, e] using hx
            · simp [r, e]
        · rintro _ ⟨p, hp, rfl⟩
          exact ⟨⟨σ p, (σ p).2, rfl⟩, congrArg Subtype.val (Sum.inl.inj hp)⟩
      rw [key, InjOn.ncard_image fun p _ q _ e => ?_]
      exact add_right_cancel (Fin.ext (hrun.inj _ (σ p).2 _ (σ q).2 (congrArg Prod.fst e :)) :
        σ p = σ q))
    (fun x => x.elim)
  refine ⟨T', fun x hx => ?_⟩
  obtain ⟨(i | x) | q, rfl⟩ := e.surjective x
  · rw [he] at hx ⊢
    exact h.loop i.1 hx
  · exact x.elim
  · rw [(hchord q).1]
    have h0 := hmark 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h0
    rw [h0, zero_add, Nat.mod_eq_of_lt j₀.2, h1mark _ j₀.2]
    exact hw

end IsRemovalSite

end Canon.IdealTriangulation

end
