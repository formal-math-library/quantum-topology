import Canon.Other.Proofs.Lemmas.Manifold.Boundary.ArcMerge
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Removal

/-!
# Removing a vertex of the boundary

A vertex of the boundary that is not to stay marked, with at least three edges and joined to a
point that is, is removed together with the faces at it and its two boundary edges, which become
one boundary edge: they fill a polygon, which is cut again into a fan from that point.

## Main results

* `Canon.IdealTriangulation.IsRemovalSite.exists_remove_boundary`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- The side between two consecutive corners is an inner edge. -/
lemma isInterior_of_nextCorner {a b : Fin T.numFaces × Fin 3} (h : T.gluing.NextCorner a b) :
    (T.edge (T.side a.1 a.2)).IsInterior :=
  (T.edge _).isInterior_or_isBoundary.resolve_right fun hb =>
    (TriangleGluing.not_isBoundarySide_of_nextCorner h).2 ((T.gluing_isBoundaryEdge_iff _).2 hb)

end IdealTriangulation

namespace IdealTriangulation.IsRemovalSite

variable {S : MarkedSurface} {V : Finset S.carrier} {T : IdealTriangulation (S.withMarked V)}
  {M : Finset S.carrier} {v : S.carrier}

open scoped Classical in
/-- Two different boundary edges at a vertex make one boundary edge when it is no longer marked,
and this is a loop only at a point of `M`. -/
lemma exists_merged_arc (h : T.IsRemovalSite M v) (hM : M ⊆ V) (hv : v ∈ S.boundary)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ M, p ∈ connectedComponentIn S.boundary x)
    {i j : Fin T.numEdges} (hij : i ≠ j) (hi : i ∈ T.edgesAt v) (hj : j ∈ T.edgesAt v)
    (hib : (T.edge i).IsBoundary) (hjb : (T.edge j).IsBoundary) :
    ∃ a : IdealArc (S.withMarked (V.erase v)),
      a.inner = insert v ((T.edge j).inner ∪ (T.edge i).inner) ∧
        (a 0 = a 1 → a 0 ∈ M) := by
  have hloop := h.not_loop
  have hend : ∀ l ∈ T.edgesAt v, ∃ x, x ≠ v ∧
      (T.edge l 0 = x ∧ T.edge l 1 = v ∨ T.edge l 0 = v ∧ T.edge l 1 = x) := by
    rintro l (e | e)
    exacts [⟨_, hloop l e, .inr ⟨e, rfl⟩⟩, ⟨_, fun e' => hloop l e' e, .inl ⟨rfl, e⟩⟩]
  obtain ⟨x, hxv, hx⟩ := hend i hi
  obtain ⟨y, hyv, hy⟩ := hend j hj
  obtain ⟨a, hain, ha0, ha1, hcirc⟩ := MarkedSurface.exists_boundary_arc_merge
    (S := S.withMarked V) (T.edge i) (T.edge j) hib hjb (T.edge_disjoint hij) hx hy hxv hyv
  refine ⟨a, hain.trans ?_, fun hl => ?_⟩
  · ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    tauto
  rw [ha0] at hl ⊢
  rw [ha1] at hl
  obtain ⟨p, hp, hpc⟩ := hb v hv
  have hnm : ∀ l, p ∉ (T.edge l).inner := fun l ⟨t, ht, e⟩ =>
    (T.edge l).notMem_marked t ht (e ▸ hM hp)
  rcases (hcirc hl).subset hpc with (q | q) | q | q
  · exact absurd q (hnm i)
  · exact absurd q (hnm j)
  · exact absurd (q ▸ hp) h.notMem
  · exact q ▸ hp

open scoped Classical in
/-- A boundary vertex with at least three edges is removed. -/
theorem exists_remove_boundary (h : T.IsRemovalSite M v) (hM : M ⊆ V)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ M, p ∈ connectedComponentIn S.boundary x)
    (hv : v ∈ S.boundary) (h3 : 3 ≤ (T.edgesAt v).ncard) :
    ∃ T' : IdealTriangulation (S.withMarked (V.erase v)),
      ∀ i, T'.edge i 0 = T'.edge i 1 → T'.edge i 0 ∈ M := by
  have hl := h.not_loop
  obtain ⟨k, c, hrun, hfirst, hlast⟩ := exists_run_of_mem_boundary (T := T) h.mem hv hl
  rw [hrun.ncard_edgesAt_of_fan hl hfirst] at h3
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 0 < m := by omega
  -- the two boundary edges and the edge that replaces them
  set ia := T.side (c 0).1 ((c 0).2 + 1)
  set ib := T.side (c m).1 (c m).2
  have hia : ia ∈ T.edgesAt v := hrun.point 0 hrun.pos ▸ (T.side_mem_edgesAt _).2
  have hib : ib ∈ T.edgesAt v := hrun.point m (by omega) ▸ (T.side_mem_edgesAt _).1
  have hab : ia ≠ ib := fun e => hfirst (c m) ⟨e, fun e' => by
    obtain rfl : 0 = m := hrun.inj 0 hrun.pos m (by omega) (congrArg Prod.fst e' :)
    omega⟩
  have hiab : (T.edge ia).IsBoundary :=
    (T.gluing_isBoundaryEdge_iff _).1 (isBoundaryEdge_before_first hfirst)
  have hibb : (T.edge ib).IsBoundary :=
    (T.gluing_isBoundaryEdge_iff _).1 (isBoundaryEdge_after_last (by simpa using hlast))
  obtain ⟨a, hain, haM⟩ := h.exists_merged_arc hM hv hb hab hia hib hiab hibb
  -- the polygon
  have hβ : IsRimLoop (((m + 1 : ℕ) : ℝ) + 1) (polygonRim ((m : ℝ) + 2)) := by
    rw [show (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 by push_cast; ring]
    exact isRimLoop_polygonRim (by simpa using hm)
  obtain ⟨H₁, h1c, h1i, h1im, h1mark, h1markL, h1piece, h1pieceL⟩ :=
    hrun.exists_fanPolygon hfirst hβ
  simp only [show m + 1 - 1 = m from rfl] at h1markL h1pieceL
  let E : ℕ → Set S.carrier := fun j => if j < m + 1
    then (T.edge (T.side (c j).1 ((c j).2 + 2))).inner
    else insert v ((T.edge ib).inner ∪ (T.edge ia).inner)
  have hE : ∀ j < m + 2, BijOn (fun t => H₁ (polygonRim ((m : ℝ) + 2) t))
      (Ioo (j : ℝ) (j + 1)) (E j) := fun j hj => by
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj'
    · simpa [E] using h1pieceL
    · simp only [E, if_pos hj']
      exact h1piece j hj'
  -- a corner of the polygon in `M`
  obtain ⟨s, hs⟩ : ∃ s : Fin (m + 2), H₁ (polygonRim ((m : ℝ) + 2) ((s : ℕ) : ℝ)) ∈ M := by
    obtain ⟨i, hi'⟩ := h.adj
    obtain ⟨w, hw, hiw⟩ : ∃ w ∈ M, (T.edge i 0 = v ∧ T.edge i 1 = w) ∨
        (T.edge i 1 = v ∧ T.edge i 0 = w) := by
      rcases hi' with ⟨a, b⟩ | ⟨a, b⟩
      exacts [⟨_, b, .inl ⟨a, rfl⟩⟩, ⟨_, b, .inr ⟨a, rfl⟩⟩]
    rcases hrun.exists_far_end hl hiw with ⟨j, hj, e⟩ | e
    · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj'
      · exact ⟨⟨j + 1, by omega⟩, by rw [h1markL, e]; exact hw⟩
      · refine ⟨⟨j + 1, by omega⟩, ?_⟩
        have he := T.face_vertex_eq_of_side_eq (p := c j)
          (q := ((c (j + 1)).1, (c (j + 1)).2 + 1)) (hrun.next j (by omega)).2.symm
          (hrun.next j (by omega)).1.symm
        rw [show (c (j + 1)).2 + 1 + 1 = (c (j + 1)).2 + 2 by rw [add_assoc]; rfl, e] at he
        rw [h1mark (j + 1) (by omega), ← he]
        exact hw
    · refine ⟨0, ?_⟩
      rw [Fin.val_zero, h1mark 0 hrun.pos, e]
      exact hw
  obtain ⟨H, hc, hHi, him, hmark, hpiece⟩ := exists_polygon_shift hm
    (isRimLoop_polygonRim (by simpa using hm)) h1c E hE s.2
  let σ : Fin (m + 2) → Fin (m + 2) := fun p => p + s
  let r : Fin (m + 2) → Fin T.numFaces × Fin 3 := fun p => ((c (σ p)).1, (c (σ p)).2 + 2)
  have hr : ∀ p : Fin (m + 2), (σ p : ℕ) < m + 1 → T.side (r p).1 (r p).2 ∉ T.edgesAt v :=
    fun p hp => side_add_two_notMem_edgesAt hl (hrun.point _ hp)
  let rim : Fin (m + 2) → {i // i ∉ T.edgesAt v} ⊕ Unit := fun p =>
    if hp : (σ p : ℕ) < m + 1 then .inl ⟨_, hr p hp⟩ else .inr ()
  let F : Set (Fin T.numFaces) := (fun j => (c j).1) '' Iio (m + 1)
  have haint : a.inner ⊆ S.boundary := by
    rw [hain]
    exact insert_subset hv (union_subset hibb hiab)
  have hH1int : H₁ '' stdTriangleInterior ⊆ S.interior := by
    rw [h1im]
    refine union_subset (iUnion₂_subset fun j _ => ?_) (iUnion₂_subset fun j hj => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact T.face_mem_interior _ hz
    · exact isInterior_of_nextCorner (hrun.next j hj)
  obtain ⟨T', e, he, henew, hchord⟩ := T.exists_replace_region (Finset.erase_subset v V)
    (κ := Unit) (fun _ => a) (fun x y hxy => absurd (Subsingleton.elim x y) hxy) F (T.edgesAt v)
    (fun i hi => kept_ends hi)
    (fun f hf n hn => by
      obtain ⟨l, hl'⟩ := exists_corner_of_side_mem hn
      obtain ⟨j, hj, e⟩ := hrun.all (f, l) hl'
      exact hf ⟨j, hj, congrArg Prod.fst e⟩)
    hm rim hc (hHi h1i) (fun z hz => hH1int (him ▸ mem_image_of_mem H hz))
    (by
      rw [him, iUnion_const]
      exact disjoint_of_subset haint hH1int
        ((𝓡∂ 2).disjoint_interior_boundary (M := S.carrier)).symm)
    (by
      have hD : (⋃ i ∈ T.edgesAt v, (T.edge i).inner) = (T.edge ia).inner ∪
          ((T.edge ib).inner ∪
            ⋃ j ∈ {j | j + 1 < m + 1}, (T.edge (T.side (c j).1 (c j).2)).inner) := by
        rw [hrun.edgesAt_eq, biUnion_insert, biUnion_image,
          show Iio (m + 1) = insert m {j | j + 1 < m + 1} by ext; simp; omega, biUnion_insert]
      rw [iUnion_const, him, h1im, hain, hD, biUnion_image,
        show ((V : Set S.carrier) \ (V.erase v : Finset S.carrier)) = {v} by
          ext y; by_cases hy : y = v <;> simp [hy, h.mem]]
      simp only [mem_Iio]
      ext y
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto)
    (fun p hp => by
      rw [hmark p hp]
      have hlt : (p + s) % (m + 2) < m + 2 := Nat.mod_lt _ (by omega)
      rcases (Nat.lt_succ_iff.1 hlt).eq_or_lt with e | e
      · rw [e, h1markL]
        exact Finset.mem_erase.2 ⟨(vertex_ne_of_not_loop hl (hrun.point m (by omega))).1,
          T.face_vertex_mem_marked _ _⟩
      · rw [h1mark _ e]
        exact Finset.mem_erase.2 ⟨(vertex_ne_of_not_loop hl (hrun.point _ e)).2,
          T.face_vertex_mem_marked _ _⟩)
    (fun p => by
      have hb' := hpiece p p.2
      have hσ : ((p : ℕ) + s) % (m + 2) = σ p := (Fin.val_add p s).symm
      rw [hσ] at hb'
      by_cases hp : (σ p : ℕ) < m + 1
      · simp only [rim, dif_pos hp, Sum.elim_inl, r]
        simp only [E, if_pos hp] at hb'
        exact hb'
      · simp only [rim, dif_neg hp, Sum.elim_inr, hain]
        simp only [E, if_neg hp] at hb'
        exact hb')
    (fun i => by
      have key : {x : Fin T.numFaces × Fin 3 | x.1 ∈ F ∧ T.side x.1 x.2 = i} =
          r '' {p | rim p = .inl i} := by
        refine subset_antisymm ?_ ?_
        · rintro ⟨f, n⟩ ⟨⟨j, hj, rfl⟩, hx⟩
          have hcov : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
          have hmem := T.side_mem_edgesAt (c j)
          rw [hrun.point j hj] at hmem
          rcases hcov (c j).2 n with rfl | rfl | rfl
          · exact absurd (hx ▸ hmem.1) i.2
          · exact absurd (hx ▸ hmem.2) i.2
          · have hj2 : j < m + 2 := (Nat.lt_succ_self _).trans' hj
            have e : σ (⟨j, hj2⟩ - s) = ⟨j, hj2⟩ := sub_add_cancel _ _
            refine ⟨⟨j, hj2⟩ - s, ?_, by simp [r, e]⟩
            have : (σ (⟨j, hj2⟩ - s) : ℕ) < m + 1 := by rw [e]; exact hj
            simp only [mem_ofPred_eq, rim, dif_pos this]
            exact congrArg Sum.inl (Subtype.ext (by simpa [r, e] using hx))
        · rintro _ ⟨p, hp, rfl⟩
          simp only [mem_ofPred_eq, rim] at hp
          split_ifs at hp with hlt
          exact ⟨⟨σ p, hlt, rfl⟩, congrArg Subtype.val (Sum.inl.inj hp)⟩
      rw [key, InjOn.ncard_image fun p hp q hq e => ?_]
      simp only [mem_ofPred_eq, rim] at hp hq
      split_ifs at hp hq with hlp hlq
      exact add_right_cancel (Fin.ext (hrun.inj _ hlp _ hlq (congrArg Prod.fst e :)) : σ p = σ q))
    (fun x => ⟨fun _ => by
        have : {p | rim p = Sum.inr x} = {Fin.last (m + 1) - s} := by
          ext p
          simp only [mem_ofPred_eq, rim, mem_singleton_iff]
          constructor
          · intro hp
            split_ifs at hp with hlt
            exact eq_sub_of_add_eq (Fin.ext (by simp only [Fin.val_last]; omega) : σ p = _)
          · rintro rfl
            simp [σ]
        rw [this, ncard_singleton],
      fun hI => by
        have h2 : a.inner.Nonempty := hain ▸ insert_nonempty _ _
        exact absurd (haint h2.some_mem) (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
          (hI h2.some_mem))⟩)
  refine ⟨T', fun x hx => ?_⟩
  obtain ⟨(i | x) | q, rfl⟩ := e.surjective x
  · rw [he] at hx ⊢
    exact h.loop i.1 hx
  · rw [henew] at hx ⊢
    exact haM hx
  · rw [(hchord q).1]
    have h0 := hmark 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h0
    rw [h0, zero_add, Nat.mod_eq_of_lt s.2]
    exact hs

end IdealTriangulation.IsRemovalSite

end Canon
