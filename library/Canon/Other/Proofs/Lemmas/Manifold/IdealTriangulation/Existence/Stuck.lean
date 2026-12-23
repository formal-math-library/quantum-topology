import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Exceptional
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Raise

/-!
# Vertices of small valence that cannot be raised

A vertex to be removed with at most two edges either gets one more edge by an exchange, or its
faces make up a whole component: a disc whose rim is in the boundary, or a sphere of two faces
glued along their three sides.

## Main definitions

* `Canon.MarkedSurface.HasExceptionalComponent`: a sphere or a disc with at most two marked points.

## Main results

* `Canon.IdealTriangulation.IsRunAt.nonempty_homeomorph_closedBall_of_rim`: the disc.
* `Canon.IdealTriangulation.IsRemovalSite.exists_raise_or_exceptional`
-/

noncomputable section

open scoped Manifold
open Set Metric Function

namespace Canon

/-- A component is a sphere with at most two marked points, or a disc with at most two marked
points, all of them on its boundary. -/
def MarkedSurface.HasExceptionalComponent (S : MarkedSurface) : Prop :=
  ∃ x, (Nonempty (connectedComponent x ≃ₜ TwoSphere) ∧ connectedComponent x ⊆ S.interior ∧
      ((S.marked : Set S.carrier) ∩ connectedComponent x).ncard ≤ 2) ∨
    (Nonempty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
      (S.marked : Set S.carrier) ∩ connectedComponent x ⊆ S.boundary ∧
      ((S.marked : Set S.carrier) ∩ connectedComponent x).ncard ≤ 2)

namespace IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {v : S.carrier} {k : ℕ}
  {c : ℕ → Fin T.numFaces × Fin 3}

private lemma fin_three_cases : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide

/-- A side on a boundary edge is the only one there. -/
lemma eq_of_isBoundaryEdge_of_side_eq {p q : Fin T.numFaces × Fin 3}
    (h : T.gluing.IsBoundaryEdge (T.side p.1 p.2)) (e : T.side q.1 q.2 = T.side p.1 p.2) :
    q = p := by
  by_contra hne
  exact TriangleGluing.not_isBoundarySide_of_side_eq (G := T.gluing) e.symm (Ne.symm hne) h

/-- **A closed run whose rim is in the boundary is a component, a disc.** Its marked points are
the vertex and the far ends, which lie on the boundary. -/
theorem IsRunAt.nonempty_homeomorph_closedBall_of_rim (h : T.IsRunAt v k c)
    (hloop : ∀ i, T.edge i 0 = v → T.edge i 1 ≠ v)
    (hcyc : T.gluing.NextCorner (c (k - 1)) (c 0))
    (hrim : ∀ j < k, T.gluing.IsBoundaryEdge (T.side (c j).1 ((c j).2 + 2))) :
    Nonempty (connectedComponent v ≃ₜ closedBall (0 : ℂ) 1) ∧
      connectedComponent v ∩ S.marked ⊆
        insert v ((fun j => T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))) '' Iio k) ∧
      (fun j => T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))) '' Iio k ⊆ S.boundary := by
  set far := fun j => T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))
  have h12 : ∀ n : Fin 3, n + 1 + 1 = n + 2 := by decide
  have hfarm : ∀ j, far j ∈ S.marked := fun j => T.face_vertex_mem_marked _ _
  have hfarv : ∀ j < k, far j ≠ v := fun j hj =>
    (vertex_ne_of_not_loop hloop (h.point j hj)).2
  have hnotAt : ∀ j < k, T.side (c j).1 ((c j).2 + 2) ∉ T.edgesAt v := fun j hj =>
    side_add_two_notMem_edgesAt hloop (h.point j hj)
  have hat : T.edgesAt v = (fun j => T.side (c j).1 (c j).2) '' Iio k := by
    rw [h.edgesAt_eq, insert_eq_of_mem]
    exact ⟨k - 1, show k - 1 < k by have := h.pos; omega, hcyc.1.symm⟩
  have hrimeq : ∀ i < k, ∀ j < k,
      T.side (c i).1 ((c i).2 + 2) = T.side (c j).1 ((c j).2 + 2) → i = j := fun i hi j hj e =>
    h.inj i hi j hj
      (congrArg Prod.fst (eq_of_isBoundaryEdge_of_side_eq (p := ((c j).1, (c j).2 + 2))
        (q := ((c i).1, (c i).2 + 2)) (hrim j hj) e) :)
  -- the corners at the far ends before which the rim lies are first
  have hfarinj : ∀ i < k, ∀ j < k, far i = far j → i = j := by
    intro i hi j hj e
    have hfirst : ∀ l < k, ∀ d, ¬T.gluing.NextCorner d ((c l).1, (c l).2 + 1) := fun l hl d hd => by
      have hd1 : T.side (c l).1 ((c l).2 + 1 + 1) = T.side d.1 d.2 := hd.1
      rw [h12] at hd1
      exact hd.2 ((eq_of_isBoundaryEdge_of_side_eq (p := ((c l).1, (c l).2 + 2)) (hrim l hl)
        hd1.symm).trans (by rw [← h12])).symm
    rcases (T.reflTransGen_first (c := ((c i).1, (c i).2 + 1)) (d := ((c j).1, (c j).2 + 1))
      (hfirst i hi) (by simpa [h12] using e.symm)).cases_tail with e' | ⟨b, -, hb⟩
    · exact (h.inj j hj i hi (congrArg Prod.fst e' :)).symm
    · exact absurd hb (hfirst j hj b)
  -- the disc
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  have hβ : IsRimLoop (k : ℝ) (polygonRim 3 ∘ fun t : ℝ => 3 / (k : ℝ) * t) :=
    (isRimLoop_polygonRim (by norm_num)).comp hk (continuous_const_mul _).continuousOn
      (fun s _ t _ hst => mul_lt_mul_of_pos_left hst (by positivity)) (by simp)
      (by field_simp)
  generalize polygonRim 3 ∘ (fun t : ℝ => 3 / (k : ℝ) * t) = β at hβ
  obtain ⟨H, hHc, hHi, hHim, hmark, hpiece⟩ := h.exists_cyclePolygon hcyc hβ
  have key : ∀ t ∈ Ico (0 : ℝ) k, ∃ j < k, (t = j ∧ H (β t) = far j) ∨
      (t ∈ Ioo (j : ℝ) (j + 1) ∧
        H (β t) ∈ (T.edge (T.side (c j).1 ((c j).2 + 2))).inner) := fun t ht => by
    refine ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2, ?_⟩
    rcases (Nat.floor_le ht.1).eq_or_lt with e | e
    · exact .inl ⟨e.symm,
        (congrArg (H ∘ β) e).symm.trans (hmark _ ((Nat.floor_lt ht.1).2 ht.2))⟩
    · exact .inr ⟨⟨e, Nat.lt_floor_add_one t⟩,
        (hpiece _ ((Nat.floor_lt ht.1).2 ht.2)).mapsTo ⟨e, Nat.lt_floor_add_one t⟩⟩
  have hR : ∀ x ∈ H '' (stdTriangle \ stdTriangleInterior), ∃ j < k,
      x = far j ∨ x ∈ (T.edge (T.side (c j).1 ((c j).2 + 2))).inner := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hβ.exists_eq hz
    obtain ⟨j, hj, ⟨-, e⟩ | ⟨-, e⟩⟩ := key t ht
    exacts [⟨j, hj, .inl e⟩, ⟨j, hj, .inr e⟩]
  have hnm : ∀ (i : Fin T.numEdges) {x}, x ∈ (T.edge i).inner → x ∉ S.marked := by
    rintro i _ ⟨t, ht, rfl⟩
    exact (T.edge i).notMem_marked t ht
  have hinj : InjOn H stdTriangle := by
    refine injOn_stdTriangle_of_rim hβ hHi (fun s hs t ht e => ?_) ?_
    · obtain ⟨i, hi, ⟨hsi, ei⟩ | ⟨hsi, ei⟩⟩ := key s hs <;>
        obtain ⟨j, hj, ⟨htj, ej⟩ | ⟨htj, ej⟩⟩ := key t ht <;> rw [comp_apply, comp_apply] at e
      · rw [hsi, htj, hfarinj i hi j hj (ei.symm.trans (e.trans ej))]
      · exact absurd (ei ▸ hfarm i) (hnm _ (e ▸ ej))
      · exact absurd (ej ▸ hfarm j) (hnm _ (e ▸ ei))
      · have hij : i = j := hrimeq i hi j hj (by_contra fun hne =>
          disjoint_left.1 (T.edge_disjoint hne) ei (e ▸ ej))
        exact (hpiece i hi).injOn hsi (hij ▸ htj) e
    · rw [disjoint_left, hHim]
      intro x hx hx'
      obtain ⟨j, hj, hxj⟩ := hR x hx
      rcases hx' with e | hx' | hx'
      · rcases hxj with e' | e'
        exacts [hfarv j hj (e' ▸ e), hnm _ e' (e ▸ h.point 0 h.pos ▸ T.face_vertex_mem_marked _ _)]
      · obtain ⟨l, -, z, hz, e⟩ := mem_iUnion₂.1 hx'
        rcases hxj with e' | e'
        exacts [T.notMem_marked _ z hz (e ▸ e' ▸ hfarm j),
          disjoint_left.1 (T.edge_face_disjoint _ _) e' ⟨z, hz, e⟩]
      · obtain ⟨l, hl, hx'⟩ := mem_iUnion₂.1 hx'
        rcases hxj with e' | e'
        · exact hnm _ hx' (e' ▸ hfarm j)
        · refine disjoint_left.1 (T.edge_disjoint fun ee => hnotAt j hj ?_) e' hx'
          rw [ee, hat]
          exact ⟨l, hl, rfl⟩
  -- the faces at the vertex are closed under gluing
  set F : Set (Fin T.numFaces) := (fun j => (c j).1) '' Iio k
  have hF : ∀ p q : Fin T.numFaces × Fin 3,
      T.side p.1 p.2 = T.side q.1 q.2 → p.1 ∈ F → q.1 ∈ F := by
    rintro ⟨_, n⟩ q e ⟨j, hj, rfl⟩
    have hat' : ∀ m, T.side q.1 q.2 = T.side (c j).1 m → T.side (c j).1 m ∈ T.edgesAt v →
        q.1 ∈ F := fun m em hm => by
      obtain ⟨l, hl⟩ := exists_corner_of_side_mem (f := q.1) (n := q.2) (em ▸ hm)
      obtain ⟨i, hi, ei⟩ := h.all _ hl
      exact ⟨i, hi, (congrArg Prod.fst ei :)⟩
    have hmem := T.side_mem_edgesAt (c j)
    rw [h.point j hj] at hmem
    rcases fin_three_cases (c j).2 n with rfl | rfl | rfl
    · exact hat' _ e.symm hmem.1
    · exact hat' _ e.symm hmem.2
    · exact ⟨j, hj, (congrArg Prod.fst
        (eq_of_isBoundaryEdge_of_side_eq (p := ((c j).1, (c j).2 + 2)) (hrim j hj) e.symm)).symm⟩
  have hHT : H '' stdTriangle = ⋃ f ∈ F, T.face f '' stdTriangle := by
    have hsplit : H '' stdTriangle = H '' stdTriangleInterior ∪
        H '' (stdTriangle \ stdTriangleInterior) := by
      rw [← image_union, union_sdiff_cancel stdTriangleInterior_subset]
    have hface : ∀ {j}, j < k → ∀ {x}, x ∈ T.face (c j).1 '' stdTriangle →
        x ∈ ⋃ f ∈ F, T.face f '' stdTriangle := fun hj _ hx =>
      mem_biUnion ⟨_, hj, rfl⟩ hx
    have hside : ∀ j n, (T.edge (T.side (c j).1 n)).inner ⊆ T.face (c j).1 '' stdTriangle :=
      fun j n x hx => by
        obtain ⟨z, hz, e⟩ := (T.face_side (c j).1 n).surjOn hx
        exact ⟨z, stdTriangleSide_subset n hz, e⟩
    refine subset_antisymm ?_ ?_
    · rw [hsplit, hHim]
      rintro x ((e | hx | hx) | hx)
      · exact hface h.pos (e ▸ h.point 0 h.pos ▸ mem_image_of_mem _ (stdTriangleVertex_mem _))
      · obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
        exact hface hl (image_mono stdTriangleInterior_subset hx)
      · obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
        exact hface hl (hside l _ hx)
      · obtain ⟨j, hj, rfl | e⟩ := hR x hx
        exacts [hface hj (mem_image_of_mem _ (stdTriangleVertex_mem _)), hface hj (hside j _ e)]
    · rintro x hx
      obtain ⟨f, ⟨j, hj, rfl⟩, z, hz, rfl⟩ := mem_iUnion₂.1 hx
      have hfar' : ∀ l < k, far l ∈ H '' stdTriangle := fun l hl =>
        ⟨β l, (hβ.mem ⟨l.cast_nonneg, Nat.cast_le.2 hl.le⟩).1, hmark l hl⟩
      rcases mem_stdTriangle_cases hz with hz' | ⟨n, hn⟩ | ⟨n, rfl⟩
      · rw [hsplit, hHim]
        exact .inl (.inr (.inl (mem_iUnion₂.2 ⟨j, hj, z, hz', rfl⟩)))
      · have hx' := (T.face_side (c j).1 n).mapsTo hn
        rcases fin_three_cases (c j).2 n with rfl | rfl | rfl
        on_goal 3 =>
          obtain ⟨t, ht, e⟩ := (hpiece j hj).surjOn hx'
          exact ⟨β t, (hβ.mem ⟨by linarith [ht.1, j.cast_nonneg (α := ℝ)],
            ht.2.le.trans (by exact_mod_cast hj)⟩).1, e⟩
        all_goals
          rw [hsplit, hHim]
          refine .inl (.inr (.inr ?_))
          have hm := T.side_mem_edgesAt (c j)
          rw [h.point j hj, hat] at hm
        · exact mem_iUnion₂.2 ⟨j, hj, hx'⟩
        · obtain ⟨l, hl, e⟩ := hm.2
          exact mem_iUnion₂.2 ⟨l, hl, (show T.side (c l).1 (c l).2 = _ from e) ▸ hx'⟩
      · rcases fin_three_cases (c j).2 n with rfl | rfl | rfl
        · obtain ⟨l, hl, hnext⟩ : ∃ l < k, T.gluing.NextCorner (c j) (c l) := by
            rcases (Nat.succ_le_of_lt hj).eq_or_lt with e' | e'
            · exact ⟨0, h.pos, by rwa [show j = k - 1 by omega]⟩
            · exact ⟨j + 1, e', h.next j e'⟩
          have he := T.face_vertex_eq_of_side_eq (p := c j) (q := ((c l).1, (c l).2 + 1))
            hnext.2.symm hnext.1.symm
          rw [h12] at he
          exact he ▸ hfar' l hl
        · rw [hsplit, hHim]
          exact .inl (.inl (h.point j hj))
        · exact hfar' j hj
  have hv : v ∈ ⋃ f ∈ F, T.face f '' stdTriangle :=
    mem_biUnion ⟨0, h.pos, rfl⟩ (h.point 0 h.pos ▸ mem_image_of_mem _ (stdTriangleVertex_mem _))
  have hA := T.connectedComponent_eq_faces hF hv
    (hHT ▸ convex_stdTriangle.isPreconnected.image _ hHc)
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, ← hHT]
    exact nonempty_homeomorph_closedBall_of_injOn hHc hinj
  · rw [hA, ← hHT]
    rintro x ⟨⟨z, hz, rfl⟩, hm⟩
    by_cases hzi : z ∈ stdTriangleInterior
    · rcases hHim.subset (mem_image_of_mem H hzi) with e | hx | hx
      · exact .inl e
      · obtain ⟨l, -, w, hw, e⟩ := mem_iUnion₂.1 hx
        exact absurd (e ▸ hm) (T.notMem_marked _ w hw)
      · obtain ⟨l, -, hx⟩ := mem_iUnion₂.1 hx
        exact absurd hm (hnm _ hx)
    · obtain ⟨j, hj, e | e⟩ := hR _ ⟨z, ⟨hz, hzi⟩, rfl⟩
      exacts [.inr ⟨j, hj, e.symm⟩, absurd hm (hnm _ e)]
  · rintro _ ⟨j, hj, rfl⟩
    exact (mem_boundary_of_isBoundaryEdge (hrim j hj)).1

namespace IsRemovalSite

variable {V : Finset S.carrier} {T : IdealTriangulation (S.withMarked V)} {v : S.carrier}

/-- A vertex to be removed with at most two edges gets one more, or there is an exceptional
component. -/
theorem exists_raise_or_exceptional (h : T.IsRemovalSite S.marked v) (hM : S.marked ⊆ V)
    (h2 : (T.edgesAt v).ncard ≤ 2) :
    (∃ T' : IdealTriangulation (S.withMarked V),
      T'.IsRemovalSite S.marked v ∧ (T'.edgesAt v).ncard = (T.edgesAt v).ncard + 1) ∨
      S.HasExceptionalComponent := by
  have hl := h.not_loop
  have hne : ∀ {x}, x ∈ S.marked → x ≠ v := fun hx e => h.notMem (e ▸ hx)
  by_cases hi : v ∈ S.interior
  · obtain ⟨k, c, hrun, hcyc⟩ := exists_run_of_mem_interior (T := T) h.mem hi hl
    rw [hrun.ncard_edgesAt_of_cycle hl hcyc] at h2
    let far := fun j => T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))
    by_cases hsame : k = 2 ∧ T.side (c 0).1 ((c 0).2 + 2) = T.side (c 1).1 ((c 1).2 + 2)
    · -- two faces glued along all three sides
      obtain ⟨rfl, hsame⟩ := hsame
      right
      have hnot := side_add_two_notMem_edgesAt hl (hrun.point 0 two_pos)
      have hmem := T.side_mem_edgesAt (c 0)
      rw [hrun.point 0 two_pos] at hmem
      have hAB : T.side (c 0).1 (c 0).2 ≠ T.side (c 0).1 ((c 0).2 + 1) := fun e =>
        absurd (hrun.side_injOn hl (i := 0) (j := 1) two_pos one_lt_two
          (e.trans (show T.side (c 0).1 ((c 0).2 + 1) = T.side (c 1).1 (c 1).2 from hcyc.1)))
          (by norm_num)
      have hs : Injective (T.side (c 0).1) := fun m n e => by
        rcases fin_three_cases (c 0).2 m with rfl | rfl | rfl <;>
          rcases fin_three_cases (c 0).2 n with rfl | rfl | rfl
        exacts [rfl, absurd e hAB, absurd (e ▸ hmem.1) hnot, absurd e.symm hAB, rfl,
          absurd (e ▸ hmem.2) hnot, absurd (e.symm ▸ hmem.1) hnot, absurd (e.symm ▸ hmem.2) hnot,
          rfl]
      have hfg : (c 0).1 ≠ (c 1).1 := fun e =>
        absurd (hrun.inj 0 two_pos 1 one_lt_two e) (by norm_num)
      have hall : ∀ n, ∃ m, T.side (c 1).1 m = T.side (c 0).1 n := fun n => by
        rcases fin_three_cases (c 0).2 n with rfl | rfl | rfl
        exacts [⟨_, hrun.side_succ (j := 0) one_lt_two⟩, ⟨_, hcyc.1.symm⟩, ⟨_, hsame.symm⟩]
      obtain ⟨hsphere, hint, hmk, -⟩ := T.nonempty_homeomorph_twoSphere_of_sides hfg hs hall
        ⟨(c 0).2, (c 0).2 + 1, fun e => (vertex_ne_of_not_loop hl (hrun.point 0 two_pos)).1
          (e.trans (hrun.point 0 two_pos))⟩
      refine ⟨_, .inl ⟨hsphere, hint, ?_⟩⟩
      refine le_trans (ncard_le_ncard (t := {T.face (c 0).1 (stdTriangleVertex (c 0).2),
        T.face (c 0).1 (stdTriangleVertex ((c 0).2 + 2))}) ?_ (toFinite _))
          ((ncard_insert_le _ _).trans (by simp))
      rintro x ⟨hx, hxc⟩
      obtain ⟨n, rfl⟩ := hmk.subset ⟨hxc, hM hx⟩
      rcases fin_three_cases (c 0).2 n with rfl | rfl | rfl
      exacts [.inl rfl, absurd (hrun.point 0 two_pos) (hne hx), .inr rfl]
    · by_cases hI : ∃ j < k, ¬T.gluing.IsBoundaryEdge (T.side (c j).1 ((c j).2 + 2))
      · obtain ⟨j, hj, hI⟩ := hI
        refine .inl (h.exists_raise_of_rim hrun hj hI fun l hlk e => by_contra fun hlj => hsame ?_)
        have hk : k = 2 := by omega
        refine ⟨hk, ?_⟩
        rcases (by omega : (l = 0 ∧ j = 1) ∨ (l = 1 ∧ j = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [e, e.symm]
      · push Not at hI
        obtain ⟨hdisc, hsub, hbd⟩ := hrun.nonempty_homeomorph_closedBall_of_rim hl hcyc hI
        refine .inr ⟨v, .inr ⟨hdisc, ?_⟩⟩
        have hsub' : (S.marked : Set S.carrier) ∩ connectedComponent v ⊆ far '' Iio k :=
          fun x hx => (hsub ⟨hx.2, hM hx.1⟩).resolve_left (hne hx.1)
        refine ⟨hsub'.trans hbd, (ncard_le_ncard hsub' ((finite_Iio k).image _)).trans
          ((ncard_image_le (finite_Iio k)).trans ?_)⟩
        simpa [Set.ncard_eq_toFinset_card'] using h2
  · have hb : v ∈ S.boundary := by
      rw [MarkedSurface.boundary, ← ModelWithCorners.compl_interior]
      exact hi
    obtain ⟨k, c, hrun, hfirst, hlast⟩ := exists_run_of_mem_boundary (T := T) h.mem hb hl
    rw [hrun.ncard_edgesAt_of_fan hl hfirst] at h2
    obtain rfl : k = 1 := by have := hrun.pos; omega
    by_cases hI : T.gluing.IsBoundaryEdge (T.side (c 0).1 ((c 0).2 + 2))
    · have hsides : ∀ n, (T.edge (T.side (c 0).1 n)).IsBoundary := fun n => by
        refine (T.gluing_isBoundaryEdge_iff _).1 ?_
        rcases fin_three_cases (c 0).2 n with rfl | rfl | rfl
        · exact isBoundaryEdge_after_last hlast
        · exact isBoundaryEdge_before_first hfirst
        · exact hI
      obtain ⟨hdisc, hmk, -, hbd⟩ := T.nonempty_homeomorph_closedBall_of_boundary_sides hsides
      refine .inr ⟨_, .inr ⟨hdisc, fun x hx => ?_, ?_⟩⟩
      · obtain ⟨n, rfl⟩ := hmk.subset ⟨hx.2, hM hx.1⟩
        exact hbd n
      · refine le_trans (ncard_le_ncard (t := {T.face (c 0).1 (stdTriangleVertex (c 0).2),
          T.face (c 0).1 (stdTriangleVertex ((c 0).2 + 2))}) ?_ (toFinite _))
          ((ncard_insert_le _ _).trans (by simp))
        rintro x ⟨hx, hxc⟩
        obtain ⟨n, rfl⟩ := hmk.subset ⟨hxc, hM hx⟩
        rcases fin_three_cases (c 0).2 n with rfl | rfl | rfl
        exacts [.inl rfl, absurd (hrun.point 0 one_pos) (hne hx), .inr rfl]
    · exact .inl (h.exists_raise_of_rim hrun one_pos hI fun l hlk _ => Nat.lt_one_iff.1 hlk)

end IsRemovalSite

end IdealTriangulation

end Canon
