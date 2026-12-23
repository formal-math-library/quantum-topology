/-
A listed closed manifold as a list of tetrahedra and as a gluing.
-/
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Manifold3.SphereRecognition.Proofs.ListedGluing
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest

/-!
# Closed inputs

An input of the Haken problem may list simplices of any dimension.  When its space is a 3-manifold
every face lies in a tetrahedron, so the members with four labels, their labels moved up by one,
list the tetrahedra of a homeomorphic space.  Without sides this is the space of a gluing whose
list of numbers is computed from the input.

## Main definitions

* `NormalSurfaces.Haken.quadList`: the tetrahedra of an input, labelled from one.
* `NormalSurfaces.Haken.closedGluingList`: the list of the gluing of a closed input.

## Main results

* `NormalSurfaces.Haken.exists_gluing_of_not_hasSideList`.
-/

open Set Topology Canon Manifold3

namespace NormalSurfaces.Haken

/-- The members with four labels, sorted, with every label moved up by one. -/
def quadList (c : ℕ × List (List ℕ)) : ℕ × List (List ℕ) :=
  (c.1 + 1, ((tetraList c).filter fun l => l.length == 4).map (List.map Nat.succ))

/-- The list of numbers of the gluing of an input. -/
def closedGluingList (c : ℕ × List (List ℕ)) : List ℕ :=
  listedGluing (quadList c)

/-- Moving the members with four labels up is primitive recursive. -/
theorem primrec_quadList : Primrec quadList :=
  Primrec.pair (Primrec.succ.comp Primrec.fst)
    (Primrec.list_map
      (primrec_list_filter primrec_tetraList
        (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 4)).to₂)
      (Primrec.list_map Primrec.snd (Primrec.succ.comp Primrec.snd).to₂).to₂)

/-- The list of the gluing is computable. -/
theorem computable_closedGluingList : Computable closedGluingList :=
  computable_listedGluing.comp primrec_quadList.to_comp

variable {c : ℕ × List (List ℕ)}

/-- The moved list is a list of tetrahedra. -/
theorem isTetrahedronList_quadList : IsTetrahedronList (quadList c) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
  obtain ⟨hk, hlen⟩ := List.mem_filter.1 hk
  obtain ⟨k, -, rfl⟩ := mem_tetraList.1 hk
  refine ⟨by simpa using hlen, (nodup_sortLabels _ _).map Nat.succ_injective, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  exact ⟨Nat.succ_pos w, Nat.succ_le_succ (mem_sortLabels.1 hw).1⟩

/-- In a manifold the space is the union of the sets of four labels. -/
theorem tetrahedraSpace_eq_iUnion_quadSets
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) :
    tetrahedraSpace c = ⋃ q ∈ quadSets c, AbstractSimplicialComplex.closedFace q := by
  classical
  set F := {q : Finset (Fin (c.1 + 1)) | ∃ l ∈ c.2,
      q = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l} with hF
  have hK := finite_faces_spanComplex (F := F)
  have hPL := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK
    (hM.toOther.of_homeomorph (Homeomorph.setCongr space_spanComplex_members).symm)
  have hquad : ∀ t ∈ F, t.card = 4 → t ∈ quadSets c := by
    rintro _ ⟨l, hl, rfl⟩ hc
    refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2
      ⟨_, mem_tetraList.2 ⟨l, hl, rfl⟩, ?_⟩), hc⟩
    ext v
    simp [mem_sortLabels, Nat.lt_succ_iff.1 v.isLt]
  refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [← space_spanComplex_members] at hx
    obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := (spanComplex F).mem_space_iff.1 hx
    obtain ⟨_, hq, hsq⟩ := exists_topFace_superset hK hPL ⟨s, hs, rfl⟩
    obtain ⟨⟨u, ⟨hu, t, ht, hut⟩, rfl⟩, hc⟩ := (mem_topFaces hK).1 hq
    rw [Finset.card_map] at hc
    rw [Finset.map_subset_map] at hsq
    obtain ⟨_, ht', htq⟩ := exists_topFace_superset hK hPL
      (map_mem_faces_spanComplex.2 ⟨hu.mono hut, t, ht, subset_rfl⟩)
    have h4 : t.card ≤ 4 := by
      have h := Finset.card_le_card htq
      rw [Finset.card_map] at h
      exact h.trans_eq ((mem_topFaces hK).1 ht').2
    obtain rfl := Finset.eq_of_subset_of_card_le hut (by omega)
    rw [Canon.convexHull_map_unitVertex] at hxs
    exact mem_iUnion₂.2 ⟨u, hquad u ht hc, hxs.1,
      fun v hv => hxs.2 v fun h => hv (hsq h)⟩
  · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_filter.1 hq).1)
    obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hl
    refine mem_iUnion₂.2 ⟨k, hk, hxq.1, fun v hv => hxq.2 v fun h => hv ?_⟩
    simpa [mem_sortLabels, Nat.lt_succ_iff.1 v.isLt] using h

/-- Putting a zero before the coordinates. -/
def shiftLabels {N : ℕ} (x : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons 0 x

/-- Putting a zero before the coordinates embeds. -/
theorem isEmbedding_shiftLabels {N : ℕ} : IsEmbedding (shiftLabels (N := N)) :=
  IsEmbedding.of_leftInverse (f := fun y i => y i.succ)
    (fun x => funext fun i => by simp [shiftLabels]) (by fun_prop)
    (continuous_pi fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [shiftLabels] using continuous_const
      · simpa [shiftLabels] using continuous_apply j)

/-- The moved list has a homeomorphic space, by moving the coordinates back. -/
theorem exists_homeomorph_quadList
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) :
    ∃ e : tetrahedraSpace (quadList c) ≃ₜ tetrahedraSpace c, ∀ (x : tetrahedraSpace (quadList c))
      (v : Fin (c.1 + 1)), (e x : Fin (c.1 + 1) → ℝ) v = x.1 v.succ := by
  classical
  suffices h : shiftLabels '' tetrahedraSpace c = tetrahedraSpace (quadList c) from
    ⟨((isEmbedding_shiftLabels.homeomorphImage _).trans (Homeomorph.setCongr h)).symm, fun x v =>
      congrFun (congrArg Subtype.val (((isEmbedding_shiftLabels.homeomorphImage _).trans
        (Homeomorph.setCongr h)).apply_symm_apply x)) v.succ⟩
  have hface : ∀ k : List ℕ, shiftLabels '' AbstractSimplicialComplex.closedFace
      (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ k) =
      AbstractSimplicialComplex.closedFace
        (Finset.univ.filter fun v : Fin (c.1 + 1 + 1) => (v : ℕ) ∈ k.map Nat.succ) := by
    intro k
    refine subset_antisymm (image_subset_iff.2 fun x hx => ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩)
      fun y hy => ⟨fun i => y i.succ, ⟨⟨fun i => hy.1.1 _, ?_⟩, fun i hi => ?_⟩, funext fun i => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [shiftLabels]
      · simpa [shiftLabels] using hx.1.1 j
    · simpa [shiftLabels, Fin.sum_univ_succ] using hx.1.2
    · revert hi
      refine Fin.cases (fun _ => by simp [shiftLabels]) (fun j hj => ?_) i
      simp only [shiftLabels, Fin.cons_succ]
      exact hx.2 j fun h => hj (by simpa [List.mem_map] using h)
    · have h := hy.1.2
      rw [Fin.sum_univ_succ, hy.2 0 (by simp [List.mem_map]), zero_add] at h
      exact h
    · exact hy.2 _ fun h => hi (by simpa [List.mem_map] using h)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa [shiftLabels] using (hy.2 0 (by simp [List.mem_map])).symm
      · simp [shiftLabels]
  rw [tetrahedraSpace_eq_iUnion_quadSets hM]
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
    obtain ⟨hq, hc⟩ := Finset.mem_filter.1 hq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    refine mem_iUnion₂.2 ⟨l.map Nat.succ, List.mem_map_of_mem (List.mem_filter.2 ⟨hl, ?_⟩),
      (hface l).subset ⟨x, hxq, rfl⟩⟩
    obtain ⟨k, -, rfl⟩ := mem_tetraList.1 hl
    simpa [← card_filter_mem_sortLabels] using hc
  · obtain ⟨_, hl, hy⟩ := mem_iUnion₂.1 hy
    simp only [quadList, List.mem_map, List.mem_filter] at hl
    obtain ⟨l, ⟨hl, hlen⟩, rfl⟩ := hl
    obtain ⟨x, hx, rfl⟩ := (hface l).symm.subset hy
    refine ⟨x, mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨List.mem_toFinset.2
      (List.mem_map_of_mem hl), ?_⟩, hx⟩, rfl⟩
    obtain ⟨k, -, rfl⟩ := mem_tetraList.1 hl
    simpa [card_filter_mem_sortLabels] using hlen

/-- The moved list has a homeomorphic space. -/
theorem nonempty_homeomorph_quadList
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) :
    Nonempty (tetrahedraSpace (quadList c) ≃ₜ tetrahedraSpace c) :=
  (exists_homeomorph_quadList hM).nonempty

/-- **A manifold without sides is the space of the gluing computed from its list.** -/
theorem exists_gluing_of_not_hasSideList
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) (hc : hasSideList c = false) :
    IsTriangulatedClosedManifold (quadList c) ∧
      ∃ g : TetrahedralGluing (Fin (tetraList (quadList c)).length),
      g.numberList = closedGluingList c ∧ TopManifold.IsClosedManifold 3 g.space ∧
        Nonempty (g.space ≃ₜ tetrahedraSpace c) := by
  obtain ⟨e⟩ := nonempty_homeomorph_quadList hM
  have hcpt : CompactSpace (tetrahedraSpace c) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [← space_spanComplex_members]
    exact finite_faces_spanComplex.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull ℝ
  have hcl : TopManifold.IsClosedManifold 3 (tetrahedraSpace c) :=
    TopManifold.isClosedManifold_iff_isTopologicalManifold.2 ⟨hM, hcpt, by
      by_contra h
      exact absurd ((hasSideList_iff_boundary_nonempty hM).2 (nonempty_iff_ne_empty.2 h))
        (by simp [hc])⟩
  obtain ⟨g, hg, ⟨h⟩⟩ := exists_gluing_of_isTriangulatedClosedManifold
    (c := quadList c) ⟨isTetrahedronList_quadList, hcl.of_homeomorph e.symm⟩
  exact ⟨⟨isTetrahedronList_quadList, hcl.of_homeomorph e.symm⟩, g, hg,
    hcl.of_homeomorph (h.trans e).symm, ⟨h.trans e⟩⟩

end NormalSurfaces.Haken
