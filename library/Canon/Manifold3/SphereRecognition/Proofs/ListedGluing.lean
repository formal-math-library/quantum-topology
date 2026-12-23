/-
A triangulated closed manifold given by a list of tetrahedra as the space of a gluing.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The gluing of a listed triangulated manifold

In a finite simplicial complex whose space is a closed 3-manifold every triangle lies in two
tetrahedra, and the tetrahedra at a simplex are joined through triangles at it.  So the gluing of
the listed tetrahedra along faces with equal labels is defined, its list of numbers is
`NormalSurfaces.listedGluing`, and its space is homeomorphic to the space of the list.

## Main results

* `NormalSurfaces.exists_gluing_of_isTriangulatedClosedManifold`.
-/

open AbstractSimplicialComplex Set

namespace NormalSurfaces

variable {m N : ℕ} {V : Fin m → Fin 4 → Fin N}

/-- Nonempty sets of labels of one tetrahedron span faces. -/
theorem map_mem_faces_tetraSet {s : Finset (Fin N)} {i : Fin m} (hne : s.Nonempty)
    (h : s ⊆ tetraSet V i) :
    s.map Canon.unitVertex ∈ (spanComplex (Set.range (tetraSet V))).faces :=
  map_mem_faces_spanComplex.2 ⟨hne, _, ⟨i, rfl⟩, h⟩

variable (hV : ∀ i, Function.Injective (V i))

include hV in
/-- The top faces are the tetrahedra. -/
theorem mem_topFaces_tetraSet {q : Finset (Fin N → ℝ)} :
    q ∈ Canon.topFaces (finite_faces_spanComplex (F := Set.range (tetraSet V))) 3 ↔
      ∃ i, (tetraSet V i).map Canon.unitVertex = q := by
  rw [Canon.mem_topFaces]
  constructor
  · rintro ⟨⟨s, ⟨-, _, ⟨i, rfl⟩, hi⟩, rfl⟩, hc⟩
    rw [Finset.card_map] at hc
    exact ⟨i, by rw [Finset.eq_of_subset_of_card_le hi (by rw [hc, card_tetraSet hV])]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨map_mem_faces_tetraSet ?_ subset_rfl, by rw [Finset.card_map, card_tetraSet hV]⟩
    exact Finset.univ_nonempty.image (V i)

variable (hset : Function.Injective (tetraSet V))
  (hX : Canon.IsTopologicalManifoldWithBoundary 3 (spanComplex (Set.range (tetraSet V))).space)

include hV hset hX in
/-- In a closed manifold every triangle lies in exactly one other tetrahedron. -/
theorem existsUnique_other
    (hb : Canon.manifoldBoundary 3 (spanComplex (Set.range (tetraSet V))).space = ∅)
    (i : Fin m) (a : Fin 4) : ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j := by
  classical
  have hK := finite_faces_spanComplex (F := Set.range (tetraSet V))
  have hPL := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hX
  have hrne : (triangleSet V i a).Nonempty :=
    Finset.card_pos.1 (by rw [card_triangleSet hV]; norm_num)
  have hr := map_mem_faces_tetraSet hrne (triangleSet_subset (V := V) i a)
  obtain ⟨x, hx⟩ := Canon.openFace_nonempty
    ((spanComplex (Set.range (tetraSet V))).nonempty_of_mem_faces hr)
  obtain ⟨U, f, hf, hxU⟩ := hPL x (Canon.openFace_subset_space hr hx)
  obtain ⟨h1, h2, h12⟩ := Canon.card_filter_topFaces hK hf hr
    (by rw [Finset.card_map, card_triangleSet hV]) hx hxU
  set A := Finset.univ.filter fun j => triangleSet V i a ⊆ tetraSet V j
  have hA : ((Canon.topFaces hK 3).filter ((triangleSet V i a).map Canon.unitVertex ⊆ ·)) =
      A.image fun j => (tetraSet V j).map Canon.unitVertex := by
    ext q
    simp only [Finset.mem_filter, mem_topFaces_tetraSet hV, Finset.mem_image, A,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hj⟩
      exact ⟨j, Finset.map_subset_map.1 hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, Finset.map_subset_map.2 hj⟩
  have hi' : Function.Injective fun j => (tetraSet V j).map Canon.unitVertex :=
    (Finset.map_injective _).comp hset
  rw [hA, Finset.card_image_of_injective _ hi'] at h1 h2 h12
  have hne : A.card ≠ 1 := fun e => by
    have := (Canon.mem_plBoundary_iff_mem_manifoldBoundary hPL
      ⟨x, Canon.openFace_subset_space hr hx⟩).1 (h12.1 e)
    simp [hb] at this
  have hi : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ i, triangleSet_subset i a⟩
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1
    (show (A.erase i).card = 1 by rw [Finset.card_erase_of_mem hi]; omega)
  have hmem : ∀ k, k ∈ A.erase i ↔ k ≠ i ∧ triangleSet V i a ⊆ tetraSet V k := fun k => by
    simp [A]
  exact ⟨j, (hmem j).1 (hj ▸ Finset.mem_singleton_self j),
    fun k hk => Finset.mem_singleton.1 (hj ▸ (hmem k).2 hk)⟩

include hV hset hX in
/-- In a manifold the tetrahedra at a simplex are joined through triangles at it. -/
theorem reflTransGen_tetraSet (i j : Fin m) (s : Finset (Fin N)) (hs : s.Nonempty)
    (hsi : s ⊆ tetraSet V i) (hsj : s ⊆ tetraSet V j) :
    Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
      (tetraSet V k ∩ tetraSet V l).card = 3) i j := by
  classical
  have hK := finite_faces_spanComplex (F := Set.range (tetraSet V))
  have hPL := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hX
  have hs' := map_mem_faces_tetraSet hs hsi
  obtain ⟨x, hx⟩ := Canon.openFace_nonempty
    ((spanComplex (Set.range (tetraSet V))).nonempty_of_mem_faces hs')
  obtain ⟨U, f, hf, hxU⟩ := hPL x (Canon.openFace_subset_space hs' hx)
  have htop : ∀ k, s ⊆ tetraSet V k →
      (tetraSet V k).map Canon.unitVertex ∈ (spanComplex (Set.range (tetraSet V))).faces ∧
      ((tetraSet V k).map Canon.unitVertex).card = 3 + 1 := fun k hk =>
    ⟨map_mem_faces_tetraSet (hs.mono hk) subset_rfl,
      by rw [Finset.card_map, card_tetraSet hV]⟩
  have h := Canon.reflTransGen_adjAround hK hf hs' hx hxU (htop i hsi).1
    (Finset.map_subset_map.2 hsi) (htop i hsi).2 (htop j hsj).1 (Finset.map_subset_map.2 hsj)
    (htop j hsj).2
  suffices H : ∀ q, Relation.ReflTransGen (Canon.AdjAround (spanComplex (Set.range (tetraSet V))) 3
      (s.map Canon.unitVertex)) ((tetraSet V i).map Canon.unitVertex) q →
      ∀ k, (tetraSet V k).map Canon.unitVertex = q →
        Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
          (tetraSet V k ∩ tetraSet V l).card = 3) i k from H _ h j rfl
  intro q hq
  induction hq with
  | refl => exact fun k hk => by rw [hset (Finset.map_injective _ hk)]
  | tail _ hstep ih =>
    rintro k rfl
    obtain ⟨⟨hp, hsp, hpc⟩, ⟨-, hsk, -⟩, hc⟩ := hstep
    obtain ⟨l, rfl⟩ := (mem_topFaces_tetraSet hV).1
      ((Canon.mem_topFaces finite_faces_spanComplex).2 ⟨hp, hpc⟩)
    rw [← Finset.map_inter, Finset.card_map] at hc
    rw [Finset.map_subset_map] at hsp hsk
    exact (ih l rfl).tail ⟨⟨hsp, hsk⟩, hc⟩

omit hV hset hX in
/-- The members of the list of tetrahedra have four distinct labels up to the bound. -/
theorem length_of_mem_tetraList {c : ℕ × List (List ℕ)} (hc : Manifold3.IsTetrahedronList c)
    {l : List ℕ} (hl : l ∈ tetraList c) : l.length = 4 := by
  obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hl
  obtain ⟨hlen, hnd, hle⟩ := hc k hk
  rw [← hlen]
  refine ((List.perm_ext_iff_of_nodup (nodup_sortLabels _ _) hnd).2 fun v => ?_).length_eq
  rw [mem_sortLabels]
  exact ⟨fun h => h.2, fun h => ⟨(hle v h).2, h⟩⟩

omit hV hset hX in
/-- The listed tetrahedra of a closed manifold, read by their corners: labels differ in a
tetrahedron, tetrahedra have different sets of labels, each triangle is in one other tetrahedron,
those at a simplex are joined through triangles, and their union is the space. -/
theorem exists_listedTetrahedra {c : ℕ × List (List ℕ)}
    (hc : Manifold3.IsTriangulatedClosedManifold c) :
    ∃ V : Fin (tetraList c).length → Fin 4 → Fin (c.1 + 1),
      (∀ i : Fin (tetraList c).length, ((tetraList c).getD i []).length = 4 ∧
        ∀ b : Fin 4, cornerLabel (tetraList c) i b = V i b) ∧
      (∀ i, Function.Injective (V i)) ∧ Function.Injective (tetraSet V) ∧
      (∀ i a, ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j) ∧
      (∀ i j (s : Finset (Fin (c.1 + 1))), s.Nonempty → s ⊆ tetraSet V i → s ⊆ tetraSet V j →
        Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
          (tetraSet V k ∩ tetraSet V l).card = 3) i j) ∧
      Manifold3.tetrahedraSpace c = ⋃ i, closedFace (tetraSet V i) := by
  classical
  obtain ⟨hlist, hM⟩ := hc
  set ts := tetraList c with hts
  have hmem : ∀ (i : Fin ts.length) {v : ℕ}, v ∈ ts.getD i [] → v ≤ c.1 := fun i v hv => by
    rw [List.getD_eq_getElem _ _ i.isLt] at hv
    obtain ⟨k, -, hk⟩ := mem_tetraList.1 (List.getElem_mem i.isLt)
    exact (mem_sortLabels.1 (hk.symm ▸ hv)).1
  have hlen : ∀ i : Fin ts.length, (ts.getD i []).length = 4 := fun i => by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact length_of_mem_tetraList hlist (List.getElem_mem i.isLt)
  have hget : ∀ (i : Fin ts.length) (b : Fin 4),
      cornerLabel ts i b = (ts.getD i [])[(b : ℕ)]'(by rw [hlen]; exact b.isLt) := fun i b => by
    rw [cornerLabel, List.getD_eq_getElem _ _ (by rw [hlen]; exact b.isLt)]
  let V : Fin ts.length → Fin 4 → Fin (c.1 + 1) := fun i b =>
    ⟨cornerLabel ts i b, Nat.lt_succ_of_le (hmem i (hget i b ▸ List.getElem_mem _))⟩
  have hVi : ∀ i, Function.Injective (V i) := fun i p q e => by
    have hnd : (ts.getD i []).Nodup := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      obtain ⟨k, -, hk⟩ := mem_tetraList.1 (List.getElem_mem i.isLt)
      exact hk ▸ nodup_sortLabels _ _
    have e' : cornerLabel ts i p = cornerLabel ts i q := congrArg Fin.val e
    rw [hget, hget] at e'
    exact Fin.ext (hnd.getElem_inj_iff.1 e')
  have hmemV : ∀ (i : Fin ts.length) (v : Fin (c.1 + 1)),
      v ∈ tetraSet V i ↔ (v : ℕ) ∈ ts.getD i [] := fun i v => by
    rw [mem_tetraSet]
    constructor
    · rintro ⟨b, rfl⟩
      change cornerLabel ts i b ∈ _
      rw [hget]
      exact List.getElem_mem _
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_iff_getElem.1 h
      exact ⟨⟨b, by rw [← hlen i]; exact hb⟩, Fin.ext ((hget i _).trans he)⟩
  have hset : Function.Injective (tetraSet V) := fun i j e => by
    obtain ⟨k, -, hk⟩ := mem_tetraList.1 (List.getElem_mem i.isLt)
    obtain ⟨k', -, hk'⟩ := mem_tetraList.1 (List.getElem_mem j.isLt)
    refine Fin.ext ((nodup_tetraList c).getElem_inj_iff.1 (hk.symm.trans (Eq.trans ?_ hk')))
    refine List.filter_congr fun v hv => decide_eq_decide.2 ?_
    have hv' : v ≤ c.1 := Nat.lt_succ_iff.1 (List.mem_range.1 hv)
    have h := Finset.ext_iff.1 e ⟨v, Nat.lt_succ_of_le hv'⟩
    rw [hmemV, hmemV, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt, ← hk, ← hk',
      mem_sortLabels, mem_sortLabels] at h
    simpa [List.idxOf_lt_length_iff, hv'] using h
  have hspace : Manifold3.tetrahedraSpace c = ⋃ i, closedFace (tetraSet V i) := by
    have hkey : ∀ (i : Fin ts.length) (k : List ℕ), sortLabels c.1 k = ts[(i : ℕ)] →
        tetraSet V i = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ k := by
      intro i k hk
      ext v
      rw [hmemV, List.getD_eq_getElem _ _ i.isLt, ← hk, mem_sortLabels, Finset.mem_filter]
      simp [Nat.lt_succ_iff.1 v.isLt]
    ext x
    simp only [Manifold3.tetrahedraSpace, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk, hx⟩
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 (mem_tetraList.2 ⟨k, hk, rfl⟩ :
        sortLabels c.1 k ∈ ts)
      exact ⟨⟨i, hi⟩, (hkey ⟨i, hi⟩ k hie.symm).symm ▸ hx⟩
    · rintro ⟨i, hx⟩
      obtain ⟨k, hk, hke⟩ := mem_tetraList.1 (List.getElem_mem i.isLt)
      exact ⟨k, hk, hkey i k hke ▸ hx⟩
  have hK : TopManifold.IsClosedManifold 3 (spanComplex (Set.range (tetraSet V))).space :=
    hM.of_homeomorph (Homeomorph.setCongr
      (hspace.trans (space_spanComplex.trans Set.biUnion_range).symm))
  obtain ⟨hT, _, hb⟩ := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hK
  have hX := hT.toOther
  have hb' : Canon.manifoldBoundary 3 (spanComplex (Set.range (tetraSet V))).space = ∅ := by
    rw [← hT.boundary_eq_other, hb]
  exact ⟨V, fun i => ⟨hlen i, fun b => rfl⟩, hVi, hset, existsUnique_other hVi hset hX hb',
    reflTransGen_tetraSet hVi hset hX, hspace⟩

omit hV hset hX in
/-- **A triangulated closed 3-manifold is the space of the gluing computed from its list.** -/
theorem exists_gluing_of_isTriangulatedClosedManifold {c : ℕ × List (List ℕ)}
    (hc : Manifold3.IsTriangulatedClosedManifold c) :
    ∃ g : TetrahedralGluing (Fin (tetraList c).length), g.numberList = listedGluing c ∧
      Nonempty (g.space ≃ₜ Manifold3.tetrahedraSpace c) := by
  obtain ⟨V, hlab, hVi, -, htwo, hconn, hspace⟩ := exists_listedTetrahedra hc
  obtain ⟨g, hg⟩ := exists_isPairingOf hVi htwo
  obtain ⟨e⟩ := hg.nonempty_homeomorph hVi htwo hconn
  exact ⟨g, hg.numberList_eq_listedGluing hlab hVi htwo,
    ⟨e.trans (Homeomorph.setCongr hspace.symm)⟩⟩

end NormalSurfaces
