/-
The triangulated lens space of `Canon.Lemmas.Triangulation.LensSpace` is a singular 3-manifold.
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.Triangulation.LensSpace

/-!
# The triangulated lens space is a singular 3-manifold

The complex with twelve vertices and `54` tetrahedra of `Canon.Lemmas.Triangulation.LensSpace`
is a singular 3-manifold in the sense of Barrett and Westbury: every triangle lies in exactly
two tetrahedra, and the tetrahedra around every edge form one cycle.

* `PreAbstractSimplicialComplex.isCircle_of_list`: a complex whose faces are the corners of a
  list without repetitions and the pairs of cyclically consecutive corners is a circle.
* `LensThreeOne.linkCycle`: the vertices of the link of every edge of the table, in cyclic order.
* `LensThreeOne.isTwoPoints_link`, `LensThreeOne.isCircle_link`: the links of the triangles and
  of the edges.
* `LensThreeOne.isSingularManifold`: the statement.
-/

open Finset

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {L : PreAbstractSimplicialComplex V}

/-- A complex whose faces are the corners of a list without repetitions of length at least three
and the pairs of cyclically consecutive corners is a circle. -/
theorem isCircle_of_list {l : List V} (hl : l.Nodup) (h3 : 3 ≤ l.length)
    (h : ∀ t, t ∈ L.faces ↔
      (∃ v ∈ l, t = {v}) ∨ ∃ p ∈ l.zip (l.rotate 1), t = {p.1, p.2}) : L.IsCircle := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
  have : Fact (1 < m + 1) := ⟨by omega⟩
  have hlt : ∀ i : ZMod (m + 1), i.val < l.length := fun i => (ZMod.val_lt i).trans_eq hm.symm
  have hvert : ∀ v, v ∈ l ↔ ∃ i : ZMod (m + 1), v = l[i.val]'(hlt i) := by
    intro v
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(k : ZMod (m + 1)), ?_⟩
      simp only [ZMod.val_natCast_of_lt (hk.trans_eq hm)]
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, hlt i, rfl⟩
  have hedge : ∀ p, p ∈ l.zip (l.rotate 1) ↔
      ∃ i : ZMod (m + 1), p = (l[i.val]'(hlt i), l[(i + 1).val]'(hlt _)) := by
    intro p
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < l.length := by simpa using hk
      refine ⟨(k : ZMod (m + 1)), ?_⟩
      rw [List.getElem_zip, List.getElem_rotate]
      simp only [ZMod.val_add, ZMod.val_one, ZMod.val_natCast_of_lt (hk'.trans_eq hm), hm]
    · rintro ⟨i, rfl⟩
      refine ⟨i.val, by simpa using hlt i, ?_⟩
      rw [List.getElem_zip, List.getElem_rotate]
      simp only [ZMod.val_add, ZMod.val_one, hm]
  refine ⟨m + 1, fun i => l[i.val]'(hlt i), by omega, fun i j hij => ?_, ?_⟩
  · exact ZMod.val_injective _ ((hl.getElem_inj_iff).1 hij)
  · ext t
    rw [h]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨i, rfl⟩ := (hvert v).1 hv
        exact ⟨i, Or.inl rfl⟩
      · obtain ⟨i, rfl⟩ := (hedge p).1 hp
        exact ⟨i, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact Or.inl ⟨_, (hvert _).2 ⟨i, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, (hedge _).2 ⟨i, rfl⟩, rfl⟩

end PreAbstractSimplicialComplex

namespace LensThreeOne

/-- The tetrahedra of the table have four vertices. -/
theorem card_image_facet (i : Fin 54) : (univ.image (facet i)).card = 4 := by
  rw [card_image_of_injective _ (facet_strictMono i).injective, card_univ, Fintype.card_fin]

/-- The faces of the complex are the nonempty sets of vertices of one tetrahedron of the
table. -/
theorem mem_faces_complex {s : Finset (Fin 12)} :
    s ∈ complex.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ univ.image (facet i) := by
  refine and_congr_right fun _ => exists_congr fun i => ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · obtain ⟨j, rfl⟩ := h v hv
    exact mem_image_of_mem _ (mem_univ j)
  · obtain ⟨j, -, hj⟩ := mem_image.1 (h hv)
    exact ⟨j, hj⟩

/-! ### Triangles -/

/-- Every triangle of the table lies in exactly two tetrahedra: the vertices `facet i j` left
out by the rows `i` and positions `j` that leave the same triangle as the row `i₀` at the
position `j₀` are two in number. -/
theorem card_image_filter_comp_succAbove : ∀ (i₀ : Fin 54) (j₀ : Fin 4),
    ((univ.filter fun p : Fin 54 × Fin 4 =>
      facet p.1 ∘ p.2.succAbove = facet i₀ ∘ j₀.succAbove).image fun p => facet p.1 p.2).card
        = 2 := by
  decide +kernel

/-- A face with three vertices is a tetrahedron of the table without one of its vertices. -/
theorem exists_eq_image_comp_succAbove {s : Finset (Fin 12)} (hs : s ∈ complex.faces)
    (h3 : s.card = 3) : ∃ (i : Fin 54) (j : Fin 4), s = univ.image (facet i ∘ j.succAbove) := by
  obtain ⟨-, i, hi⟩ := mem_faces_complex.1 hs
  obtain ⟨x, hx⟩ := card_eq_one.1 (show (univ.image (facet i) \ s).card = 1 by
    rw [card_sdiff_of_subset hi, card_image_facet, h3])
  have hmem : x ∈ univ.image (facet i) \ s := hx ▸ mem_singleton_self x
  obtain ⟨j, -, hj⟩ := mem_image.1 (mem_sdiff.1 hmem).1
  refine ⟨i, j, ?_⟩
  rw [← TriangulationB.ofFacets.image_erase (facet_strictMono i).injective j, hj,
    ← sdiff_singleton_eq_erase, ← hx, Finset.sdiff_sdiff_eq_self hi]

/-- The vertices of the link of a triangle of the table are the vertices left out by the rows
and positions that leave this triangle. -/
theorem singleton_mem_faces_link_iff (i₀ : Fin 54) (j₀ : Fin 4) (v : Fin 12) :
    {v} ∈ (complex.toPreAbstractSimplicialComplex.link
        (univ.image (facet i₀ ∘ j₀.succAbove))).faces ↔
      ∃ i j, facet i ∘ j.succAbove = facet i₀ ∘ j₀.succAbove ∧ facet i j = v := by
  have hmono : ∀ i j, StrictMono (facet i ∘ Fin.succAbove j) := fun i j =>
    (facet_strictMono i).comp (Fin.strictMono_succAbove j)
  rw [PreAbstractSimplicialComplex.mem_faces_link, disjoint_singleton_left, singleton_union]
  constructor
  · rintro ⟨-, hv, hf⟩
    obtain ⟨-, i, hi⟩ := mem_faces_complex.1 hf
    have heq : insert v (univ.image (facet i₀ ∘ j₀.succAbove)) = univ.image (facet i) := by
      refine eq_of_subset_of_card_le hi ?_
      rw [card_image_facet, card_insert_of_notMem hv,
        card_image_of_injective _ (hmono i₀ j₀).injective, card_univ, Fintype.card_fin]
    have hvi : v ∈ univ.image (facet i) := heq ▸ mem_insert_self v _
    obtain ⟨j, -, rfl⟩ := mem_image.1 hvi
    refine ⟨i, j, ?_, rfl⟩
    rw [← TriangulationB.ofFacets.image_eq_image_iff (hmono i j) (hmono i₀ j₀),
      ← TriangulationB.ofFacets.image_erase (facet_strictMono i).injective j, ← heq,
      erase_insert hv]
  · rintro ⟨i, j, h, rfl⟩
    rw [← h, ← TriangulationB.ofFacets.image_erase (facet_strictMono i).injective j]
    refine ⟨singleton_nonempty _, notMem_erase _ _,
      mem_faces_complex.2 ⟨insert_nonempty _ _, i, ?_⟩⟩
    rw [insert_erase (mem_image_of_mem _ (mem_univ j))]

/-- The link of a triangle of the complex consists of two points. -/
theorem isTwoPoints_link {s : Finset (Fin 12)} (hs : s ∈ complex.faces) (h3 : s.card = 3) :
    (complex.toPreAbstractSimplicialComplex.link s).IsTwoPoints := by
  have hcard : ∀ t ∈ (complex.toPreAbstractSimplicialComplex.link s).faces, t.card = 1 := by
    rintro t ⟨hne, hd, hf⟩
    obtain ⟨-, i, hi⟩ := mem_faces_complex.1 hf
    have hle := card_le_card hi
    rw [card_union_of_disjoint hd, card_image_facet, h3] at hle
    have := hne.card_pos
    omega
  obtain ⟨i₀, j₀, rfl⟩ := exists_eq_image_comp_succAbove hs h3
  obtain ⟨a, b, hab, h⟩ := card_eq_two.1 (card_image_filter_comp_succAbove i₀ j₀)
  have hv : ∀ v, {v} ∈ (complex.toPreAbstractSimplicialComplex.link
      (univ.image (facet i₀ ∘ j₀.succAbove))).faces ↔ v = a ∨ v = b := by
    intro v
    rw [singleton_mem_faces_link_iff, ← mem_singleton (a := b), ← mem_insert, ← h]
    simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  refine PreAbstractSimplicialComplex.isTwoPoints_iff.2 ⟨a, b, hab, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := card_eq_one.1 (hcard t ht)
    rw [singleton_inj, singleton_inj]
    exact (hv v).1 ht
  · rintro (rfl | rfl)
    · exact (hv a).2 (Or.inl rfl)
    · exact (hv b).2 (Or.inr rfl)

/-! ### Edges -/

/-- For vertices `a < b`, the vertices of the link of the edge `{a, b}` in cyclic order: two
vertices `c`, `c'` are consecutive exactly when `{a, b, c, c'}` is a tetrahedron of the table.
The other entries are not used. -/
def linkCycle : Fin 12 → Fin 12 → List (Fin 12) :=
  ![
    ![[], [2, 3, 8, 4], [1, 3, 11, 6, 4], [1, 2, 11, 5, 7, 8], [1, 2, 6, 10, 9, 8],
      [3, 7, 9, 10, 11], [2, 4, 10, 11], [3, 5, 9, 8], [1, 3, 7, 9, 4], [4, 8, 7, 5, 10],
      [4, 6, 11, 5, 9], [2, 3, 5, 10, 6]],
    ![[], [], [0, 3, 10, 7, 4], [0, 2, 10, 6, 8], [0, 2, 7, 5, 8], [4, 7, 9, 6, 8],
      [3, 8, 5, 9, 11, 10], [2, 4, 5, 9, 11, 10], [0, 3, 6, 5, 4], [5, 6, 11, 7],
      [2, 3, 6, 11, 7], [6, 9, 7, 10]],
    ![[], [], [], [0, 1, 10, 9, 11], [0, 1, 7, 6], [6, 8, 10, 9], [0, 4, 7, 8, 5, 9, 11],
      [1, 4, 6, 8, 10], [5, 6, 7, 10], [3, 10, 5, 6, 11], [1, 3, 9, 5, 8, 7], [0, 3, 9, 6]],
    ![[], [], [], [], [5, 7, 6, 10, 9, 11], [0, 7, 4, 11], [1, 8, 7, 4, 10], [0, 5, 4, 6, 8],
      [0, 1, 6, 7], [2, 10, 4, 11], [1, 2, 9, 4, 6], [0, 2, 9, 4, 5]],
    ![[], [], [], [], [], [1, 7, 3, 11, 8], [0, 2, 7, 3, 10], [1, 2, 6, 3, 5], [0, 1, 5, 11, 9],
      [0, 8, 11, 3, 10], [0, 6, 3, 9], [3, 5, 8, 9]],
    ![[], [], [], [], [], [], [1, 8, 2, 9], [0, 3, 4, 1, 9], [1, 4, 11, 10, 2, 6],
      [0, 7, 1, 6, 2, 10], [0, 9, 2, 8, 11], [0, 3, 4, 8, 10]],
    ![[], [], [], [], [], [], [], [2, 4, 3, 8], [1, 3, 7, 2, 5], [1, 5, 2, 11], [0, 4, 3, 1, 11],
      [0, 2, 9, 1, 10]],
    ![[], [], [], [], [], [], [], [], [0, 3, 6, 2, 10, 11, 9], [0, 5, 1, 11, 8], [1, 2, 8, 11],
      [1, 9, 8, 10]],
    ![[], [], [], [], [], [], [], [], [], [0, 4, 11, 7], [2, 5, 11, 7], [4, 5, 10, 7, 9]],
    ![[], [], [], [], [], [], [], [], [], [], [0, 4, 3, 2, 5], [1, 6, 2, 3, 4, 8, 7]],
    ![[], [], [], [], [], [], [], [], [], [], [], [0, 5, 8, 7, 1, 6]],
    ![[], [], [], [], [], [], [], [], [], [], [], []]]
-- lengths Counter({5: 33, 4: 21, 6: 9, 7: 3})

/-- Every list of the table `linkCycle` has at least three entries, all distinct. -/
theorem linkCycle_nodup : ∀ a b : Fin 12, a < b →
    3 ≤ (linkCycle a b).length ∧ (linkCycle a b).Nodup := by
  decide +kernel

/-- The entries of `linkCycle a b` are different from `a` and `b`. -/
theorem linkCycle_ne : ∀ a b : Fin 12, a < b → ∀ v ∈ linkCycle a b, v ≠ a ∧ v ≠ b := by
  decide +kernel

/-- Cyclically consecutive entries of `linkCycle a b` lie with `a` and `b` in one tetrahedron
of the table. -/
theorem linkCycle_edge : ∀ a b : Fin 12, a < b →
    ∀ p ∈ (linkCycle a b).zip ((linkCycle a b).rotate 1),
      ∃ i, (∃ j, facet i j = a) ∧ (∃ j, facet i j = b) ∧ (∃ j, facet i j = p.1) ∧
        ∃ j, facet i j = p.2 := by
  decide +kernel

/-- The other two vertices of every tetrahedron of the table through `a` and `b` are
cyclically consecutive entries of `linkCycle a b`. -/
theorem linkCycle_complete : ∀ a b : Fin 12, a < b →
    ∀ i, (∃ j, facet i j = a) → (∃ j, facet i j = b) →
      ∃ p ∈ (linkCycle a b).zip ((linkCycle a b).rotate 1),
        ∀ j, facet i j = a ∨ facet i j = b ∨ facet i j = p.1 ∨ facet i j = p.2 := by
  decide +kernel

/-- The link of an edge of the complex is a circle. -/
theorem isCircle_link {a b : Fin 12} (hab : a < b) :
    (complex.toPreAbstractSimplicialComplex.link {a, b}).IsCircle := by
  obtain ⟨h3, hnd⟩ := linkCycle_nodup a b hab
  have hmem : ∀ t : Finset (Fin 12), t.Nonempty → (∀ v ∈ t, v ∈ linkCycle a b) →
      ∀ i, (∃ j, facet i j = a) → (∃ j, facet i j = b) → (∀ v ∈ t, ∃ j, facet i j = v) →
      t ∈ (complex.toPreAbstractSimplicialComplex.link {a, b}).faces := by
    intro t hne ht i ha hb hi
    refine ⟨hne, disjoint_left.2 fun v hv hv' => ?_, hne.mono subset_union_left, i,
      fun v hv => ?_⟩
    · obtain ⟨hva, hvb⟩ := linkCycle_ne a b hab v (ht v hv)
      rcases mem_insert.1 hv' with h | h
      · exact hva h
      · exact hvb (mem_singleton.1 h)
    · rcases mem_union.1 hv with h | h
      · exact hi v h
      · rcases mem_insert.1 h with rfl | h
        · exact ha
        · rw [mem_singleton.1 h]
          exact hb
  refine PreAbstractSimplicialComplex.isCircle_of_list hnd h3 fun t => ⟨?_, ?_⟩
  · rintro ⟨hne, hd, -, i, hi⟩
    obtain ⟨p, hp, hrow⟩ := linkCycle_complete a b hab i
      (hi a (mem_union_right _ (mem_insert_self a _)))
      (hi b (mem_union_right _ (mem_insert_of_mem (mem_singleton_self b))))
    have hsub : t ⊆ {p.1, p.2} := by
      intro v hv
      obtain ⟨j, rfl⟩ := hi v (mem_union_left _ hv)
      have hv' := disjoint_left.1 hd hv
      rw [mem_insert, mem_singleton, not_or] at hv'
      rw [mem_insert, mem_singleton]
      rcases hrow j with h | h | h | h
      · exact absurd h hv'.1
      · exact absurd h hv'.2
      · exact Or.inl h
      · exact Or.inr h
    rw [← coe_subset, coe_pair, Set.subset_pair_iff_eq, coe_eq_empty, coe_eq_singleton,
      coe_eq_singleton, coe_eq_pair] at hsub
    rcases hsub with h | h | h | h
    · exact absurd h hne.ne_empty
    · exact Or.inl ⟨p.1, (List.of_mem_zip hp).1, h⟩
    · exact Or.inl ⟨p.2, List.mem_rotate.1 (List.of_mem_zip hp).2, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [← List.map_fst_zip (l₁ := linkCycle a b) (l₂ := (linkCycle a b).rotate 1)
        (List.length_rotate _ _).ge] at hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      obtain ⟨i, ha, hb, h1, -⟩ := linkCycle_edge a b hab p hp
      refine hmem _ (singleton_nonempty _) (fun w hw => ?_) i ha hb fun w hw => ?_
      · rw [mem_singleton.1 hw]
        exact (List.of_mem_zip hp).1
      · rw [mem_singleton.1 hw]
        exact h1
    · obtain ⟨i, ha, hb, h1, h2⟩ := linkCycle_edge a b hab p hp
      refine hmem _ (insert_nonempty _ _) (fun w hw => ?_) i ha hb fun w hw => ?_
      · rcases mem_insert.1 hw with rfl | h
        · exact (List.of_mem_zip hp).1
        · rw [mem_singleton.1 h]
          exact List.mem_rotate.1 (List.of_mem_zip hp).2
      · rcases mem_insert.1 hw with rfl | h
        · exact h1
        · rw [mem_singleton.1 h]
          exact h2

/-! ### The statement -/

/-- The complex of the triangulated lens space is a singular 3-manifold: it is finite, its faces
have at most four vertices, every edge has a circle as its link, and every triangle has two
points as its link. -/
theorem isSingularManifold :
    triangulation.complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  refine ⟨Set.toFinite _, fun s hs => ?_, fun s hs h2 => ?_, fun s hs h3 =>
    isTwoPoints_link hs h3⟩
  · obtain ⟨-, i, hi⟩ := mem_faces_complex.1 hs
    exact (card_le_card hi).trans_eq (card_image_facet i)
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact isCircle_link h
    · rw [pair_comm]
      exact isCircle_link h

end LensThreeOne
