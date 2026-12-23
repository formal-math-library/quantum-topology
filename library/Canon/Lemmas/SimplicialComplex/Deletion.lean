/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.SimplicialComplex.StellarMove

/-!
# Deleting a vertex from an oriented complex

A compact oriented 3-manifold with boundary is completed to an oriented singular manifold by a
cone with one apex `q` over its boundary; it is the deletion of `q` from the completion.  This
file relates the two complexes.

* `PreAbstractSimplicialComplex.deletion`: the faces that do not contain a vertex.
* `PreAbstractSimplicialComplex.IsOrientation.deletion`: the orderings that avoid the vertex
  orient the deletion.
* `PreAbstractSimplicialComplex.deletion_map`, `deletion_flip`, `Flippable.deletion`: renamings
  and flips away from the vertex commute with the deletion.
* `PreAbstractSimplicialComplex.existsUnique_vectorSlot_deletion` and the lemmas after it: a
  triangle of the deletion is a vector slot of one of its tetrahedra, unless the tetrahedron at
  the deleted vertex takes the vector; the same for covectors.
-/

namespace PreAbstractSimplicialComplex

variable {V W : Type*}

/-- The deletion of the vertex `q`: the faces that do not contain `q`. -/
def deletion (K : PreAbstractSimplicialComplex V) (q : V) : PreAbstractSimplicialComplex V where
  faces := {f | f ∈ K.faces ∧ q ∉ f}
  isRelLowerSet_faces := fun _ hf => ⟨(K.isRelLowerSet_faces hf.1).1, fun _ hgf hg =>
    ⟨(K.isRelLowerSet_faces hf.1).2 hgf hg, fun h => hf.2 (hgf h)⟩⟩

variable {K : PreAbstractSimplicialComplex V} {q : V}

/-- Membership in a deletion. -/
theorem mem_deletion {f : Finset V} : f ∈ (K.deletion q).faces ↔ f ∈ K.faces ∧ q ∉ f :=
  Iff.rfl

theorem deletion_le : K.deletion q ≤ K :=
  fun _ hf => hf.1

theorem finite_faces_deletion (hK : K.faces.Finite) : (K.deletion q).faces.Finite :=
  hK.subset deletion_le

theorem vertices_deletion_subset : (K.deletion q).vertices ⊆ K.vertices :=
  fun _ hv => hv.1

/-- The orderings of tetrahedra that avoid `q`. -/
def deleteOrderings (P : Set (Fin 4 → V)) (q : V) : Set (Fin 4 → V) :=
  {v | v ∈ P ∧ ∀ i, v i ≠ q}

variable [DecidableEq V] [DecidableEq W] {P : Set (Fin 4 → V)}

/-- The orderings that avoid `q` orient the deletion of `q`. -/
theorem IsOrientation.deletion (hP : K.IsOrientation P) (q : V) :
    (K.deletion q).IsOrientation (deleteOrderings P q) := by
  have hq : ∀ v : Fin 4 → V, Finset.univ.image v ∈ (K.deletion q).faces → ∀ i, v i ≠ q :=
    fun v hv i hi => hv.2 (mem_image_univ_iff.2 ⟨i, hi⟩)
  have hiff : ∀ v : Fin 4 → V, Finset.univ.image v ∈ (K.deletion q).faces →
      (v ∈ deleteOrderings P q ↔ v ∈ P) := fun v hv => ⟨fun h => h.1, fun h => ⟨h, hq v hv⟩⟩
  refine ⟨fun v hv => ⟨(hP.1 v hv.1).1, (hP.1 v hv.1).2, fun h => ?_⟩, ?_, ?_,
    finite_faces_deletion hP.2.2.2.1, fun s hs => hP.2.2.2.2 s hs.1⟩
  · obtain ⟨i, hi⟩ := mem_image_univ_iff.1 h
    exact hv.2 i hi
  · intro v hv hf π
    rw [hiff v hf, hiff _ (by rw [image_comp_perm]; exact hf)]
    exact hP.2.1 v hv hf.1 π
  · intro v w hv hfv hw hfw h0 h1
    rw [hiff v hfv, hiff w hfw]
    exact hP.2.2.1 v w hv hfv.1 hw hfw.1 h0 h1

omit [DecidableEq V] in
/-- A renaming that is injective on the vertices and the deleted point commutes with the
deletion. -/
theorem deletion_map {f : V → W} (hf : Set.InjOn f (insert q K.vertices)) :
    (K.deletion q).map f = (K.map f).deletion (f q) := by
  ext g
  rw [mem_deletion, mem_faces_map, mem_faces_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, hs.1, rfl⟩, fun h => ?_⟩
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.1 h
    exact hs.2 (hf (Or.inr (subset_vertices_of_mem hs.1 hx)) (Or.inl rfl) hxq ▸ hx)
  · rintro ⟨⟨s, hs, rfl⟩, hq⟩
    exact ⟨s, ⟨hs, fun h => hq (Finset.mem_image_of_mem f h)⟩, rfl⟩

/-- A flip away from `q` commutes with the deletion of `q`. -/
theorem deletion_flip {s t : Finset V} (hq : q ∉ s ∪ t) :
    (K.flip s t).deletion q = (K.deletion q).flip s t := by
  ext f
  change f ∈ ((K.flip s t).deletion q).faces ↔ f ∈ (K.deletion q).flip s t
  rw [mem_deletion, mem_flip]
  constructor
  · rintro ⟨⟨hs, hK | hst⟩, hqf⟩
    · exact ⟨hs, Or.inl ⟨hK, hqf⟩⟩
    · exact ⟨hs, Or.inr hst⟩
  · rintro ⟨hs, hK | hst⟩
    · exact ⟨⟨hs, Or.inl hK.1⟩, hK.2⟩
    · exact ⟨⟨hs, Or.inr hst⟩, fun h => hq (hst.2 h)⟩

/-- A flip away from `q` is a flip of the deletion of `q`. -/
theorem Flippable.deletion {s t : Finset V} (h : K.Flippable s t) (hq : q ∉ s ∪ t) :
    (K.deletion q).Flippable s t where
  mem := ⟨h.mem, fun h' => hq (Finset.mem_union_left _ h')⟩
  not_mem := fun h' => h.not_mem h'.1
  nonempty := h.nonempty
  disjoint := h.disjoint
  link_iff := fun g hg =>
    ⟨fun hgs => (h.link_iff g hg).1 ⟨hgs.1, hgs.2.1⟩, fun hgt => ⟨((h.link_iff g hg).2 hgt).1,
      ((h.link_iff g hg).2 hgt).2, fun h' => hq ((Finset.union_subset
        (hgt.1.trans Finset.subset_union_right) Finset.subset_union_left) h')⟩⟩

/-- A flip away from `q` keeps the positive orderings through `q`. -/
theorem IsOrientation.mem_flipOrientation_iff_of_mem (hP : K.IsOrientation P) {s t : Finset V}
    (h : K.Flippable s t) (hcard : s.card + t.card = 5) (hq : q ∉ s ∪ t) {w : Fin 4 → V}
    (hw : q ∈ Finset.univ.image w) : w ∈ flipOrientation P s t ↔ w ∈ P := by
  constructor
  · rintro (hw' | ⟨v, hv, x, hx, y, hy, hsv, hyv, rfl⟩)
    · exact hw'.1
    · have hvim := h.eq_erase_of_subset hcard (hP.1 v hv).2
        (card_image_of_injective_ordering (hP.1 v hv).1) hsv hy hyv
      rw [h.image_swap_comp_of_erase_right hx hy hvim] at hw
      exact absurd (Finset.mem_of_mem_erase hw) hq
  · refine fun hw' => Or.inl ⟨hw', fun hs => hq ?_⟩
    exact h.subset_union_of_mem (hP.1 w hw').2 hs hw

end PreAbstractSimplicialComplex

/-! ### The slots of a triangle in a deletion -/

namespace PreAbstractSimplicialComplex

open TensorNetwork Classical

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
  {q : V}

/-- A cone tuple of the deletion at a vertex other than `q` is positive for the orderings that
avoid `q` exactly when it is positive. -/
theorem coneTuple_mem_deleteOrderings_iff (t : (K.deletion q).OrdTriangle) {w : V} (hw : w ≠ q) :
    coneTuple w t ∈ deleteOrderings P q ↔ coneTuple w t ∈ P := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun i hi => ?_⟩⟩
  have : q ∈ insert w t.verts := by
    rw [← image_coneTuple]
    exact mem_image_univ_iff.2 ⟨i, hi⟩
  rcases Finset.mem_insert.1 this with h1 | h1
  · exact hw h1.symm
  · exact t.verts_mem.2 h1

theorem ne_of_insert_mem_deletion {w : V} {f : Finset V}
    (hf : insert w f ∈ (K.deletion q).faces) : w ≠ q :=
  fun h => hf.2 (h ▸ Finset.mem_insert_self w f)

/-- A triangle of the deletion of `q` is a slot of at most one tetrahedron of the deletion, of
each kind. -/
theorem eq_of_slot_deletion (hP : K.IsOrientation P) (t : (K.deletion q).OrdTriangle)
    {σ σ' : (K.deletion q).OrdTetrahedron}
    (h : (IsVectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t ∧
        IsVectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
          σ' t) ∨
      (IsCovectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t ∧
        IsCovectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
          σ' t)) :
    σ = σ' := by
  have hface : IsFaceOf t σ ∧ IsFaceOf t σ' := by
    unfold IsVectorSlot IsCovectorSlot at h
    unfold IsFaceOf
    split_ifs at h <;> tauto
  obtain ⟨w, hw, hv, h1, h2⟩ := exists_opposite_vertex (hP.deletion q) σ t hface.1
  obtain ⟨w', hw', hv', h1', h2'⟩ := exists_opposite_vertex (hP.deletion q) σ' t hface.2
  refine OrdTetrahedron.verts_injective ?_
  by_cases hww : w = w'
  · rw [hv, hv', hww]
  · have := coneTuple_mem_iff_not (hP.deletion q) t hww hw (hv ▸ σ.verts_mem) hw'
      (hv' ▸ σ'.verts_mem)
    tauto

/-- The two vertices opposite to a triangle of the deletion of `q`. -/
theorem exists_opposite_pair_deletion (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (t : (K.deletion q).OrdTriangle) :
    ∃ a b, a ∉ t.verts ∧ insert a t.verts ∈ K.faces ∧ coneTuple a t ∈ P ∧
      b ∉ t.verts ∧ insert b t.verts ∈ K.faces ∧ coneTuple b t ∉ P := by
  let t' : K.OrdTriangle := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩
  obtain ⟨a, b, hab, hlink⟩ := hK.2.2.2 t'.verts t'.verts_mem t'.card_verts
  have hmem : ∀ w, (w = a ∨ w = b) → w ∉ t.verts ∧ insert w t.verts ∈ K.faces := by
    intro w hw
    have h1 : ({w} : Finset V) ∈ (K.link t'.verts).faces := by
      rw [hlink]
      simpa using hw
    have h2 : ({w} : Finset V).Nonempty ∧ Disjoint {w} t'.verts ∧ {w} ∪ t'.verts ∈ K.faces := h1
    exact ⟨Finset.disjoint_singleton_left.1 h2.2.1, by rw [Finset.insert_eq]; exact h2.2.2⟩
  have ha := hmem a (Or.inl rfl)
  have hb := hmem b (Or.inr rfl)
  have hiff : coneTuple a t ∈ P ↔ coneTuple b t ∉ P :=
    coneTuple_mem_iff_not hP t' hab ha.1 ha.2 hb.1 hb.2
  by_cases h : coneTuple a t ∈ P
  · exact ⟨a, b, ha.1, ha.2, h, hb.1, hb.2, hiff.1 h⟩
  · exact ⟨b, a, hb.1, hb.2, by_contra fun h' => h (hiff.2 h'), ha.1, ha.2, h⟩

/-- A triangle of the deletion of `q` is a vector slot of exactly one tetrahedron of the
deletion, unless the tetrahedron at `q` takes its vector. -/
theorem existsUnique_vectorSlot_deletion (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (t : (K.deletion q).OrdTriangle) (ht : ¬ (insert q t.verts ∈ K.faces ∧ coneTuple q t ∉ P)) :
    ∃! σ : (K.deletion q).OrdTetrahedron,
      IsVectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
        OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
        σ t := by
  obtain ⟨a, b, -, -, -, hb, hfb, hbP⟩ := exists_opposite_pair_deletion hK hP t
  have hbq : b ≠ q := fun h => ht ⟨h ▸ hfb, h ▸ hbP⟩
  obtain ⟨σ, hσv, hσf⟩ := exists_tetrahedron_of_insert t hb ⟨hfb, fun h =>
    (Finset.mem_insert.1 h).elim hbq.symm t.verts_mem.2⟩
  obtain ⟨w, hw, hv, h1, -⟩ := exists_opposite_vertex (hP.deletion q) σ t hσf
  have hwb : w = b := eq_of_insert_eq_insert hw (hv.symm.trans hσv)
  subst hwb
  have hσ := h1.2 fun h => hbP h.1
  exact ⟨σ, hσ, fun σ' hσ' => eq_of_slot_deletion hP t (Or.inl ⟨hσ', hσ⟩)⟩

/-- A triangle of the deletion of `q` is a covector slot of exactly one tetrahedron of the
deletion, unless the tetrahedron at `q` takes its covector. -/
theorem existsUnique_covectorSlot_deletion (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (t : (K.deletion q).OrdTriangle) (ht : coneTuple q t ∉ P) :
    ∃! σ : (K.deletion q).OrdTetrahedron,
      IsCovectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
        OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
        σ t := by
  obtain ⟨a, b, ha, hfa, haP, -, -, -⟩ := exists_opposite_pair_deletion hK hP t
  have haq : a ≠ q := fun h => ht (h ▸ haP)
  obtain ⟨σ, hσv, hσf⟩ := exists_tetrahedron_of_insert t ha ⟨hfa, fun h =>
    (Finset.mem_insert.1 h).elim haq.symm t.verts_mem.2⟩
  obtain ⟨w, hw, hv, -, h2⟩ := exists_opposite_vertex (hP.deletion q) σ t hσf
  have hwa : w = a := eq_of_insert_eq_insert hw (hv.symm.trans hσv)
  subst hwa
  have hσ := h2.2 ((coneTuple_mem_deleteOrderings_iff t haq).2 haP)
  exact ⟨σ, hσ, fun σ' hσ' => eq_of_slot_deletion hP t (Or.inr ⟨hσ', hσ⟩)⟩

/-- A triangle of the deletion of `q` whose tetrahedron at `q` takes its vector is a vector slot
of no tetrahedron of the deletion. -/
theorem not_vectorSlot_deletion (hP : K.IsOrientation P) (t : (K.deletion q).OrdTriangle)
    (ht : insert q t.verts ∈ K.faces) (ht' : coneTuple q t ∉ P)
    (σ : (K.deletion q).OrdTetrahedron) :
    ¬ IsVectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
        OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
        σ t := by
  intro h
  have hface : IsFaceOf t σ := by
    unfold IsVectorSlot at h
    unfold IsFaceOf
    split_ifs at h <;> tauto
  obtain ⟨w, hw, hv, h1, -⟩ := exists_opposite_vertex (hP.deletion q) σ t hface
  have hf : insert w t.verts ∈ (K.deletion q).faces := hv ▸ σ.verts_mem
  have hwq := ne_of_insert_mem_deletion hf
  have hiff : coneTuple w t ∈ P ↔ coneTuple q t ∉ P :=
    coneTuple_mem_iff_not (K := K) hP ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩ hwq hw hf.1
      t.verts_mem.2 ht
  exact h1.1 h ((coneTuple_mem_deleteOrderings_iff t hwq).2 (hiff.2 ht'))

/-- A triangle of the deletion of `q` whose tetrahedron at `q` takes its covector is a covector
slot of no tetrahedron of the deletion. -/
theorem not_covectorSlot_deletion (hP : K.IsOrientation P) (t : (K.deletion q).OrdTriangle)
    (ht : coneTuple q t ∈ P) (σ : (K.deletion q).OrdTetrahedron) :
    ¬ IsCovectorSlot (fun σ : (K.deletion q).OrdTetrahedron => σ.toFun ∈ deleteOrderings P q)
        OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
        σ t := by
  intro h
  have hface : IsFaceOf t σ := by
    unfold IsCovectorSlot at h
    unfold IsFaceOf
    split_ifs at h <;> tauto
  obtain ⟨w, hw, hv, -, h2⟩ := exists_opposite_vertex (hP.deletion q) σ t hface
  have hf : insert w t.verts ∈ (K.deletion q).faces := hv ▸ σ.verts_mem
  have hwq := ne_of_insert_mem_deletion hf
  have htq : insert q t.verts ∈ K.faces := image_coneTuple q t ▸ (hP.1 _ ht).2
  have hiff : coneTuple w t ∈ P ↔ coneTuple q t ∉ P :=
    coneTuple_mem_iff_not (K := K) hP ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩ hwq hw hf.1
      t.verts_mem.2 htq
  exact hiff.1 (h2.1 h).1 ht

end PreAbstractSimplicialComplex
