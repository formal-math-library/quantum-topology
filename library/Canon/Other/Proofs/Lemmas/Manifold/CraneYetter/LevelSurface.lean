import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Facets
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Regions

/-!
# The level set of a combinatorial 4-manifold

The level set of a combinatorial 4-manifold is covered by one part inside each 4-simplex and one
solid torus over each triangle. Two parts inside 4-simplices meet in the part of a tetrahedron
that has them on its two sides; a torus touches the parts inside the 4-simplices at its triangle
along its rim.

## Main results

* `Canon.CraneYetter.levelSet_eq_iUnion`
* `Canon.CraneYetter.mem_simplexPiece_face_iff`
* `Canon.CraneYetter.exists_tetrahedron_of_mem_inter`
* `Canon.CraneYetter.subset_of_mem_triangleTorus`, `exists_simplexPiece_of_drop_eq`
-/

noncomputable section

namespace Canon.CraneYetter

open Set OrderedSimplicialComplex
open PLSmoothing (positiveSupport mem_positiveSupport positiveSupport_mem_faces nonneg_of_mem
  eq_zero_of_notMem_positiveSupport)

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {c d : ℝ} {x : V → ℝ}

/-- The parts inside the 4-simplices and the tori over the triangles cover the level set. -/
theorem levelSet_eq_iUnion (hd : 0 < d) :
    levelSet W.toAbstractSimplicialComplex c =
      (⋃ t : W.Simplex 4, simplexPiece W.toAbstractSimplicialComplex c d t.vertices) ∪
        ⋃ s : W.Simplex 2, triangleTorus W.toAbstractSimplicialComplex c d s.vertices := by
  refine Subset.antisymm (fun x hx => ?_)
    (union_subset (iUnion_subset fun _ _ h => h.1) (iUnion_subset fun _ _ h => h.1))
  have hV := W.five_le_card_of_mem_faces (positiveSupport_mem_faces hx.1)
  have hpure : ∀ g ∈ W.faces, ∃ f ∈ W.faces, g ⊆ f ∧ f.card = 5 := fun g hg => by
    obtain ⟨t, ht⟩ := W.exists_simplex_four_superset hg
    exact ⟨t.vertices, t.2.2, ht, t.card_vertices⟩
  rw [levelSet_eq_union (by omega) hd hpure] at hx
  simp only [mem_union, mem_iUnion] at hx ⊢
  rcases hx with ⟨f, ⟨hf, hfc⟩, h⟩ | ⟨f, ⟨hf, hfc⟩, h⟩
  · obtain ⟨t, ht⟩ := exists_simplex (K := W.toOrderedSimplicialComplex) (n := 4) hf hfc
    exact Or.inl ⟨t, ht.symm ▸ h⟩
  · obtain ⟨s, hs⟩ := exists_simplex (K := W.toOrderedSimplicialComplex) (n := 2) hf hfc
    exact Or.inr ⟨s, hs.symm ▸ h⟩

/-- In the part inside a 4-simplex the part of a facet is where the coordinate of the opposite
vertex vanishes. -/
theorem mem_simplexPiece_face_iff (t : W.Simplex 4) (i : Fin 5)
    (hx : x ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices) :
    x ∈ simplexPiece W.toAbstractSimplicialComplex c d (t.face i).vertices ↔ x (t.1 i) = 0 := by
  rw [Simplex.vertices_face]
  refine ⟨fun h => h.2.2 _ (Finset.notMem_erase _ _), fun h => ⟨hx.1, hx.2.1, fun v hv => ?_⟩⟩
  rcases eq_or_ne v (t.1 i) with rfl | hne
  · exact h
  · exact hx.2.2 v fun hvt => hv (Finset.mem_erase.2 ⟨hne, hvt⟩)

/-- A point in the parts of two 4-simplices lies in that of a tetrahedron between them. -/
theorem exists_tetrahedron_of_mem_inter (hcd : 3 * d + c < 1) {t t' : W.Simplex 4}
    (hne : t ≠ t') (hx : x ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices ∩
      simplexPiece W.toAbstractSimplicialComplex c d t'.vertices) :
    ∃ τ : W.Simplex 3, x ∈ simplexPiece W.toAbstractSimplicialComplex c d τ.vertices ∧
      ({t, t'} : Set (W.Simplex 4)) ⊆ range fun b => (W.coface τ b).1 := by
  rw [simplexPiece_inter] at hx
  have hV := W.five_le_card_of_mem_faces t.2.2
  have h4 := four_le_card_of_mem_simplexPiece (by omega) hcd hx
  have hlt : (t.vertices ∩ t'.vertices).card < t.vertices.card := by
    refine Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne fun h => hne ?_)
    exact Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le
      (Finset.inter_eq_left.1 h) (by rw [t.card_vertices, t'.card_vertices]))
  rw [t.card_vertices] at hlt
  obtain ⟨τ, hτ⟩ := exists_simplex (K := W.toOrderedSimplicialComplex) (n := 3)
    ((W.isRelLowerSet_faces t.2.2).2 Finset.inter_subset_left
      (Finset.card_pos.1 (show 0 < (t.vertices ∩ t'.vertices).card by omega)))
    (show (t.vertices ∩ t'.vertices).card = 3 + 1 by omega)
  have hside : ∀ s : W.Simplex 4, τ.vertices ⊆ s.vertices →
      s ∈ range fun b => (W.coface τ b).1 := fun s hs => by
    obtain ⟨v, hvs, hvτ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show τ.vertices.card < s.vertices.card by rw [τ.card_vertices, s.card_vertices]; norm_num)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvs
    have hτs : s.face i = τ := Simplex.eq_of_vertices_eq (by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · rw [Simplex.vertices_face]
        exact Finset.subset_erase.2 ⟨hs, hvτ⟩
      · rw [τ.card_vertices, (s.face i).card_vertices])
    exact ⟨_, congrArg Prod.fst (hτs ▸ W.coface_face s i)⟩
  exact ⟨τ, hτ.symm ▸ hx, insert_subset (hside t (hτ.symm ▸ Finset.inter_subset_left))
    (singleton_subset_iff.2 (hside t' (hτ.symm ▸ Finset.inter_subset_right)))⟩

/-- A torus meets the part inside a 4-simplex only where its triangle lies in the simplex. -/
theorem subset_of_mem_triangleTorus (hd : 0 < d) {s : W.Simplex 2} {t : W.Simplex 4}
    (hxs : x ∈ triangleTorus W.toAbstractSimplicialComplex c d s.vertices)
    (hxt : x ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices) :
    s.vertices ⊆ t.vertices := by
  intro p hp
  by_contra hpt
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.vertices.card < t.vertices.card by rw [s.card_vertices, t.card_vertices]; norm_num)
  linarith [hxs.2 p hp v hv, hxt.2.2 p hpt, nonneg_of_mem hxs.1.1 v]

/-- A torus meets the part inside a 4-simplex in its points of drop `d` that the simplex
carries. -/
theorem mem_simplexPiece_iff_drop_eq {s : W.Simplex 2} (t : W.Simplex 4)
    (hxs : x ∈ triangleTorus W.toAbstractSimplicialComplex c d s.vertices) :
    x ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices ↔
      drop x = d ∧ ∀ v ∉ t.vertices, x v = 0 :=
  mem_simplexPiece_iff_of_mem_triangleTorus
    ((Nat.le_succ 4).trans (W.five_le_card_of_mem_faces t.2.2)) s.card_vertices hxs

/-- Each rim point of a torus lies in the part inside some 4-simplex at its triangle. -/
theorem exists_simplexPiece_of_drop_eq (hd : 0 < d) {s : W.Simplex 2}
    (hxs : x ∈ triangleTorus W.toAbstractSimplicialComplex c d s.vertices) (hx : drop x = d) :
    ∃ t : W.Simplex 4, s.vertices ⊆ t.vertices ∧
      x ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices := by
  obtain ⟨t, ht⟩ := W.exists_simplex_four_superset (positiveSupport_mem_faces hxs.1.1)
  have hmem : x ∈ simplexPiece W.toAbstractSimplicialComplex c d t.vertices :=
    ⟨hxs.1, hx.le, fun v hv =>
      eq_zero_of_notMem_positiveSupport hxs.1.1 fun h => hv (ht h)⟩
  exact ⟨t, subset_of_mem_triangleTorus W hd hxs hmem, hmem⟩

end Canon.CraneYetter
