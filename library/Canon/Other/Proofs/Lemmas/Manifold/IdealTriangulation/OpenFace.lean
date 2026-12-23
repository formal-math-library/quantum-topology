import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry

/-!
# The open faces of an ideal triangulation

The open faces are connected open sets, and together they are the complement of the skeleton of
marked points and open edges. So they are recovered from the skeleton, as its complementary
components.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Topology

namespace Canon

variable {S : MarkedSurface}

namespace IdealTriangulation

variable (T : IdealTriangulation S)

/-- The skeleton: the marked points and the open edges. -/
def skeleton : Set S.carrier := (S.marked : Set S.carrier) ∪ ⋃ i, (T.edge i).inner

/-- Open faces are connected. -/
lemma isPreconnected_openFace (f : Fin T.numFaces) : IsPreconnected (T.openFace f) := by
  have h : IsPreconnected stdTriangleInterior :=
    interior_stdTriangle ▸ convex_stdTriangle.interior.isPreconnected
  exact h.image _ ((T.face_continuousOn f).mono (interior_stdTriangle ▸ interior_subset))

/-- An open face misses the skeleton. -/
lemma disjoint_openFace_skeleton (f : Fin T.numFaces) :
    Disjoint (T.openFace f) T.skeleton := by
  refine disjoint_union_right.2 ⟨?_, disjoint_iUnion_right.2 fun i =>
    (T.edge_face_disjoint i f).symm⟩
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩
  exact T.notMem_marked f z hz

/-- An open face is not empty. -/
lemma openFace_nonempty (f : Fin T.numFaces) : (T.openFace f).Nonempty :=
  ⟨_, EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4),
    by norm_num [stdTriangleInterior], rfl⟩

/-- A connected set off the skeleton lies in one open face. -/
lemma exists_subset_openFace {C : Set S.carrier} (hC : IsPreconnected C) (hne : C.Nonempty)
    (hd : Disjoint C T.skeleton) : ∃ f, C ⊆ T.openFace f := by
  obtain ⟨x, hx⟩ := hne
  have hcover : ∀ y ∈ C, ∃ f, y ∈ T.openFace f := fun y hy => by
    rcases T.cover y with h | ⟨i, h⟩ | h
    exacts [absurd (Or.inl h) (hd.notMem_of_mem_left hy),
      absurd (Or.inr (mem_iUnion.2 ⟨i, h⟩)) (hd.notMem_of_mem_left hy), h]
  obtain ⟨f, hf⟩ := hcover x hx
  refine ⟨f, hC.subset_left_of_subset_union (T.isOpen_openFace f)
    (isOpen_biUnion fun g (_ : g ∈ ({f}ᶜ : Set _)) => T.isOpen_openFace g)
    (disjoint_iUnion₂_right.2 fun g hg => T.face_disjoint (Ne.symm hg)) (fun y hy => ?_)
    ⟨x, hx, hf⟩⟩
  obtain ⟨g, hg⟩ := hcover y hy
  rcases eq_or_ne g f with rfl | h
  · exact .inl hg
  · exact .inr (mem_biUnion h hg)

/-- A homeomorphism between two skeletons carries each open face onto an open face. -/
lemma exists_image_openFace_eq {T' : IdealTriangulation S} {φ : S.carrier ≃ₜ S.carrier}
    (h : φ '' T'.skeleton = T.skeleton) (g : Fin T'.numFaces) :
    ∃ f, φ '' T'.openFace g = T.openFace f := by
  have hd : Disjoint (φ '' T'.openFace g) T.skeleton :=
    h ▸ (T'.disjoint_openFace_skeleton g).image φ.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨f, hf⟩ := T.exists_subset_openFace
    ((T'.isPreconnected_openFace g).image φ φ.continuous.continuousOn)
    ((T'.openFace_nonempty g).image φ) hd
  have h' : φ.symm '' T.skeleton = T'.skeleton := by simp [← h, image_image]
  obtain ⟨g', hg'⟩ := T'.exists_subset_openFace
    ((T.isPreconnected_openFace f).image φ.symm φ.symm.continuous.continuousOn)
    ((T.openFace_nonempty f).image φ.symm)
    (h' ▸ (T.disjoint_openFace_skeleton f).image φ.symm.injective.injOn (subset_univ _)
      (subset_univ _))
  obtain rfl : g' = g := by
    by_contra hne
    obtain ⟨y, hy⟩ := T'.openFace_nonempty g
    exact (T'.face_disjoint hne).notMem_of_mem_left
      (hg' ⟨φ y, hf ⟨y, hy, rfl⟩, φ.symm_apply_apply y⟩) hy
  refine ⟨f, Subset.antisymm hf fun y hy => ⟨φ.symm y, hg' ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩

/-- A face map sends exactly the corners to marked points. -/
lemma face_mem_marked_iff {f : Fin T.numFaces} {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    T.face f z ∈ S.marked ↔ z ∈ range stdTriangleVertex := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ T.face_vertex_mem_marked f k⟩
  rcases mem_stdTriangle_cases hz with hz | ⟨k, hk⟩ | ⟨k, rfl⟩
  · exact absurd h (T.notMem_marked f z hz)
  · obtain ⟨t, ht, e⟩ := (T.face_side f k).mapsTo hk
    exact absurd (e ▸ h) ((T.edge _).notMem_marked t ht)
  · exact ⟨k, rfl⟩

/-- A face map has finite fibres on the closed triangle. -/
lemma finite_face_fibre (f : Fin T.numFaces) (y : S.carrier) :
    (stdTriangle ∩ T.face f ⁻¹' {y}).Finite := by
  have hs : ∀ s : Set EuclideanPlane, InjOn (T.face f) s →
      (s ∩ T.face f ⁻¹' {y}).Finite := fun s hs =>
    Subsingleton.finite fun a ha b hb => hs ha.1 hb.1 (ha.2.trans hb.2.symm)
  refine ((hs _ (T.face_injOn f)).union ((finite_iUnion fun k => hs _ (T.face_side f k).injOn).union
    (finite_range stdTriangleVertex))).subset fun z ⟨hz, hy⟩ => ?_
  rcases mem_stdTriangle_cases hz with h | ⟨k, h⟩ | ⟨k, h⟩
  exacts [.inl ⟨h, hy⟩, .inr (.inl (mem_iUnion.2 ⟨k, h, hy⟩)), .inr (.inr ⟨k, h.symm⟩)]

end IdealTriangulation

end Canon

end
