/-
The free faces of a triangulated cobordism.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.TuraevViro.Simplicial.FreeFaces
import Canon.Lemmas.TuraevViro.Simplicial.Realisation
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# The free faces of a triangulated cobordism

The tetrahedra of a triangulated cobordism are glued along the triangles that two of them share. The
free faces that are left are the triangles of the two surfaces at its ends.

## Main definitions

* `TuraevViro.RelativeComplex.endFace`: the triangles of the two surfaces, as free faces.
-/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex

namespace TuraevViro.RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

/-- The vertices of the image of an edge. -/
theorem verts_mapEdge {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {f : Fin p → Fin m}
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (e : A.OrdEdge) :
    (mapEdge f hf hA e).verts = e.verts.image f := by
  simp [mapEdge, OrdEdge.verts]

/-- The vertices of the image of a triangle. -/
theorem verts_mapTriangle {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {f : Fin p → Fin m}
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (t : A.OrdTriangle) :
    (mapTriangle f hf hA t).verts = t.verts.image f := by
  simp [mapTriangle, OrdTriangle.verts]

/-- Increasing maps of the vertices are one-to-one on triangles. -/
theorem injective_mapTriangle {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {f : Fin p → Fin m}
    (hf : StrictMono f) (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) :
    Function.Injective (mapTriangle f hf hA) := fun t u h => OrdTriangle.verts_injective <|
  Finset.image_injective hf.injective <| by
    rw [← verts_mapTriangle hf hA, h, verts_mapTriangle]

variable (W : RelativeComplex S S' L Q)

/-- The triangles of the two surfaces, as triangles of the cobordism. -/
def endTriangle : K.OrdTriangle ⊕ K'.OrdTriangle → L.OrdTriangle :=
  Sum.elim (mapTriangle W.source W.source_strictMono W.image_source_mem)
    (mapTriangle W.target W.target_strictMono W.image_target_mem)

/-- The vertices of a triangle of the first surface. -/
theorem verts_endTriangle_inl (t : K.OrdTriangle) :
    (W.endTriangle (.inl t)).verts = t.verts.image W.source :=
  verts_mapTriangle W.source_strictMono W.image_source_mem t

/-- The vertices of a triangle of the second surface. -/
theorem verts_endTriangle_inr (t : K'.OrdTriangle) :
    (W.endTriangle (.inr t)).verts = t.verts.image W.target :=
  verts_mapTriangle W.target_strictMono W.image_target_mem t

/-- The two surfaces have no triangles in common. -/
theorem injective_endTriangle : Function.Injective W.endTriangle := by
  refine (injective_mapTriangle _ _).sumElim (injective_mapTriangle _ _) fun t u h => ?_
  have h := congrArg OrdTriangle.verts h
  rw [verts_mapTriangle, verts_mapTriangle] at h
  obtain ⟨-, d, -, hd⟩ := W.common_faces _ t.verts_mem _ u.verts_mem h
  exact absurd ((Finset.card_le_card hd).trans Finset.card_le_two) (by rw [t.card_verts]; decide)

/-- The triangles of the two surfaces are those in exactly one tetrahedron. -/
theorem mem_range_endTriangle_iff {t : L.OrdTriangle} :
    t ∈ Set.range W.endTriangle ↔ ∃! σ : L.OrdTetrahedron, t.verts ⊆ σ.verts := by
  have h := (W.boundary_faces t.verts).symm.trans (image_mem_boundary_iff
    single_one_injective.injOn (faces_onFinsupp L) t.verts_mem)
  have hc : ∀ {p : ℕ} {f : Fin p → Fin m} {a : Finset (Fin p)}, StrictMono f →
      a.image f = t.verts → a.card = 3 := fun hf ha => by
    rw [← Finset.card_image_of_injective _ hf.injective, ha, t.card_verts]
  constructor
  · intro ht
    obtain ⟨w, -, htw, hw, hσ⟩ := h.1 <| by
      obtain ⟨u | u, rfl⟩ := ht
      exacts [.inl ⟨_, u.verts_mem, (W.verts_endTriangle_inl u).symm⟩,
        .inr ⟨_, u.verts_mem, (W.verts_endTriangle_inr u).symm⟩]
    rwa [Finset.eq_of_subset_of_card_le htw (hw.trans t.card_verts.symm).le]
  · intro hσ
    obtain ⟨a, ha, hat⟩ | ⟨a, ha, hat⟩ := h.2 ⟨_, t.verts_mem, subset_rfl, t.card_verts, hσ⟩
    · obtain ⟨u, rfl⟩ := OrdTriangle.exists_verts_eq ha (hc W.source_strictMono hat)
      exact ⟨.inl u, OrdTriangle.verts_injective ((W.verts_endTriangle_inl u).trans hat)⟩
    · obtain ⟨u, rfl⟩ := OrdTriangle.exists_verts_eq ha (hc W.target_strictMono hat)
      exact ⟨.inr u, OrdTriangle.verts_injective ((W.verts_endTriangle_inr u).trans hat)⟩

/-- The triangles of the two surfaces, as free faces. -/
noncomputable def endFace (hL : ∀ v, ((cellGluing W.isOrientation).IsBoundaryVertex v →
    (cellGluing W.isOrientation).twiceLinkEulerChar v = 2) ∧
    (¬ (cellGluing W.isOrientation).IsBoundaryVertex v →
    (cellGluing W.isOrientation).twiceLinkEulerChar v = 4)) :
    K.OrdTriangle ⊕ K'.OrdTriangle ≃ (cellManifold hL).BoundaryFace :=
  (Equiv.ofInjective _ W.injective_endTriangle).trans ((Equiv.setCongr (Set.ext fun _ =>
    W.mem_range_endTriangle_iff.trans (mem_range_faceTriangle_iff hL).symm)).trans
    (Equiv.ofInjective _ (injective_faceTriangle hL)).symm)

/-- The triangle of a free face. -/
theorem faceTriangle_endFace (hL) (t : K.OrdTriangle ⊕ K'.OrdTriangle) :
    faceTriangle hL (W.endFace hL t).1 = W.endTriangle t :=
  Equiv.apply_ofInjective_symm (injective_faceTriangle hL) _

end TuraevViro.RelativeComplex
