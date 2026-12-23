/-
The free faces of a complex glued from its tetrahedra.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexLink
import Canon.Lemmas.TuraevViro.Simplicial.FirstSides
import Canon.Lemmas.TuraevViro.Simplicial.Links

/-!
# The free faces of a complex glued from its tetrahedra

The faces on the boundary of the glued tetrahedra are the triangles of the complex that lie in
exactly one tetrahedron.

## Main results

* `PreAbstractSimplicialComplex.injective_faceTriangle`, `mem_range_faceTriangle_iff`: free faces
  and triangles.
-/

namespace PreAbstractSimplicialComplex

open TuraevViro

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {hQ : L.IsOrientation Q} (hL : ∀ v, ((cellGluing hQ).IsBoundaryVertex v →
    (cellGluing hQ).twiceLinkEulerChar v = 2) ∧ (¬ (cellGluing hQ).IsBoundaryVertex v →
    (cellGluing hQ).twiceLinkEulerChar v = 4))

/-- A face is free if its triangle lies in no other tetrahedron. -/
theorem forall_not_isInterior_iff {σ : L.OrdTetrahedron} {i : Fin 4} :
    (∀ d, (cellManifold hL).toCellGluing.faceOf d = ⟨σ, i⟩ →
      ¬ (cellManifold hL).toCellGluing.IsInterior d) ↔
    ∀ τ : L.OrdTetrahedron, (σ.triangle i).verts ⊆ τ.verts → τ = σ := by
  have h : ∀ x : L.Side, (cellGluing hQ).IsInterior x ↔ ∃ τ : L.OrdTetrahedron,
      (x.1.triangle ((cellSphere Q x.1).face x.2)).verts ⊆ τ.verts ∧ τ ≠ x.1 := fun x => by
    rw [isInterior_iff, exists_areGlued_iff_exists_ne hQ, ← verts_triangle_face hQ]
  constructor
  · intro hf τ hτ
    obtain ⟨d, rfl⟩ := (cellSphere Q σ).face_surjective i
    exact by_contra fun hne => hf ⟨σ, d⟩ rfl ((h ⟨σ, d⟩).2 ⟨τ, hτ, hne⟩)
  · rintro hf ⟨σ, d⟩ ⟨⟩ hd
    obtain ⟨τ, hτ, hne⟩ := (h ⟨σ, d⟩).1 hd
    exact hne (hf τ hτ)

/-- A free face is determined by its triangle. -/
theorem injective_faceTriangle :
    Function.Injective fun f : (cellManifold hL).BoundaryFace => faceTriangle hL f.1 := by
  rintro ⟨⟨(σ : L.OrdTetrahedron), (i : Fin 4)⟩, hf⟩ ⟨⟨(τ : L.OrdTetrahedron), (j : Fin 4)⟩, hg⟩
    (h : σ.triangle i = τ.triangle j)
  obtain rfl : τ = σ := (forall_not_isInterior_iff hL).1 hf τ
    (h ▸ τ.verts_triangle j ▸ Finset.erase_subset _ _)
  have hmem : ∀ i, τ.toFun i ∈ τ.verts := fun i =>
    τ.image_toFun ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain rfl : i = j := τ.toFun_injective <| Finset.erase_injOn _ (hmem i) (hmem j) <|
    (τ.verts_triangle i).symm.trans ((congrArg OrdTriangle.verts h).trans (τ.verts_triangle j))
  rfl

/-- The triangles of the free faces are those in exactly one tetrahedron. -/
theorem mem_range_faceTriangle_iff {t : L.OrdTriangle} :
    t ∈ Set.range (fun f : (cellManifold hL).BoundaryFace => faceTriangle hL f.1) ↔
      ∃! σ : L.OrdTetrahedron, t.verts ⊆ σ.verts := by
  constructor
  · rintro ⟨⟨⟨σ, i⟩, hf⟩, rfl⟩
    exact ⟨σ, OrdTetrahedron.verts_triangle σ i ▸ Finset.erase_subset _ _,
      (forall_not_isInterior_iff hL).1 hf⟩
  · rintro ⟨σ, hσ, hu⟩
    obtain ⟨v, hv, ht⟩ := Finset.exists_eq_insert_iff.2 ⟨hσ, by rw [t.card_verts, σ.card_verts]⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1
      (σ.image_toFun.trans ht.symm ▸ Finset.mem_insert_self v _)
    obtain rfl : σ.triangle i = t := OrdTriangle.verts_injective <| by
      rw [σ.verts_triangle, ← ht, Finset.erase_insert hv]
    exact ⟨⟨⟨σ, i⟩, (forall_not_isInterior_iff hL).2 hu⟩, rfl⟩

end PreAbstractSimplicialComplex
