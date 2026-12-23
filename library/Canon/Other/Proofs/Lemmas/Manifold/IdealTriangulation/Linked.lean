import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Dart

/-!
# The faces of a connected triangulated surface are linked

When all marked points lie on the boundary of a connected surface, the surface less these points
is connected, and the open faces and edge stars of a part closed under gluing are open and closed
in it.

## Main results

* `Canon.IdealTriangulation.linked_of_connected`: any two faces are joined across edges.
-/

noncomputable section

open scoped Manifold
open Set

namespace Canon

namespace MarkedSurface

/-- Less its marked points, a connected surface marked on the boundary stays connected. -/
theorem isPreconnected_compl_marked (S : MarkedSurface) [PreconnectedSpace S.carrier]
    (hS : S.BoundaryMarked) : IsPreconnected (S.marked : Set S.carrier)ᶜ := by
  have h := isTopologicalManifold (S := S)
  refine h.isPreconnected_manifoldInterior.subset_closure (fun x hx hm => ?_)
    (by simp [h.dense_manifoldInterior.closure_eq])
  have hb : x ∈ (𝓡∂ 2).boundary S.carrier := hS hm
  rw [← manifoldBoundary_eq_boundary] at hb
  exact hb hx

end MarkedSurface

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The open faces of a set of faces with the stars of their edges. -/
private def part (L : Set (Fin T.numFaces)) : Set S.carrier :=
  (⋃ f ∈ L, T.openFace f) ∪ ⋃ (f ∈ L) (n : Fin 3), T.edgeStar (T.side f n)

/-- Sets of faces without a common edge have disjoint parts. -/
private theorem disjoint_part {L M : Set (Fin T.numFaces)}
    (h : ∀ f ∈ L, ∀ g ∈ M, f ≠ g ∧ ∀ m n, T.side f m ≠ T.side g n) :
    Disjoint (T.part L) (T.part M) := by
  simp only [part, disjoint_union_left, disjoint_union_right, disjoint_iUnion_left,
    disjoint_iUnion_right]
  refine ⟨fun g hg => ⟨fun f hf => T.face_disjoint (h f hf g hg).1, fun f hf n => ?_⟩,
    fun g hg n => ⟨fun f hf => ?_, fun f hf m => T.edgeStar_disjoint ((h f hf g hg).2 m n)⟩⟩
  · refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨k, hk, -⟩ := T.exists_sector_of_mem_edgeStar hx hy
    exact (h f hf g hg).2 n k hk.symm
  · refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨k, hk, -⟩ := T.exists_sector_of_mem_edgeStar hy hx
    exact (h f hf g hg).2 k n hk

/-- **Connected surfaces have linked faces.** -/
theorem linked_of_connected [PreconnectedSpace S.carrier] (hS : S.BoundaryMarked)
    (f g : Fin T.numFaces) : T.gluing.Linked univ f g := by
  set L : Set (Fin T.numFaces) := {h | T.gluing.Linked univ f h}
  have hsep : ∀ p ∈ L, ∀ q ∈ Lᶜ, p ≠ q ∧ ∀ m n, T.side p m ≠ T.side q n := fun p hp q hq => by
    refine ⟨fun e => hq (e ▸ hp), fun m n e => hq ?_⟩
    have hne : (p, m) ≠ (q, n) := fun e' => hq (show q ∈ L from (Prod.mk.inj e').1 ▸ hp)
    exact TriangleGluing.Linked.trans hp
      (TriangleGluing.Glued.linked (G := T.gluing) (a := (p, m)) (b := (q, n))
        ⟨hne, e, mem_univ _⟩)
  have hop : ∀ M, IsOpen (T.part M) := fun M =>
    (isOpen_biUnion fun p _ => T.isOpen_openFace p).union
      (isOpen_biUnion fun p _ => isOpen_iUnion fun n => T.isOpen_edgeStar _)
  have hmem : ∀ {M : Set (Fin T.numFaces)} {p}, p ∈ M → T.openFace p ⊆ T.part M := fun hp x hx =>
    .inl (mem_biUnion hp hx)
  have hcov : (S.marked : Set S.carrier)ᶜ ⊆ T.part L ∪ T.part Lᶜ := fun x hx => by
    rcases T.exists_mem_openFace_or_edgeStar hx with ⟨p, hp⟩ | ⟨i, hi⟩
    · exact (em (p ∈ L)).imp (fun h => hmem h hp) fun h => hmem h hp
    · obtain ⟨⟨p, k⟩, hk⟩ := T.exists_side_eq i
      refine (em (p ∈ L)).imp (fun h => ?_) fun h => ?_ <;>
        exact .inr (mem_biUnion h (mem_iUnion.2 ⟨k, by rwa [show T.side p k = i from hk]⟩))
  have hoff : ∀ p, ∀ x ∈ T.openFace p, x ∈ (S.marked : Set S.carrier)ᶜ := fun p x hx hm =>
    disjoint_left.1 (T.disjoint_openFace_skeleton p) hx (.inl hm)
  obtain ⟨x, hx⟩ := T.openFace_nonempty f
  have hA := (S.isPreconnected_compl_marked hS).subset_left_of_subset_union (hop L) (hop Lᶜ)
    (T.disjoint_part hsep) hcov ⟨x, hoff f x hx, hmem (TriangleGluing.Linked.refl _ : f ∈ L) hx⟩
  obtain ⟨y, hy⟩ := T.openFace_nonempty g
  by_contra hg
  exact disjoint_left.1 (T.disjoint_part hsep) (hA (hoff g y hy)) (hmem hg hy)

end IdealTriangulation

end Canon
