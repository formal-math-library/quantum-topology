import Canon.Bridge.Proofs.SmithConjecture.Engine.Simplicial
import Canon.Lemmas.Links3.Proofs.NormalSurface.ArcPattern
import Canon.SimplicialComplex.SimplicialMap

/-!
# Simplicial permutations of a complex of tetrahedra

`SmithConjecture.Engine.IsSimplicial` is said of a permutation of the vertices of a complex of
tetrahedra that keeps the tetrahedra and the order within each. These are the permutations that are
simplicial maps, in the sense of `PreAbstractSimplicialComplex.IsSimplicial`, of the complex of all
faces of the tetrahedra to itself, with the order of the vertices.

## Main results

* `Published3.Links.isSimplicial_tetraFaces_iff`
-/

namespace Published3.Links

open TetraPattern

/-- **Simplicial permutations.** A permutation of the vertices keeps the tetrahedra and the order
within each exactly when it is a simplicial map from the complex of the faces of the tetrahedra to
itself. -/
theorem isSimplicial_tetraFaces_iff {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}
    {g : Equiv.Perm V} :
    (tetraFaces K).IsSimplicial (· < ·) (tetraFaces K) (· < ·) g ↔
      SmithConjecture.Engine.IsSimplicial K g := by
  have horder : (tetraFaces K).IsVertexOrder (· < ·) := fun σ _ =>
    ⟨fun v _ => lt_irrefl v, fun _ _ _ _ _ _ => lt_trans, fun _ _ _ _ => lt_or_gt_of_ne⟩
  constructor
  · rintro ⟨-, -, hmap, hlt⟩
    have hface : ∀ s ∈ K.tets, s ∈ (tetraFaces K).faces := fun s hs => (mem_tets_iff.2 hs).1
    refine ⟨fun s hs => mem_tets_iff.1 ⟨hmap s (hface s hs), ?_⟩, fun s hs v hv w hw hvw => ?_⟩
    · rw [Finset.card_image_of_injective s g.injective, K.card_of_mem s hs]
    · exact (hlt s (hface s hs) v hv w hw hvw).resolve_left (g.injective.ne hvw.ne)
  · rintro ⟨hmap, hlt⟩
    refine ⟨horder, horder, ?_, ?_⟩
    · rintro σ ⟨hσ, s, hs, hσs⟩
      exact ⟨hσ.image g, _, hmap s hs, Finset.image_subset_image hσs⟩
    · rintro σ ⟨-, s, hs, hσs⟩ v hv w hw hvw
      exact Or.inr (hlt s hs (hσs hv) (hσs hw) hvw)

end Published3.Links
