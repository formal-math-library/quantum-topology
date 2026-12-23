import Canon.Other.Proofs.Manifold.DehnFilling

/-!
# Fillings given by their gluing maps

Closed embeddings of the space and of solid tori exhibit a filling once the tori are glued by
homeomorphisms of the torus, the pieces meet in boundary points only and the meridians go to
curves of the slopes.

## Main results

* `Canon.isDehnFillingBy_of_gluingMaps`
* `Canon.IsDehnFillingBy.map_homeomorph`: a filling carried by a homeomorphism.
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

variable {ι M N N' : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace N'] {e : ι → Torus → M} {s : ι → Slope} {j : M → N} {h : ι → SolidTorus → N}

/-- A filling from the maps by which the boundaries of the solid tori are glued. -/
theorem isDehnFillingBy_of_gluingMaps (A : ι → Torus ≃ₜ Torus) (he : ∀ i, IsEmbedding (e i))
    (hj : IsClosedEmbedding j) (hh : ∀ i, IsClosedEmbedding (h i))
    (hd : Pairwise fun i k => Disjoint (range (h i)) (range (h k)))
    (hu : ∀ x, x ∈ range j ∨ ∃ i, x ∈ range (h i))
    (hglue : ∀ i t, j (e i (A i t)) = h i (boundaryMap t))
    (hmeet : ∀ i a p, j a = h i p → p ∈ SolidTorus.boundary)
    (hs : ∀ i, (s i).IsRepresentedBy (A i '' meridian)) : IsDehnFillingBy e s j h where
  isEmbedding := he
  isClosedEmbedding := hj
  isClosedEmbedding_solidTorus := hh
  disjoint := hd
  union_eq_univ := eq_univ_of_forall fun x => (hu x).imp_right fun ⟨i, hi⟩ => mem_iUnion.2 ⟨i, hi⟩
  inter_eq i := by
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, p, hp⟩
      exact ⟨p, hmeet i a p hp.symm, hp⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨_, hglue i t⟩, mem_range_self _⟩
  image_torus i := by
    rw [← range_comp, SolidTorus.boundary, ← range_comp, ← (A i).surjective.range_comp]
    exact congrArg range (funext (hglue i))
  meridian_slope i := by
    convert hs i using 1
    ext x
    constructor
    · rintro ⟨t, ht, htx⟩
      exact ⟨t, ht, (he i).injective (hj.injective ((hglue i t).trans htx))⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hglue i t).symm⟩

/-- A filling is carried by a homeomorphism of the filled space. -/
theorem IsDehnFillingBy.map_homeomorph (hf : IsDehnFillingBy e s j h) (G : N ≃ₜ N') :
    IsDehnFillingBy e s (G ∘ j) (fun i => G ∘ h i) where
  isEmbedding := hf.isEmbedding
  isClosedEmbedding := G.isClosedEmbedding.comp hf.isClosedEmbedding
  isClosedEmbedding_solidTorus i :=
    G.isClosedEmbedding.comp (hf.isClosedEmbedding_solidTorus i)
  disjoint i k hik := by
    simp only [range_comp]
    exact disjoint_image_of_injective G.injective (hf.disjoint hik)
  union_eq_univ := by
    simp only [range_comp, ← image_iUnion, ← image_union, hf.union_eq_univ, image_univ,
      G.surjective.range_eq]
  inter_eq i := by
    simp only [range_comp, ← image_inter G.injective, hf.inter_eq i, image_comp]
  image_torus i := by rw [image_comp, image_comp, hf.image_torus i]
  meridian_slope i := by
    convert hf.meridian_slope i using 1
    rw [Function.comp_assoc, Function.comp_assoc, preimage_comp, image_comp,
      preimage_image_eq _ G.injective]

end Canon

end
