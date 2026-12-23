import Canon.PrTensor.Presentation.Proofs.Model.CellEquivalence
import Canon.PrTensor.Presentation.Proofs.Model.EndsLift

/-!
# Extending morphisms from the ends of a bimodule category

Morphisms starting at the level diagrams of the two tensor categories of a bimodule category are, up
to icons, the ends of a morphism to the diagram of another one all of whose functors are
equivalences.

## Main results

* `PrTensor.exists_levelHom_of_ends`
-/

universe w

noncomputable section

open CategoryTheory Simplicial BraidedDualizability.TensModel
open BraidedDualizability.TensModel.TensorCatBimodule

namespace PrTensor

variable {k : Type w} [Field k]

/-- A morphism followed by one that is an identity is itself. -/
theorem heq_comp_of_heq_id {P : Type} [Preorder P] {A B B' B'' : Collage k P} (h' : B' = B)
    (h'' : B'' = B) {F : CollageHom A B'} {G : CollageHom A B} {H : CollageHom B' B''} (hF : F ≍ G)
    (hH : H ≍ CollageHom.id B) : F.comp H ≍ G := by
  subst h' h''
  cases eq_of_heq hF
  cases eq_of_heq hH
  exact heq_of_eq (CollageHom.comp_id F)

variable {C D C' D' : Canon.TensorCat.{w, w, w + 1} k}

/-- Morphisms starting at the collages of the two tensor categories of a bimodule category are, up
to icons, the ends of one whose functors are equivalences. -/
theorem exists_collageHom_of_ends (M : Canon.TensorCatBimodule C D)
    (e : CollageHom (TensorCat.collage C) (TensorCat.collage C'))
    (e' : CollageHom (TensorCat.collage D) (TensorCat.collage D')) :
    ∃ (N : Canon.TensorCatBimodule C' D')
      (F : CollageHom (collage M) (collage N)), (∀ i j h, (F.app i j h).IsEquivalence) ∧
        (∃ G, F.pullback (SimplexCategory.δ 1) ≍ G ∧ Nonempty (G ≅ e)) ∧
          ∃ G, F.pullback (SimplexCategory.δ 0) ≍ G ∧ Nonempty (G ≅ e') := by
  obtain ⟨E, F, hF, hE⟩ := Collage.exists_lift_edge (collage M)
    ![TensorCat.collage C', TensorCat.collage D'] fun | 0 => e | 1 => e'
  obtain ⟨h₀, G₀, hG₀, i₀⟩ := hE 0
  obtain ⟨h₁, G₁, hG₁, i₁⟩ := hE 1
  obtain ⟨N, H, hH, hs, ht⟩ := exists_collageHom_edge (S := C') (T := D') E h₀ h₁
  refine ⟨N, F.comp H, fun i j h ↦ ?_, ?_, ?_⟩
  · have := hF i j h
    have := hH i j h
    exact inferInstanceAs (F.app i j h ⋙ H.app i j h).IsEquivalence
  · rw [SimplexCategory.δ_one_eq_const]
    exact ⟨G₀, heq_comp_of_heq_id h₀ rfl hG₀ hs, i₀⟩
  · rw [SimplexCategory.δ_zero_eq_const]
    exact ⟨G₁, heq_comp_of_heq_id h₁ rfl hG₁ ht, i₁⟩

/-- Morphisms starting at the level diagrams of the two tensor categories of a bimodule category
are, up to icons, the ends of one whose functors are equivalences. -/
theorem exists_levelHom_of_ends (M : Canon.TensorCatBimodule C D)
    (e : LevelHom (LevelData.ofCollage (TensorCat.collage C))
      (LevelData.ofCollage (TensorCat.collage C')))
    (e' : LevelHom (LevelData.ofCollage (TensorCat.collage D))
      (LevelData.ofCollage (TensorCat.collage D'))) :
    ∃ (N : Canon.TensorCatBimodule C' D')
      (F : LevelHom (moritaLevel M).1 (moritaLevel N).1),
      (∀ S i j h, ((F.hom S).app i j h).IsEquivalence) ∧
        (∃ G, F.pullback (ColourMap.id 1) (SimplexCategory.δ 1).toOrderHom ≍ G ∧
          Nonempty (G ≅ e)) ∧
        ∃ G, F.pullback (ColourMap.id 1) (SimplexCategory.δ 0).toOrderHom ≍ G ∧
          Nonempty (G ≅ e') := by
  obtain ⟨N, F, hF, ⟨G, hG, ⟨i⟩⟩, G', hG', ⟨i'⟩⟩ := exists_collageHom_of_ends M
    ((LevelHom.atPoint _ _).obj e) ((LevelHom.atPoint _ _).obj e')
  refine ⟨N, LevelHom.ofCollageHom F, moritaCondition.isEquivalence_app (L := moritaLevel M)
    (L' := moritaLevel N) _ hF, ⟨LevelHom.ofCollageHom G, ?_, ?_⟩, LevelHom.ofCollageHom G', ?_, ?_⟩
  · exact (LevelHom.pullback_ofCollageHom _ _).trans
      (LevelHom.heq_ofCollageHom (collage_source M) (collage_source N) hG)
  · exact ⟨(LevelHom.atPoint _ _).preimageIso i⟩
  · exact (LevelHom.pullback_ofCollageHom _ _).trans
      (LevelHom.heq_ofCollageHom (collage_target M) (collage_target N) hG')
  · exact ⟨(LevelHom.atPoint _ _).preimageIso i'⟩

end PrTensor
