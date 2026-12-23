/-
A complex with a product part as a small list of tetrahedra over a model of the base.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelMarks
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelPieces

/-!
# A product part replaced by the product over a small model

A list of tetrahedra with a product over a flag surface as a part is carried onto a list with six
tetrahedra over each triangle of a model of the surface and the simplices with a label outside.
The map and its inverse have boundedly many pieces, fixed labels keep their weights, and the ends
and the unions of boundary components go to subcomplexes.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_productModel`.
-/

open Set Function Manifold3 AbstractSimplicialComplex

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- **A product part over a small model.** -/
theorem exists_productModel {Φ : Type} [Fintype Φ] {B : FlagSurface Φ} [Fintype B.CellPoint]
    [DecidableEq B.CellPoint] {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {L : ProductLabels B (d.1 + 1)} (hL : L.IsSeparatedPart d.2) {s K : ℕ}
    (M : BaseModel L (L.IsSpecialCell d.2) s K) (hM : M.HasLoneVertices) :
    ∃ (d' : ℕ × List (List ℕ)) (h : (Fin (d.1 + 1) → ℝ) → Fin (d'.1 + 1) → ℝ)
      (g : (Fin (d'.1 + 1) → ℝ) → Fin (d.1 + 1) → ℝ) (ρ : Fin (d.1 + 1) → Fin (d'.1 + 1)),
      IsTetrahedronList d' ∧
      d'.2.length ≤ {m | m ∈ d.2 ∧ ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j}.ncard + 6 * s ∧
      d'.1 ≤ 4 * d'.2.length ∧
      BijOn h (tetrahedraSpace d) (tetrahedraSpace d') ∧
      InvOn g h (tetrahedraSpace d) (tetrahedraSpace d') ∧
      ContinuousOn h (tetrahedraSpace d) ∧ ContinuousOn g (tetrahedraSpace d') ∧
      HasPiecesOn ((Fintype.card Φ * s + 1) * (729 * K + 1)) h (tetrahedraSpace d) ∧
      HasPiecesOn ((Fintype.card Φ * s + 1) * (729 * K + 1)) g (tetrahedraSpace d') ∧
      (∀ x ∈ tetrahedraSpace d, (∀ i, x i ≠ 0 → L.IsFixed d.2 i) → h x = pushWeights ρ x) ∧
      ∀ (P : Fin (d.1 + 1) → Prop) (ends : Bool) (C : Set B.CellPoint),
        (∀ φ k l, P (L.lab φ k l) ↔ (ends = true → l ≠ none) ∧ B.cellPoint φ k ∈ C) →
        (∃ G : Finset (Finset M.Vertex), M.map '' B.markedPoints C = trianglesSpace ↑G) →
          ∃ F : Finset (Finset (Fin (d'.1 + 1))),
            (∀ f ∈ F, (∃ m ∈ d'.2, ∀ v ∈ f, (v : ℕ) ∈ m) ∧
              (ends = true → (∀ m ∈ d.2, {i : Fin (d.1 + 1) | (i : ℕ) ∈ m ∧ P i}.ncard ≤ 3) →
                f.card ≤ 3)) ∧
            h '' {x ∈ tetrahedraSpace d | ∀ i, x i ≠ 0 → P i} = ⋃ f ∈ F, closedFace f := by
  classical
  obtain ⟨hcont, hK, g₀, hinv, hgcont, hgK⟩ := BaseModel.pieces_modelMap (M := M) hL hM
  have hbij := BaseModel.bijOn_modelMap (M := M) hL hM
  obtain ⟨d', e, R, hlist, hcard, hlen, he, hR, hface⟩ := exists_labelList M.modelSimplices
    fun t ht => BaseModel.card_of_mem_modelSimplices hd hL hM ht
  have hRmaps : MapsTo R (tetrahedraSpace d') (trianglesSpace ↑M.modelSimplices) := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := he.surjOn hu
    rwa [hR x hx]
  refine ⟨d', pushWeights e ∘ M.modelMap, g₀ ∘ R, e ∘ Sum.inl, hlist,
    hlen ▸ M.card_modelSimplices, hlen ▸ hcard, he.comp hbij, ⟨fun x hx => ?_, fun u hu => ?_⟩,
    (LinearMap.continuous_of_finiteDimensional _).comp_continuousOn hcont,
    hgcont.comp (LinearMap.continuous_of_finiteDimensional _).continuousOn hRmaps,
    (((hasPiecesOn_affine (pushWeights e).toAffineMap univ).comp hK (mapsTo_univ _ _)).mono
      (one_mul _).le),
    ((hgK.comp (hasPiecesOn_affine R.toAffineMap (tetrahedraSpace d')) hRmaps).mono
      (mul_one _).le),
    fun x hx hfix => ?_, fun P ends C hP hC => ?_⟩
  · rw [comp_apply, comp_apply, hR _ (hbij.mapsTo hx), hinv.1 hx]
  · obtain ⟨a, ha, rfl⟩ := he.surjOn hu
    rw [comp_apply, comp_apply, hR a ha, hinv.2 ha]
  · rw [comp_apply, BaseModel.modelMap_eq_push hL hx hfix]
    rw [pushWeights_apply Sum.inl x, map_sum, pushWeights_apply]
    simp only [pushWeights_single, comp_apply]
  · obtain ⟨F, hF, himg⟩ := BaseModel.exists_marked_faces hL hM hP hC
    refine ⟨F.image fun f => f.image e, fun f hf => ?_, ?_⟩
    · obtain ⟨f, hf', rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨⟨t, ht, hft⟩, hthree⟩ := hF f hf'
      exact ⟨(hface t ht f hft).1, fun he hP => Finset.card_image_le.trans (hthree he hP)⟩
    · rw [image_comp, himg, trianglesSpace, image_iUnion₂, Finset.set_biUnion_finset_image]
      refine iUnion₂_congr fun f hf => ?_
      obtain ⟨⟨t, ht, hft⟩, -⟩ := hF f hf
      exact (hface t ht f hft).2

end LowDimensionalTopology.Tower.Bundle
