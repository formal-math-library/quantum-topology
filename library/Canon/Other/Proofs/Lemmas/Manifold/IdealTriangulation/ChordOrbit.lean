import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FareyDeveloping

/-!
# Deck transformations keep developed sheets

Deck transformations move pieces to pieces, those of a dart keep the sheets developed from it, and
the sheet of every piece of a developed point is developed.

## Main results

* `Canon.IdealTriangulation.deckMap_mem_devDomain`
* `Canon.IdealTriangulation.isNode_of_inPiece`
-/

noncomputable section

open Set

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S) (d : Fin T.numFaces × Fin 3)
  [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]

/-- Deck transformations move pieces to pieces. -/
lemma inPiece_deckMap {e : T.CrossingSpace T.fareyCocycle} {f : Fin T.numFaces}
    {z : EuclideanSpace ℝ (Fin 2)} {a : ModularWord} (h : InPiece e f z a) (γ : ModularWord) :
    InPiece (deckMap T.fareyCocycle (Equiv.mulLeft γ) e) f z (γ * a) := by
  obtain ⟨hz, hx, ⟨hi, ha⟩ | ⟨k, hk, ha⟩⟩ := h
  · exact ⟨hz, hx, .inl ⟨hi, by rw [sheet_deckMap (T.commute_mulLeft γ), ha]; rfl⟩⟩
  · exact ⟨hz, hx, .inr ⟨k, hk, by
      rw [sheet_deckMap (T.commute_mulLeft γ), ha]; simp [mul_assoc]⟩⟩

/-- Deck transformations keep the developed sheets. -/
lemma deckMap_mem_devDomain {γ : ModularWord} (hγ : γ ∈ T.gluing.deck d)
    {e : T.CrossingSpace T.fareyCocycle} (he : e ∈ devDomain (T.IsNode d)) :
    deckMap T.fareyCocycle (Equiv.mulLeft γ) e ∈ devDomain (T.IsNode d) := by
  obtain ⟨f, z, a, hp, hN⟩ := he
  exact ⟨f, z, γ * a, T.inPiece_deckMap hp γ, (T.isNode_mul_iff d hγ f a).2 hN⟩

/-- The sheet of any piece of a developed point is developed. -/
lemma isNode_of_inPiece {e : T.CrossingSpace T.fareyCocycle} (he : e ∈ devDomain (T.IsNode d))
    {f : Fin T.numFaces} {z : EuclideanSpace ℝ (Fin 2)} {a : ModularWord} (h : InPiece e f z a) :
    T.IsNode d f a := by
  obtain ⟨g, y, b, hq, hN⟩ := he
  obtain ⟨c, hc⟩ := T.exists_isUnfoldedNode d hN
  exact ((T.isStraightTiling_fareyPos d c).mem_domain ⟨g, y, b, hq, hc⟩ h).isNode

end Canon.IdealTriangulation

end
