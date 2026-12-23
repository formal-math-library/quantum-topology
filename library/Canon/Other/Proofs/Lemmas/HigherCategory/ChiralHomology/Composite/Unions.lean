import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesHypotheses
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.OpenValues
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ExtensionPullback

/-!
# Unions of open subsets of one manifold

A section over discs and families which inverts the maps of tuples over one simplex keeping every
index and covering their targets, restricted to the open subsets of a manifold in `ℝ^N × ℝ^n`,
sends the passage from open subsets to their unions to equivalences.

## Main results

* `Canon.DiscsAndOpens.isEquivalenceEdge_restrictSection_union`
-/

open CategoryTheory Opposite Simplicial Set

universe u

namespace Canon

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}

/-- A map of tuples of open subsets onto the unions of their members covers the tuple of members
over the point. -/
theorem OpenTuple.covers_toFamilyTuple {U V : OpenTuple M.carrier} (f : U ⟶ V)
    (hV : ∀ j, V.member j = ⨆ i : {i // f.1.toFun i = some j}, U.member i.1) :
    Bordism.PieceValues.Covers ((OpenTuple.toFamilyTuple M).map f) := by
  rintro j p ⟨-, ⟨q, hq, rfl⟩, hp⟩
  rw [hV j] at hq
  obtain ⟨⟨i, hi⟩, hqi⟩ := TopologicalSpace.Opens.mem_iSup.1 hq
  exact ⟨i, hi, p, ⟨q.1, ⟨q, hqi, rfl⟩, hp⟩,
    Prod.ext rfl (ContinuousMap.congr_fun (TopologicalSimplex.map_id _) p.2)⟩

namespace DiscsAndOpens

variable {S : SymmetricMonoidalQuasicategory.{u}}
  {H : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram}

/-- **Unions of open subsets.** A section inverting the covering maps of tuples which keep every
index sends the passage from open subsets to their unions to equivalences. -/
theorem isEquivalenceEdge_restrictSection_union
    (hunion : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → (∀ i, φ.map.toFun i ≠ none) → Bordism.PieceValues.Covers φ →
        Bordism.PieceValues.InvertsTupleMap H φ)
    (e : ComposableArrows (OpenTuple M.carrier) 1)
    (hV : ∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1)
    (hne : ∀ i, e.hom.1.toFun i ≠ none) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((opensSection (restrictSection H M)).app (m := op ⦋1⦌) e)) := by
  have h := hunion ((OpenTuple.toFamilyTuple M).map e.hom) rfl rfl hne
    (OpenTuple.covers_toFamilyTuple e.hom hV)
  have key : ((restrictSection H M).app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e)) =
      H.app (m := op ⦋1⦌) ((DiscsAndFamilies.ofFamilies n).ofNerve.app (op ⦋1⦌)
        ((nerveMap (OpenTuple.toFamilyTuple M)).app _ e)) :=
    restrictSection_app_ofOpens H e
  have he : (nerveMap (OpenTuple.toFamilyTuple M)).app (op ⦋1⦌) e =
      (ComposableArrows.mk₁ ((OpenTuple.toFamilyTuple M).map e.hom) :
        (CategoryTheory.nerve (FamilyTuple n)) _⦋1⦌) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [Bordism.PieceValues.InvertsTupleMap, ← he] at h
  show SSet.IsEquivalenceEdge_o
    (SSet.Edge.mk' ((restrictSection H M).app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e)))
  rw [key]
  exact h

end DiscsAndOpens

end Canon
