import Canon.Lemmas.Tangle.Higher.Colimit.EquivalencePlaceNatural
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalencePlaceTang
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceUnderlying
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMovedEnd
import Canon.Lemmas.Tangle.Higher.Colimit.SequenceUnit

/-!
# The colimit of the shifted sequences of tangles is equivalent to framed bordisms

Placing bounded tuples as tangles is a right inverse up to homotopy of the comparison with framed
bordisms and a left inverse along the moves, so the comparison out of a colimit of a shifted
sequence of framed tangles is a weak equivalence at every level.

## Main results

* `HigherTangle.Bridge.isWeakEquivalence_desc_tangSequence`: every level of every shifted
  sequence.
* `HigherTangle.Bridge.isWeakEquivalence_colimitToBord_app`: the framed bordisms are the direct
  limit of the framed tangle categories.
-/

open CategoryTheory Limits Simplicial Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {m k : ℕ} (K₀ : Fin (m + k) → SimplexCategory)

/-- The tangle placed for a bounded tuple of the stage `k + r`. -/
noncomputable def stagePlace (r : ℕ) (L : SimplexCategoryᵒᵖ)
    (p : (stageTuples K₀ (k + r)).obj L) (h : IsBoundedTuple r p) :
    StageSimplex K₀ (k + r) L.unop.len :=
  placeTang (K := stageIndex K₀ (k + r)) (p := p) (q := m + k) h
    (fun i hi => len_insertIndexIter_of_le K₀ (k + r) i (le_trans (Nat.le_add_right m k) hi))
    (Nat.add_assoc m k r).le (Nat.le_add_left k m)

/-- The placed tangle is placed for its tuple. -/
theorem isPlaced_stagePlace (r : ℕ) (L : SimplexCategoryᵒᵖ)
    (p : (stageTuples K₀ (k + r)).obj L) (h : IsBoundedTuple r p) :
    IsPlaced (K := stageIndex K₀ (k + r)) (m + k) r (Nat.le_add_left k m)
      (shift_le_stage m k r) (stagePlace K₀ r L p h) p :=
  isPlaced_placeTang (K := stageIndex K₀ (k + r)) (p := p) h _ _ _

/-- Placing is natural in the simplex. -/
theorem stagePlace_map (r : ℕ) {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (stageTuples K₀ (k + r)).obj L) (h : IsBoundedTuple r p) :
    ((Tang 0 (m + (k + r)) k).obj (op (stageIndex K₀ (k + r)))).map f (stagePlace K₀ r L p h) =
      stagePlace K₀ r L' ((stageTuples K₀ (k + r)).map f p) (h.spatial f.unop.toOrderHom) :=
  placeTang_spatial (K := stageIndex K₀ (k + r)) (p := p) f.unop.toOrderHom h _ _ _

/-- Placing commutes with stabilisation. -/
theorem stagePlace_succ (r : ℕ) (L : SimplexCategoryᵒᵖ)
    (p : (stageTuples K₀ (k + r)).obj L) (h : IsBoundedTuple r p) :
    ((Tang.stabilisationDelooped (m + (k + r)) k).app (op (stageIndex K₀ (k + r)))).app L
        (stagePlace K₀ r L p h) =
      stagePlace K₀ (r + 1) L ((stageTransport K₀ (k + r) (k + (r + 1))).app L p)
        (isBoundedTuple_map_eqToHom _ p h.succ) := by
  have he := map_eqToHom_entries ((deloopIndex_insertIndexIter K₀ (k + r)).trans
    (deloopIndex_insertIndexIter K₀ (k + (r + 1))).symm) p
  exact placeTang_insertCoord (K := stageIndex K₀ (k + r)) (p := p)
    (p' := (stageTransport K₀ (k + r) (k + (r + 1))).app L p) h
    (isBoundedTuple_map_eqToHom _ p h.succ) _ _ _ _ he.1 he.2

/-- The comparison at a level of tangles is a weak equivalence. -/
theorem isWeakEquivalence_desc_tangSequence_one {c : Cocone (tangSequence m k)}
    (hc : IsColimit c) :
    IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)) := by
  obtain ⟨g, hg, hgx⟩ := exists_placeMap K₀ hc (stagePlace K₀) (stagePlace_succ K₀)
    (stagePlace_map K₀) (fun r L p _ t => stageTupleMove K₀ r L p t)
    (fun r L p _ t => stageTupleMove_succ K₀ r L p t)
    (fun r L L' f p _ t => stageTupleMove_map K₀ r f p t)
    (fun r L p _ => stageTupleMove_zero K₀ r L p)
    (fun r L p h => stageTupleMove_one K₀ r L p _ (isPlaced_stagePlace K₀ r L p h))
  exact isWeakEquivalence_desc_tangSequence_one_of_place hc _ (isPlaced_stagePlace K₀) g hg hgx

/-- **The comparison out of a colimit of a shifted sequence of framed tangles with framed
bordisms is a weak equivalence at every level.** -/
theorem isWeakEquivalence_desc_tangSequence {c : Cocone (tangSequence m k)} (hc : IsColimit c)
    (X : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app X) := by
  obtain ⟨i, K⟩ := X
  fin_cases i
  · exact isWeakEquivalence_desc_tangSequence_zero K hc
  · exact isWeakEquivalence_desc_tangSequence_one K.unop hc

/-- **The framed bordisms are the direct limit of the framed tangle categories.** -/
theorem isWeakEquivalence_colimitToBord_app (k : ℕ) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Tang.colimitToBord k).app K) :=
  isWeakEquivalence_colimitToBord_app_of_desc K
    (isWeakEquivalence_desc_tangSequence (m := 0) (colimit.isColimit _) (underlyingLevel k K))

end HigherTangle.Bridge
