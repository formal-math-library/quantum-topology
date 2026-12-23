import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceMoveOne
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMovedTuple

/-!
# The end of the move of a tuple of framed bordisms

At the end of its move a tuple of framed bordisms is the tuple of the framed pieces of any
tangle placed for it.

## Main results

* `HigherTangle.Bridge.movedTuple_one_eq_bordTuple`, `HigherTangle.Bridge.stageTupleMove_one`.
-/

open CategoryTheory Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {M k l q r : ℕ}

section Level

variable {L : Fin (M + k) → SimplexCategory}

/-- **The end of the move is the tuple of a placed tangle.** -/
theorem movedTuple_one_eq_bordTuple {T : TangSimplex 0 M k (fun i => (L i).len) l}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
        (DeltaN.numCells ((headIndex M k).obj L)) (fun j => ((tailIndex M k).obj L j).len) l}
    (hkq : k ≤ q) (hM : q + r ≤ M)
    (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (L (Fin.castAdd k i)).len = 1)
    (hT : IsPlaced q r hkq (le_of_add_le_left hM) T p) :
    movedTuple hkq (levelCentre (K := L)) (fun _ => 1) p = T.bordTuple := by
  obtain ⟨hhead, htail, τ, hτ, hpts, hplanes⟩ := hT
  refine Subtype.ext (Prod.ext ((movedTuple_I hkq _ _ p).trans (funext fun j => (htail j).symm :))
    (funext fun β => ?_))
  have hτc : (τ ((DeltaN.cellEquiv ((headIndex M k).obj L)).symm β)).graphInf = p.1.2 β :=
    (hτ _).trans (congrArg p.1.2 ((DeltaN.cellEquiv _).apply_symm_apply β))
  rw [movedTuple_apply hkq _ _ p hτc hM]
  exact (graphInf_framedPiece_of_placed (t := fun _ => 1) hkq _ hM hhead hK hpts hplanes
    (fun _ => rfl) _).symm

end Level

section Stage

variable {m : ℕ} (K₀ : Fin (m + k) → SimplexCategory)

/-- **At the end the tuples of the stage `k + r` are the bordisms of their placed tangles.** -/
theorem stageTupleMove_one (r : ℕ) (L : SimplexCategoryᵒᵖ) (p : (stageTuples K₀ (k + r)).obj L)
    (T : ((Tang 0 (m + (k + r)) k).obj (op (stageIndex K₀ (k + r)))).obj L)
    (hT : IsPlaced (K := stageIndex K₀ (k + r)) (m + k) r (Nat.le_add_left k m)
      (shift_le_stage m k r) T p) :
    stageTupleMove K₀ r L p (fun _ => 1) =
      ((Tang.toBord (m + (k + r)) k).app (op (stageIndex K₀ (k + r)))).app L T :=
  movedTuple_one_eq_bordTuple (L := stageIndex K₀ (k + r))
    (Nat.le_add_left k m) (by omega)
    (fun i hi => len_insertIndexIter_of_le K₀ (k + r) i (le_trans (Nat.le_add_right m k) hi)) hT

end Stage

end HigherTangle.Bridge
