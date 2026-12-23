import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BrunnianSimpleMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationStage

/-!
# The Brunnian words are realised

The trees in standard position and the chord realise, on the slots, conjugates of the motions of
the Brunnian words and of their inverses by classes of motions. So the words are realised.

## Main results

* `Canon.SlabTangle.isRealised_brunnianWord`, `Canon.SlabTangle.isRealised_invWord_brunnianWord`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

open PlaneMotion (IsTracks TrackGroup MeetsInLines rect slots slotPoint)
open BraidWord (brunnianWord invWord)

private theorem isRealised_succ (n : ℕ) (b : Bool) :
    IsRealised (n + 1) (if b then brunnianWord (n + 1) else invWord (brunnianWord (n + 1))) := by
  obtain ⟨s, hs⟩ := PlaneMotion.exists_conj_stageMotion (n + 1)
  set pos := if b then !s else s with hpos
  obtain ⟨_, ⟨Gc, hGc, hGs, rfl⟩, -, e⟩ := hs (n + 1 + 2) le_rfl pos
  obtain ⟨K, hK⟩ := PlaneMotion.exists_meetsInLines_slots (n + 3)
  obtain ⟨T, v, f, C, h⟩ := Clasper.exists_isStage pos n hK
  obtain ⟨G, hy, hC, hin, hset, hw, hclass⟩ := h.exists_toSlots_class
  obtain ⟨hl, hlclass⟩ := exists_mk_layerTracks (n + 1) b
  have hN : T.numNodes + 2 = n + 1 + 2 := by
    have := h.degree
    rw [T.treeDegree_eq h.realises.isTree.1] at this
    omega
  have hnum : T.numNodes = n + 1 := by omega
  refine hnum ▸ h.realises.isRealised_of_conj hw G hN hC hin hset hy hGc hGs hl ?_
  rw [hclass, e, hlclass]
  cases b <;> cases s <;> simp [pos, mul_assoc]

private theorem isRealised_zero (b : Bool) :
    IsRealised 0 (if b then brunnianWord 0 else invWord (brunnianWord 0)) := by
  obtain ⟨T, v, C, G, F, hy, hdeg, h, hC, hin, hset, hw, hclass⟩ :=
    Clasper.ChordBundle.exists_toSlots_class b
  have hnum : T.numNodes = 0 := by simpa [T.treeDegree_eq h.isTree.1] using hdeg
  obtain ⟨hl, hlclass⟩ := exists_mk_layerTracks 0 b
  have hrefl : IsTracks (rect 2) (slots 2) PlaneMotion.refl.tracks :=
    PlaneMotion.isTracks_const PlaneMotion.slots_subset
  have h1 : (TrackGroup.mk hrefl : TrackGroup (PlaneMotion.slots_subset (m := 2))) = 1 :=
    TrackGroup.mk_const
  have key := h.isRealised_of_conj hw G (by omega) hC hin hset hy hrefl (fun _ _ _ => rfl) hl
    (by rw [hclass, hlclass, h1, one_mul, inv_one, mul_one])
  rwa [hnum] at key

/-- Surgery on a tree with `n` nodes inserts the Brunnian word on `n + 2` slots. -/
theorem isRealised_brunnianWord : ∀ n, IsRealised n (brunnianWord n)
  | 0 => isRealised_zero true
  | n + 1 => isRealised_succ n true

/-- Surgery on a tree with `n` nodes inserts the inverse of the Brunnian word on `n + 2` slots. -/
theorem isRealised_invWord_brunnianWord : ∀ n, IsRealised n (invWord (brunnianWord n))
  | 0 => isRealised_zero false
  | n + 1 => isRealised_succ n false

end Canon.SlabTangle
