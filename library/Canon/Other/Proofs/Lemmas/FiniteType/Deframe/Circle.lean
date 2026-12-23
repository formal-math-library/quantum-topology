import Canon.Other.Proofs.Lemmas.FiniteType.Strand.Deframing

/-!
# Deframing on one circle

On a skeleton of one circle deframing on components is the deframing projector of the circle.

## Main results

* `Canon.FiniteType.ChordSpace.deframeOnComponents_eq_deframe`
-/

noncomputable section

namespace Canon.FiniteType.ChordSpace

attribute [local instance 2000] instBEqOfDecidableEq

variable {R : Type*} [CommRing R] {n : ℕ}

/-- On a closed-up diagram deframing on components is the deframing projector. -/
theorem deframeOnComponents_closeUp (D : ChordDiagram Skeleton.interval n) :
    ChordSpace.deframeOnComponents (ChordSpace.ofDiagram R D.closeUp) =
      ChordSpace.deframe (ChordSpace.ofDiagram R D.closeUp) := by
  rw [← closeUpEquiv_deframeOnComponents]
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  rw [ChordDiagram.closeUp_mk, ChordSpace.deframeOnComponents_ofDiagram,
    ChordSpace.deframeOnComponents_ofDiagram]
  show ∑ J : Finset (Fin n), ChordWord.shrinkTerm R n J w.closeUp.word =
    FramedChordSpace.closeUpEquiv (∑ J : Finset (Fin n), ChordWord.shrinkTerm R n J w.word)
  rw [map_sum]
  have hw : ∀ a, (w.word (.inr 0)).count a = 2 := fun a => by simpa using w.count_eq_two a
  refine Finset.sum_congr rfl fun J _ => ?_
  have h : J ⊆ ChordWord.selfChords w.word := fun a _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ a, .inr 0, hw a⟩
  have h' : J ⊆ ChordWord.selfChords w.closeUp.word := fun a _ =>
    Finset.mem_filter.2 ⟨Finset.mem_univ a, .inl 0, hw a⟩
  let V : ChordWord Skeleton.interval (Fin n) :=
    ⟨ChordWord.shrink J w.word, fun b =>
      (ChordWord.count_shrink h (fun b _ => w.count_eq_two b) b).trans (w.count_eq_two b)⟩
  rw [ChordWord.shrinkTerm, ChordWord.shrinkTerm, if_pos h, if_pos h', map_smul,
    show ChordWord.shrink J w.word = V.word from rfl, ChordWord.classOf_word_fin,
    FramedChordSpace.closeUpEquiv_ofDiagram, ChordDiagram.closeUp_mk,
    ← ChordWord.classOf_word_fin]
  rfl

/-- On one circle deframing on components is the deframing projector. -/
theorem deframeOnComponents_eq_deframe (x : ChordSpace R Skeleton.circle n) :
    ChordSpace.deframeOnComponents x = ChordSpace.deframe x := by
  refine LinearMap.congr_fun (ChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  have h : w.cutOpen.closeUp.Equivalent w := ⟨Equiv.refl _, fun c => by
    rcases c with c | c
    · obtain rfl := Subsingleton.elim c 0
      exact .of_eq (by simp [ChordWord.cutOpen, ChordWord.closeUp])
    · exact c.elim0⟩
  rw [← ChordDiagram.mk_eq_mk.2 h, ← ChordDiagram.closeUp_mk]
  exact deframeOnComponents_closeUp _

end Canon.FiniteType.ChordSpace

end
