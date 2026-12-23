/-
The closure of the chord diagram of a marked braid word.
-/
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Lemmas.StrandChord.BraidRepSymbol
import Canon.Lemmas.Braid.MarkedWord.Symbol
import Canon.Lemmas.GroupTheory.IterateCycle

/-!
# The closure of the chord diagram of a marked braid word

The chord diagram of a marked braid word on the strands of the word
(`Braid.MarkedWord.strandDiagram`) has one chord for each mark, joining the two strands that the
letter of the mark exchanges.  When the strands of the word form one cycle, joining them in the
order of this cycle to one closed curve turns it into the chord diagram of the closure of the
word (`Braid.MarkedWord.chordDiagramFrom`): this is `Braid.MarkedWord.closure_strandDiagram`.
-/

namespace Braid

namespace MarkedWord

open StrandChord ChordDiagram

variable {n k : ℕ}

/-- The marks of the contacts of a marked word are the marks of its letters, in their order. -/
theorem map_fst_contacts (w : MarkedWord n k) : (contacts w).map Prod.fst = marks w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, x⟩ := a
    have h : ((contacts w).map (relabelC (BraidGroup.adjSwap n i))).map Prod.fst = marks w := by
      rw [List.map_map, ← ih]
      rfl
    cases x with
    | inl b => exact h
    | inr j =>
      show j :: ((contacts w).map (relabelC (BraidGroup.adjSwap n i))).map Prod.fst = j :: marks w
      rw [h]

/-- The chord diagram of a marked word on its strands is the product of the chords of its
contacts, in the order of the word. -/
theorem IsMarked.strandDiagram_eq {w : MarkedWord n k} (hw : w.IsMarked) :
    w.strandDiagram = ((contacts w).map fun c => Diagram.chord c.2.1 c.2.2).prod := by
  unfold strandDiagram
  rw [← map_fst_contacts, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  have hc' := hw.eq_of_mem_contacts hc
  show w.markChord c.1 = Diagram.chord c.2.1 c.2.2
  rw [markChord, dif_pos (hw.markIdx_lt c.1)]
  conv_rhs => rw [hc']
  rfl

/-- The closed strand of a marked word whose strands form one cycle, as the list of the slots
in which it starts its turns. -/
theorem iterate_perm_eq_map_range (π : Equiv.Perm (Fin n)) (k₀ : Fin n) :
    List.iterate π k₀ n = (List.range n).map fun τ => (π ^ τ) k₀ := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_iterate, List.getElem_map, List.getElem_range, Equiv.Perm.iterate_eq_pow]

/-- Joining the strands of a marked word whose strands form one cycle to one closed curve, in
the order in which the closed strand runs through them from the slot `k₀`, turns the chord
diagram of the word on its strands into the chord diagram of the closure of the word. -/
theorem closure_strandDiagram (R : Type*) [CommRing R] {w : MarkedWord n k} (hw : w.IsMarked)
    {k₀ : Fin n} (hc : ∀ s, w.perm.SameCycle k₀ s) :
    ChordAlgebra.closure R (List.iterate w.perm k₀ n) (ChordAlgebra.of R (Fin n) w.strandDiagram)
      = Space.of R (w.chordDiagramFrom k₀) := by
  have ho : ∀ s, s ∈ List.iterate w.perm k₀ n := fun s => by
    have h := Equiv.Perm.mem_iterate_of_sameCycle hc s
    rwa [Fintype.card_fin] at h
  have hnd : (List.iterate w.perm k₀ n).Nodup := by
    have h := Equiv.Perm.nodup_iterate_of_mem (π := w.perm) (x₀ := k₀)
      (by rw [Fintype.card_fin]; exact ho)
    rwa [Fintype.card_fin] at h
  have hv := valid_ev w hw k₀ hc
  have hmem : ∀ j : Fin k, j ∈ (ev w).gauss k₀ := fun j =>
    List.count_pos_iff.mp (by rw [(ev w).count_gauss k₀ hv j]; norm_num)
  have hword : w.strandDiagram.closureWord (List.iterate w.perm k₀ n)
      = ((ev w).gauss k₀).map ((ev w).gauss k₀).idxOf := by
    rw [hw.strandDiagram_eq, Diagram.closureWord_prod_chord ho hnd (contacts w)
      hv.ne (List.nodup_iff_count_le_one.mpr fun j => (hv.marks j).le),
      iterate_perm_eq_map_range, List.flatMap_map]
    rfl
  rw [ChordAlgebra.closure_of R ho]
  congr 1
  exact (chordDiagramFrom_eq_mk_of_ev w (contacts w) w.perm k₀ rfl hw hc
    ((ev w).gauss k₀).idxOf (fun j j' h => (List.idxOf_inj (hmem j)).mp h) _
    (w.strandDiagram.isCode_closureWord ho) hword.symm).symm

end MarkedWord

end Braid
