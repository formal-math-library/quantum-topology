import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillingIso
import Canon.Other.Proofs.LinkHomology.BarNatan.Cut

/-!
# The free circles of cut diagrams

Two diagrams cut alike, with the same pieces but in one hole without points, differ in their free
circles as the two pieces there do.

## Main results

* `BarNatan.Cut.numFreeCircles_add`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : VirtualTangleDiagram l}

/-- Changing a piece without ends and crossings changes the free circles by its circles. -/
theorem numFreeCircles_add (c : Cut A T D) (c' : Cut A T' D') {j : Fin d} [IsEmpty (Fin (k j))]
    [IsEmpty (Fin (T j).numCrossings)] [IsEmpty (Fin (T' j).numCrossings)]
    (hsame : ∀ i, i ≠ j → T' i = T i) :
    D'.numFreeCircles + (T j).numFreeCircles = D.numFreeCircles + (T' j).numFreeCircles := by
  have hex : ∀ i, ∃ f : Fin (T i).numCrossings × Fin 4 ≃ Fin (T' i).numCrossings × Fin 4,
      ∀ x, (T' i).edge (f.sumCongr (Equiv.refl _) x) =
        f.sumCongr (Equiv.refl _) ((T i).edge x) := fun i => by
    by_cases hi : i = j
    · subst hi
      exact ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x⟩
    · rw [hsame i hi]
      exact ⟨Equiv.refl _, fun x => by simp⟩
  choose f hf using hex
  have hloops : Fintype.card (A.EdgeLoop fun i => (T' i).toUnorientedVirtualTangleDiagram) =
      Fintype.card (A.EdgeLoop fun i => (T i).toUnorientedVirtualTangleDiagram) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact A.card_loops_placeMap f (fun i => (T i).edge_edge) (fun i => (T' i).edge_edge) hf
  have hcard := Fintype.card_congr c.circle
  have hcard' := Fintype.card_congr c'.circle
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] at hcard hcard'
  have hsum : ∑ i, (T' i).numFreeCircles + (T j).numFreeCircles =
      ∑ i, (T i).numFreeCircles + (T' j).numFreeCircles := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi =>
        congrArg (fun U : VirtualTangleDiagram (k i) => U.numFreeCircles)
          (hsame i (Finset.ne_of_mem_erase hi))]
    omega
  omega

end Canon.BarNatan.Cut

end
