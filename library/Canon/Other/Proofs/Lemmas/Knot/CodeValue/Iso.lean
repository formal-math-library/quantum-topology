import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Rename

/-!
# Isomorphic codes have the same values
-/

namespace Canon.LinkDiagram

open CodeValue

variable {D D' : LinkDiagram} {κ : Type}

/-- A value of a code is one of every code that is renumbered into it keeping the colours. -/
theorem HasValue.of_colouredIso [D.Colouring κ] [D'.Colouring κ]
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hp : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (he : ∀ x, Prod.map e id (D.edge x) = D'.edge (Prod.map e id x))
    (hcol : ∀ x, D'.colour (Prod.map e id x) = D.colour x)
    (hf : D.circleColours = D'.circleColours) {w : Word κ} (hw : D'.HasValue w) : D.HasValue w := by
  have hφ : ∀ x, D'.slotEnd (Prod.map e id x) = D.slotEnd x := fun x => by
    simp [slotEnd, isOutgoing, hp, hcol]
  refine Value.of_rename (Prod.map e id) hφ (e.injective.prodMap Function.injective_id)
    (G := D'.codeEdges) (G' := D.codeEdges) (fun x => (he x).symm) hw _ ?_
  have hcol' : ∀ c t, D'.colour (e c, t) = D.colour (c, t) := fun c t => hcol (c, t)
  have hv : ∀ c, renameClass (Prod.map e id) hφ ⟦D.crossingVertex c⟧ = ⟦D'.crossingVertex (e c)⟧ :=
    fun c => Quotient.sound (.of_iso (.of_eq
      (by cases hp' : D.isPositive c <;>
        simp [Vertex.rename, crossingVertex, crossingSlots, hp, hp'])
      (by cases hp' : D.isPositive c <;>
        simp [Vertex.rename, crossingVertex, leftColour, rightColour, hp, hp', hcol'])))
  have hc : ∀ k, renameClass (Prod.map e id) hφ ⟦D.circleVertex k⟧ = ⟦D'.circleVertex k⟧ :=
    fun k => Quotient.sound (.of_iso (.of_eq rfl rfl))
  rw [renameState, codeState, codeState, hf, Multiset.map_add, Multiset.map_coe, List.map_map,
    Multiset.map_map]
  refine congrArg₂ (· + ·) (Multiset.coe_eq_coe.2 ?_) (Multiset.map_congr rfl fun k _ => hc k)
  have := ((List.perm_ext_iff_of_nodup ((List.nodup_finRange D.numCrossings).map e.injective)
    (List.nodup_finRange D'.numCrossings)).2 fun c => by simp [e.surjective c]).map
      fun c => (⟦D'.crossingVertex c⟧ : Quotient (rotSetoid D'.slotEnd))
  simpa [List.map_map, Function.comp_def, hv] using this

/-- A value of an isomorphic code is a value of the code. -/
theorem HasValue.of_isIso {w : Word} (h : D.IsIso D') (hw : D'.HasValue w) : D.HasValue w := by
  obtain ⟨hf, e, hp, he⟩ := h
  refine hw.of_colouredIso e hp he (fun _ => rfl) ?_
  rw [circleColours_uncoloured, circleColours_uncoloured, hf]

end Canon.LinkDiagram
