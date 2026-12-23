import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ModelPresentation

/-!
# Variables on the slots of a diagram with one mark on each inner edge

Variables given at the slots and the ends, equal along each edge and in bijection with the marks
and ends, identify the variable at each slot with the given one.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.Marking

open MvPolynomial

variable {b : ℕ} {D : VirtualTangleDiagram b} {τ : Type}

/-- The variable of each mark and end, from variables at the slots and at the ends. -/
def placeVariable (hfree : D.numFreeCircles = 0) (T : Fin D.numCrossings × Fin 4 → τ)
    (Z : Fin b → τ) : (onInnerEdges D).InternalMark ⊕ Fin b → τ :=
  Sum.elim (Sum.elim (fun p => Sum.elim T Z p.1.1) fun p => (Fin.cast hfree p.1).elim0) Z

variable {hfree : D.numFreeCircles = 0} {T : Fin D.numCrossings × Fin 4 → τ} {Z : Fin b → τ}
  (hh : Function.Bijective (placeVariable hfree T Z))

/-- The given variables as the marks and ends. -/
def placeEquiv : τ ≃ (onInnerEdges D).InternalMark ⊕ Fin b :=
  (Equiv.ofBijective _ hh).symm

lemma splitVariables_place (x : (onInnerEdges D).InternalMark ⊕ Fin b) :
    splitVariables (placeEquiv hh) (X (placeVariable hfree T Z x)) =
      Sum.elim (fun p => X p) (fun i => C (X i)) x := by
  rw [splitVariables_X, placeEquiv, Equiv.ofBijective_symm_apply_apply]

/-- The variable at a slot is the given one. -/
lemma slotVariable_eq_splitVariables (hT : ∀ y, T y = Sum.elim T Z (D.edge (.inl y)))
    (y : Fin D.numCrossings × Fin 4) :
    (onInnerEdges D).slotVariable y = splitVariables (placeEquiv hh) (X (T y)) := by
  have key : ∀ x : DiagramEdge D, (x.1 = .inl y ∨ D.edge x.1 = .inl y) →
      (onInnerEdges D).edgePoints x = [splitVariables (placeEquiv hh) (X (T y))] := by
    intro x hx
    by_cases h : x.1.isLeft ∧ (D.edge x.1).isLeft
    · have he : (onInnerEdges D).edgeMarks x = 1 := by simp [onInnerEdges, h.1, h.2]
      have hy : T y = placeVariable hfree T Z (.inl (.inl ⟨x, ⟨0, he.symm ▸ Nat.one_pos⟩⟩)) := by
        rcases hx with hx | hx
        · simp [placeVariable, hx]
        · rw [hT y, ← hx, D.edge_edge]
          rfl
      rw [hy, splitVariables_place]
      obtain ⟨z, hz⟩ := Sum.isLeft_iff.1 h.1
      obtain ⟨z', hz'⟩ := Sum.isLeft_iff.1 h.2
      rw [hz] at hz'
      refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
      · simp [edgePoints, endPoint, hz, hz', he]
      · obtain rfl : i = 0 := by simpa using h₂
        simp [edgePoints, endPoint, hz, hz']
    · rw [edgePoints_onInnerEdges_of_outer h]
      rcases hx with hx | hx
      · rcases hz : D.edge x.1 with z | i
        · exact absurd ⟨by rw [hx]; rfl, by rw [hz]; rfl⟩ h
        · have hy : T y = placeVariable hfree T Z (.inr i) := by
            rw [hT y, ← hx, hz]
            rfl
          simp [endPoint, hx, hy, splitVariables_place]
      · rcases hz : x.1 with z | i
        · exact absurd ⟨by rw [hz]; rfl, by rw [hx]; rfl⟩ h
        · have hy : T y = placeVariable hfree T Z (.inr i) := by
            rw [hT y, ← hx, D.edge_edge, hz]
            rfl
          rw [hz] at hx
          simp [endPoint, hx, hy, splitVariables_place]
  unfold slotVariable
  split
  · next h => simp [key ⟨.inl y, h⟩ (.inl rfl)]
  · next h =>
    simp [key ⟨D.edge (.inl y), by rw [isSource_edge]; simpa using h⟩
      (.inr (D.edge_edge (.inl y)))]

end Canon.LinkHomology.KhovanovRozansky.Marking
