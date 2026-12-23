import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Confluence
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar

/-!
# The state of a planar code is good

By Euler's formula every circulation on a planar code is the difference of a function of the
faces; read at the slots this is a potential of the state. So a planar code has a value, and only
one up to plane isotopy and Turaev moves.
-/

namespace Canon

open SlicedTangle CodeValue

namespace LinkDiagram

variable (D : LinkDiagram) {κ : Type} [D.Colouring κ]

theorem perm_crossingSlots (c : Fin D.numCrossings) :
    (D.crossingSlots c).Perm ((List.finRange 4).map fun s => (c, s)) := by
  unfold crossingSlots
  refine List.perm_iff_count.2 fun x => ?_
  cases D.isPositive c <;> simp [List.finRange_succ, List.count_cons] <;> omega

theorem mem_codeState {q : Quotient (rotSetoid D.slotEnd)} :
    q ∈ D.codeState ↔ (∃ c, (D.crossingVertex c).cls = q) ∨
      ∃ k ∈ D.circleColours, (D.circleVertex k).cls = q := by
  simp [codeState, Vertex.cls, eq_comm]

theorem stateSlots_codeState :
    stateSlots D.codeState = ↑((List.finRange D.numCrossings).flatMap D.crossingSlots) := by
  have h : ∀ l : List (Vertex D.slotEnd),
      stateSlots (↑(l.map Vertex.cls) : State D.slotEnd) = ↑(l.flatMap Vertex.slots) := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => rw [List.map_cons, ← Multiset.cons_coe, stateSlots_cons, ih]; simp
  have h₀ : stateSlots (D.circleColours.map fun k => (D.circleVertex k).cls) = 0 := by
    simp [stateSlots, Multiset.bind_map, circleVertex, classSlots, Vertex.cls]
  rw [codeState, stateSlots, Multiset.add_bind]
  change stateSlots (↑((List.finRange D.numCrossings).map fun c => (D.crossingVertex c).cls) :
      State D.slotEnd) +
    stateSlots (D.circleColours.map fun k => (D.circleVertex k).cls) = _
  rw [h₀, add_zero, show ((List.finRange D.numCrossings).map fun c => (D.crossingVertex c).cls) =
    ((List.finRange D.numCrossings).map D.crossingVertex).map Vertex.cls by
      simp [Function.comp_def], h]
  simp [List.flatMap_map, crossingVertex]

theorem nodup_stateSlots_codeState : (stateSlots D.codeState).Nodup := by
  rw [stateSlots_codeState, Multiset.coe_nodup, List.nodup_flatMap]
  refine ⟨fun c _ => (D.perm_crossingSlots c).nodup_iff.2 ?_, ?_⟩
  · exact (List.nodup_finRange 4).map fun a b h => (Prod.mk.inj h).2
  refine (List.nodup_finRange _).imp fun {c d} hcd x hx hy => hcd ?_
  have h₁ := (D.perm_crossingSlots c).mem_iff.1 hx
  have h₂ := (D.perm_crossingSlots d).mem_iff.1 hy
  simp only [List.mem_map] at h₁ h₂
  obtain ⟨_, -, rfl⟩ := h₁
  obtain ⟨_, -, h⟩ := h₂
  exact (Prod.mk.inj h).1.symm

variable {D}

/-- The state of a planar code is good. -/
theorem codeState_isGood (hP : D.IsPlanar) : IsGood D.codeEdges D.codeState := by
  refine ⟨D.nodup_stateSlots_codeState, fun x _ => ?_, fun z hz hsum => ?_⟩
  · rw [stateSlots_codeState]
    exact List.mem_flatMap.2 ⟨_, List.mem_finRange _,
      (D.perm_crossingSlots _).mem_iff.2 (List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩)⟩
  have hc : ∀ c, ∑ s, z (c, s) = 0 := fun c => by
    have h := hsum (D.crossingVertex c) (D.mem_codeState.2 (Or.inl ⟨c, rfl⟩))
    rw [show (D.crossingVertex c).slots = D.crossingSlots c from rfl,
      ((D.perm_crossingSlots c).map z).sum_eq] at h
    simpa [Fin.sum_univ_four, List.finRange_succ, add_assoc] using h
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hP.exists_potential (D := D.toUnorientedDiagram) hz hc
  have hface : ∀ y, ψ (D.turn y) = ψ (D.edge y) := fun y => by
    simpa [D.edge_edge] using hψ₁ (D.edge y)
  -- going once round a crossing clockwise
  have hfollows : ∀ b, Follows D.codeEdges z ψ (D.turn b) b := fun b => by
    refine ⟨?_, hface b⟩
    rw [hface b]
    exact (hψ₂ b).symm
  refine ⟨ψ, fun v hv => ?_⟩
  rcases D.mem_codeState.1 hv with ⟨c, hc⟩ | ⟨k, -, hc⟩
  · refine HasPotentialOn.of_cls_eq (.of_isChain ?_) hc
    have h : ∀ s, Follows D.codeEdges z ψ (c, s + 1) (c, s) := fun s => hfollows (c, s)
    show List.IsChain _ (D.crossingSlots c ++ (D.crossingSlots c).take 1)
    unfold crossingSlots
    cases D.isPositive c <;> simp only [List.cons_append, List.nil_append, List.take_succ_cons,
      List.take_zero, List.isChain_cons_cons, List.isChain_singleton, and_true,
      Bool.false_eq_true, if_false, if_true]
    · exact ⟨h 3, h 2, h 1, h 0⟩
    · exact ⟨h 2, h 1, h 0, h 3⟩
  · refine HasPotentialOn.of_cls_eq ?_ hc
    intro a b R hR
    simp [circleVertex] at hR

/-- A planar code has a value. -/
theorem exists_hasValue (hP : D.IsPlanar) : ∃ w, D.HasValue w :=
  (codeState_isGood hP).exists_value

/-- A planar code has one value up to plane isotopy and Turaev moves. -/
theorem HasValue.unique (hP : D.IsPlanar) {w w' : Word κ} (h : D.HasValue w)
    (h' : D.HasValue w') : PlainIsotopic [] [] w w' :=
  Value.unique (codeState_isGood hP) h h'

end LinkDiagram

end Canon
