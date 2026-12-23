import Canon.Other.Proofs.Knot.Diagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Isomorphisms of diagram codes

Isomorphism of codes is an equivalence relation, in the unoriented and in the oriented sense,
and the counts that are defined from a code do not change under it.
-/

namespace Canon

namespace UnorientedDiagram

variable {D D' D'' : UnorientedDiagram}

/-- The slot map of a renumbering of the crossings that may exchange slots `0` and `2`. -/
def slotEquiv (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool) :
    Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 where
  toFun x := (e x.1, x.2 + if r x.1 then 2 else 0)
  invFun y := (e.symm y.1, y.2 + if r (e.symm y.1) then 2 else 0)
  left_inv x := by
    obtain ⟨c, s⟩ := x
    cases h : r c <;> simp [h] <;> (revert s; decide)
  right_inv y := by
    obtain ⟨c, s⟩ := y
    cases h : r (e.symm c) <;> simp [h] <;> (revert s; decide)

theorem isIso_iff : D.IsIso D' ↔ D.numFreeCircles = D'.numFreeCircles ∧
    ∃ e r, ∀ x, slotEquiv e r (D.edge x) = D'.edge (slotEquiv (D' := D') e r x) := Iff.rfl

theorem isIso_refl (D : UnorientedDiagram) : D.IsIso D :=
  ⟨rfl, Equiv.refl _, fun _ => false, fun x => by simp⟩

theorem IsIso.symm (h : D.IsIso D') : D'.IsIso D := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  refine isIso_iff.2 ⟨hfree.symm, e.symm, fun c => r (e.symm c), fun y => ?_⟩
  have h := hedge ((slotEquiv e r).symm y)
  change slotEquiv e r _ = _ at h
  rw [← Equiv.eq_symm_apply] at h
  show (slotEquiv e r).symm (D'.edge y) = D.edge ((slotEquiv e r).symm y)
  rw [h]
  exact congrArg _ (congrArg _ ((slotEquiv e r).apply_symm_apply y).symm)

theorem IsIso.trans (h : D.IsIso D') (h' : D'.IsIso D'') : D.IsIso D'' := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  obtain ⟨hfree', e', r', hedge'⟩ := h'
  refine isIso_iff.2 ⟨hfree.trans hfree', e.trans e', fun c => xor (r c) (r' (e c)), fun x => ?_⟩
  have key : ∀ y, slotEquiv (e.trans e') (fun c => xor (r c) (r' (e c))) y =
      slotEquiv e' r' (slotEquiv e r y) := by
    rintro ⟨c, s⟩
    cases h1 : r c <;> cases h2 : r' (e c) <;> simp [slotEquiv, h1, h2] <;> (revert s; decide)
  rw [key, key]
  exact (congrArg (slotEquiv e' r') (hedge x)).trans (hedge' (slotEquiv e r x))

theorem IsIso.numCrossings_eq (h : D.IsIso D') : D.numCrossings = D'.numCrossings := by
  obtain ⟨-, e, -⟩ := h
  simpa using Fintype.card_congr e

theorem slotEquiv_add (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) (s k : Fin 4) :
    slotEquiv e r (c, s + k) = ((slotEquiv e r (c, s)).1, (slotEquiv e r (c, s)).2 + k) := by
  cases h : r c <;> simp [slotEquiv, h] <;> (revert s k; decide)

theorem IsIso.numComponents_eq (h : D.IsIso D') : D.numComponents = D'.numComponents := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  have := numClassesUnder_congr (f := D.edge) (g := D.opposite) (f' := D'.edge)
    (g' := D'.opposite) (slotEquiv e r) hedge fun x => slotEquiv_add e r x.1 x.2 2
  rw [numComponents, numComponents, hfree, this]

/-- Rotating the slots at the crossings keeps the components. -/
theorem numComponents_rotate (D : UnorientedDiagram) (k : Fin D.numCrossings → Fin 4) :
    (D.rotate k).numComponents = D.numComponents :=
  congrArg (· + D.numFreeCircles) <| numClassesUnder_congr (α := Fin D.numCrossings × Fin 4)
    (D.rotateSlots k) (fun x => (D.rotateSlots k).apply_symm_apply _)
    fun x => Prod.ext rfl (by
      simp only [rotateSlots, opposite, Equiv.coe_fn_mk]
      exact (by decide : ∀ r j : Fin 4, r + 2 + j = r + j + 2) _ _)

theorem IsIso.numClassesUnder_turn_eq (h : D.IsIso D') :
    numClassesUnder D.edge D.turn = numClassesUnder D'.edge D'.turn := by
  obtain ⟨-, e, r, hedge⟩ := h
  exact numClassesUnder_congr (slotEquiv e r) hedge fun x => slotEquiv_add e r x.1 x.2 1

theorem IsIso.numPieces_eq (h : D.IsIso D') : D.numPieces = D'.numPieces := by
  rw [numPieces, numPieces, h.numClassesUnder_turn_eq, h.1]

theorem IsIso.isKnotDiagram_iff (h : D.IsIso D') : D.IsKnotDiagram ↔ D'.IsKnotDiagram := by
  rw [IsKnotDiagram, IsKnotDiagram, h.numComponents_eq]

theorem IsIso.numFaces_eq (h : D.IsIso D') : D.numFaces = D'.numFaces := by
  obtain ⟨-, e, r, hedge⟩ := h
  refine numClassesUnder_congr (slotEquiv e r) (fun x => ?_) fun _ => rfl
  exact (slotEquiv_add e r _ _ 1).trans (congrArg D'.turn (hedge x))

theorem IsIso.isPlanar_iff (h : D.IsIso D') : D.IsPlanar ↔ D'.IsPlanar := by
  have := h.numFaces_eq
  have := h.numCrossings_eq
  have := h.numClassesUnder_turn_eq
  simp only [IsPlanar]
  omega

/-- Renumbering carries the circles of a state to those of the renumbered state. -/
theorem IsIso.exists_stateCircles_eq (h : D.IsIso D') :
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings,
      ∀ B, D.stateCircles B = D'.stateCircles (B.map e.toEmbedding) := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  refine ⟨e, fun B => ?_⟩
  rw [stateCircles, stateCircles, hfree]
  congr 1
  refine numClassesUnder_congr (slotEquiv e r) hedge fun x => ?_
  obtain ⟨c, s⟩ := x
  by_cases hc : c ∈ B <;> cases hr : r c <;>
    simp [slotEquiv, smoothPartner, hc, hr] <;> (revert s; decide)

end UnorientedDiagram

namespace LinkDiagram

variable {D D' D'' : LinkDiagram}

theorem isIso_refl (D : LinkDiagram) : D.IsIso D :=
  ⟨rfl, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

theorem IsIso.symm (h : D.IsIso D') : D'.IsIso D := by
  obtain ⟨hfree, e, hsign, hedge⟩ := h
  refine ⟨hfree.symm, e.symm, fun c => ?_, fun y => ?_⟩
  · simpa using (hsign (e.symm c)).symm
  · have h := congrArg (Prod.map e.symm id) (hedge (Prod.map e.symm id y))
    simp only [Prod.map, id, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
    exact h.symm

theorem IsIso.trans (h : D.IsIso D') (h' : D'.IsIso D'') : D.IsIso D'' := by
  obtain ⟨hfree, e, hsign, hedge⟩ := h
  obtain ⟨hfree', e', hsign', hedge'⟩ := h'
  exact ⟨hfree.trans hfree', e.trans e', fun c => (hsign' _).trans (hsign c),
    fun x => (congrArg (Prod.map e' id) (hedge x)).trans (hedge' (Prod.map e id x))⟩

theorem IsIso.toUnoriented (h : D.IsIso D') :
    D.toUnorientedDiagram.IsIso D'.toUnorientedDiagram := by
  obtain ⟨hfree, e, -, hedge⟩ := h
  exact ⟨hfree, e, fun _ => false, fun x => by simpa [Prod.map] using hedge x⟩

theorem IsIso.writhe_eq (h : D.IsIso D') : D.writhe = D'.writhe := by
  obtain ⟨-, e, hsign, -⟩ := h
  exact Fintype.sum_equiv e _ _ fun c => by simp [sign, hsign c]

theorem IsIso.numPositive_eq (h : D.IsIso D') : D.numPositive = D'.numPositive := by
  obtain ⟨-, e, hsign, -⟩ := h
  exact Finset.card_bij (fun c _ => e c) (by simp [hsign]) (fun _ _ _ _ hc => e.injective hc)
    (fun c hc => ⟨e.symm c, by
      have := hsign (e.symm c)
      simp only [Equiv.apply_symm_apply] at this
      simpa [this] using hc, by simp⟩)

theorem IsIso.numNegative_eq (h : D.IsIso D') : D.numNegative = D'.numNegative := by
  obtain ⟨-, e, hsign, -⟩ := h
  exact Finset.card_bij (fun c _ => e c) (by simp [hsign]) (fun _ _ _ _ hc => e.injective hc)
    (fun c hc => ⟨e.symm c, by
      have := hsign (e.symm c)
      simp only [Equiv.apply_symm_apply] at this
      simpa [this] using hc, by simp⟩)

end LinkDiagram

end Canon
