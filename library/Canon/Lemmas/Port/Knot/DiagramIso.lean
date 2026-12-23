import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Canon.Lemmas.Port.Knot.ClassesTransport
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Isomorphisms of diagram codes

Isomorphism of codes is an equivalence relation, in the unoriented and in the oriented sense,
and the counts that are defined from a code do not change under it.
-/

namespace Port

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

theorem IsIso.numClassesUnder_turn_eq (h : D.IsIso D') :
    numClassesUnder D.edge D.turn = numClassesUnder D'.edge D'.turn := by
  obtain ⟨-, e, r, hedge⟩ := h
  exact numClassesUnder_congr (slotEquiv e r) hedge fun x => slotEquiv_add e r x.1 x.2 1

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

end LinkDiagram

end Port
