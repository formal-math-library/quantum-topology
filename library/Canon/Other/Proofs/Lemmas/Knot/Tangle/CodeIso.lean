import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-!
# Isomorphisms of tangle codes and closed codes

Isomorphism of tangle codes is an equivalence relation that keeps components and faces. A code
without boundary points has the components, faces and states of its link diagram code.
-/

namespace Canon

open Finset

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' D'' : UnorientedVirtualTangleDiagram b}

/-- The map of places of a renumbering of the crossings that may exchange slots `0` and `2`. -/
def placeEquiv (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin b ≃ (Fin D'.numCrossings × Fin 4) ⊕ Fin b :=
  Equiv.sumCongr
    { toFun := fun x => (e x.1, x.2 + if r x.1 then 2 else 0)
      invFun := fun y => (e.symm y.1, y.2 + if r (e.symm y.1) then 2 else 0)
      left_inv := fun x => by
        obtain ⟨c, s⟩ := x
        cases h : r c <;> simp [h] <;> (revert s; decide)
      right_inv := fun y => by
        obtain ⟨c, s⟩ := y
        cases h : r (e.symm c) <;> simp [h] <;> (revert s; decide) }
    (Equiv.refl _)

theorem isIso_iff : D.IsIso D' ↔ D.numFreeCircles = D'.numFreeCircles ∧
    ∃ e r, ∀ x, placeEquiv e r (D.edge x) = D'.edge (placeEquiv (D' := D') e r x) :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => forall_congr' fun x => by
    rcases h : D.edge x with y | i <;> rcases x with x | j <;> simp [placeEquiv]

theorem isIso_refl (D : UnorientedVirtualTangleDiagram b) : D.IsIso D :=
  isIso_iff.2 ⟨rfl, Equiv.refl _, fun _ => false, fun x => by
    have hid : ∀ z, placeEquiv (D := D) (D' := D) (Equiv.refl _) (fun _ => false) z = z := by
      rintro (⟨c, s⟩ | i) <;> simp [placeEquiv]
    rw [hid, hid]⟩

theorem IsIso.symm (h : D.IsIso D') : D'.IsIso D := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  refine isIso_iff.2 ⟨hfree.symm, e.symm, fun c => r (e.symm c), fun y => ?_⟩
  have key : ∀ z, placeEquiv (D := D') (D' := D) e.symm (fun c => r (e.symm c)) z =
      (placeEquiv e r).symm z := by
    rintro (⟨c, s⟩ | i) <;> rfl
  rw [key, key, Equiv.symm_apply_eq, hedge, Equiv.apply_symm_apply]

theorem IsIso.trans (h : D.IsIso D') (h' : D'.IsIso D'') : D.IsIso D'' := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  obtain ⟨hfree', e', r', hedge'⟩ := isIso_iff.1 h'
  refine isIso_iff.2
    ⟨hfree.trans hfree', e.trans e', fun c => xor (r c) (r' (e c)), fun x => ?_⟩
  have key : ∀ y, placeEquiv (D := D) (D' := D'') (e.trans e') (fun c => xor (r c) (r' (e c))) y =
      placeEquiv e' r' (placeEquiv e r y) := by
    rintro (⟨c, s⟩ | i)
    · cases h1 : r c <;> cases h2 : r' (e c) <;> simp [placeEquiv, h1, h2] <;> (revert s; decide)
    · rfl
  rw [key, key, hedge, hedge']

theorem IsIso.numComponents_eq (h : D.IsIso D') : D.numComponents = D'.numComponents := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  have hopp : ∀ x, placeEquiv e r (D.opposite x) = D'.opposite (placeEquiv (D' := D') e r x) := by
    rintro (⟨c, s⟩ | i)
    · cases h : r c <;> simp [placeEquiv, opposite, h] <;> (revert s; decide)
    · rfl
  rw [numComponents, numComponents, hfree, numClassesUnder_congr (placeEquiv e r) hedge hopp]

/-- Codes of one diagram are planar together. -/
theorem IsIso.isPlanar_iff (h : D.IsIso D') : D.IsPlanar ↔ D'.IsPlanar := by
  obtain ⟨-, e, r, hedge⟩ := isIso_iff.1 h
  have hturn : ∀ x, placeEquiv e r (D.turn x) = D'.turn (placeEquiv (D' := D') e r x) := by
    rintro (⟨c, s⟩ | i)
    · cases h : r c <;> simp [placeEquiv, turn, h]
      revert s
      decide
    · rfl
  have hfaces : D.numFaces = D'.numFaces := by
    refine numClassesUnder_congr (placeEquiv e r) (fun x => ?_) fun _ => rfl
    rw [hturn, hedge]
  have hn : D.numCrossings = D'.numCrossings := by simpa using Fintype.card_congr e
  rw [IsPlanar, IsPlanar, hfaces, numClassesUnder_congr (placeEquiv e r) hedge hturn, hn]

section Closed

variable (C : UnorientedVirtualTangleDiagram 0)

theorem numComponents_toUnorientedDiagram :
    C.toUnorientedDiagram.numComponents = C.numComponents := by
  refine congrArg (· + C.numFreeCircles)
    (numClassesUnder_congr (Equiv.sumEmpty _ (Fin 0)) ?_ ?_).symm <;>
    rintro (y | i) <;> first | rfl | exact i.elim0

theorem isPlanar_toUnorientedDiagram : C.toUnorientedDiagram.IsPlanar ↔ C.IsPlanar := by
  have hf : C.numFaces = C.toUnorientedDiagram.numFaces := by
    refine numClassesUnder_congr (Equiv.sumEmpty _ (Fin 0)) ?_ fun _ => rfl
    rintro (y | i)
    · show Equiv.sumEmpty _ _ (C.turn (C.edge (Sum.inl y))) =
        C.toUnorientedDiagram.turn (Equiv.sumEmpty _ _ (C.edge (Sum.inl y)))
      rcases C.edge (Sum.inl y) with z | i
      · rfl
      · exact i.elim0
    · exact i.elim0
  have hp : numClassesUnder C.edge C.turn =
      numClassesUnder C.toUnorientedDiagram.edge C.toUnorientedDiagram.turn := by
    refine numClassesUnder_congr (Equiv.sumEmpty _ (Fin 0)) ?_ ?_ <;>
      rintro (y | i) <;> first | rfl | exact i.elim0
  rw [IsPlanar, hf, hp, UnorientedDiagram.IsPlanar]
  show _ ↔ 2 * _ + (if 0 = 0 then 0 else 2) = 2 * C.toUnorientedDiagram.numCrossings + 0 + _
  simp only [if_true]
  omega

theorem stateCircles_toUnorientedDiagram (B : Finset (Fin C.numCrossings)) :
    C.toUnorientedDiagram.stateCircles B = C.stateCircles B := by
  rw [stateCircles, filter_true_of_mem fun S _ i => i.elim0]
  refine (congrArg (· + C.numFreeCircles)
    (numClassesUnder_congr (Equiv.sumEmpty _ (Fin 0)) ?_ ?_)).symm <;>
    rintro (y | i) <;> first | rfl | exact i.elim0

end Closed

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

variable {b : ℕ} {D D' D'' : VirtualTangleDiagram b}

theorem isIso_refl (D : VirtualTangleDiagram b) : D.IsIso D :=
  ⟨rfl, rfl, Equiv.refl _, fun _ => rfl, fun x => by
    have hid : ∀ z : (Fin D.numCrossings × Fin 4) ⊕ Fin b,
        Sum.map (Prod.map (Equiv.refl _) id) id z = z := by
      rintro (⟨c, s⟩ | i) <;> rfl
    rw [hid, hid]⟩

theorem IsIso.symm (h : D.IsIso D') : D'.IsIso D := by
  obtain ⟨hfree, hin, e, hsign, hedge⟩ := h
  refine ⟨hfree.symm, hin.symm, e.symm, fun c => ?_, fun x => ?_⟩
  · simpa using (hsign (e.symm c)).symm
  · have hinv : ∀ z : (Fin D.numCrossings × Fin 4) ⊕ Fin b, Sum.map (Prod.map e.symm id) (id : Fin b → Fin b)
        (Sum.map (Prod.map e id) id z) = z := by rintro (⟨c, s⟩ | i) <;> simp
    have hinv' : ∀ z : (Fin D'.numCrossings × Fin 4) ⊕ Fin b, Sum.map (Prod.map e id) (id : Fin b → Fin b)
        (Sum.map (Prod.map e.symm id) id z) = z := by rintro (⟨c, s⟩ | i) <;> simp
    rw [← hinv (D.edge _), hedge, hinv']

theorem IsIso.trans (h : D.IsIso D') (h' : D'.IsIso D'') : D.IsIso D'' := by
  obtain ⟨hfree, hin, e, hsign, hedge⟩ := h
  obtain ⟨hfree', hin', e', hsign', hedge'⟩ := h'
  refine ⟨hfree.trans hfree', hin.trans hin', e.trans e', fun c => ?_, fun x => ?_⟩
  · exact (hsign' (e c)).trans (hsign c)
  · have hcomp : ∀ z : (Fin D.numCrossings × Fin 4) ⊕ Fin b, Sum.map (Prod.map (e.trans e') id) (id : Fin b → Fin b) z =
        Sum.map (Prod.map e' id) id (Sum.map (Prod.map e id) id z) := by
      rintro (⟨c, s⟩ | i) <;> rfl
    rw [hcomp, hcomp, hedge, hedge']

theorem IsIso.toUnoriented (h : D.IsIso D') :
    D.toUnorientedVirtualTangleDiagram.IsIso D'.toUnorientedVirtualTangleDiagram := by
  obtain ⟨hfree, -, e, -, hedge⟩ := h
  refine ⟨hfree, e, fun _ => false, fun x => ?_⟩
  have hmap : ∀ z : (Fin D.numCrossings × Fin 4) ⊕ Fin b,
      Sum.map (fun x : Fin D.numCrossings × Fin 4 => (e x.1, x.2 + if false then 2 else 0)) id z =
        Sum.map (Prod.map e id) id z := by
    rintro (⟨c, s⟩ | i) <;> simp
  simp only [hmap]
  exact hedge x

/-- A renumbering of the crossings that keeps signs, directions at the ends and edges is an
isomorphism. -/
theorem isIso_of_placeEquiv (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hfree : D.numFreeCircles = D'.numFreeCircles) (hin : D.isInward = D'.isInward)
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (hedge : ∀ x, UnorientedVirtualTangleDiagram.placeEquiv e (fun _ => false) (D.edge x) =
      D'.edge (UnorientedVirtualTangleDiagram.placeEquiv (D' := D'.toUnorientedVirtualTangleDiagram) e
        (fun _ => false) x)) : D.IsIso D' := by
  refine ⟨hfree, hin, e, hsign, fun x => ?_⟩
  have hmap : ∀ z,
      UnorientedVirtualTangleDiagram.placeEquiv (D := D.toUnorientedVirtualTangleDiagram)
      (D' := D'.toUnorientedVirtualTangleDiagram) e (fun _ => false) z = Sum.map (Prod.map e id)
          id z := by
    rintro (⟨c, s⟩ | i) <;> simp [UnorientedVirtualTangleDiagram.placeEquiv]
  simpa only [hmap] using hedge x

/-- As many strands run into the disc as out of it. -/
theorem card_inward (D : VirtualTangleDiagram b) :
    (univ.filter fun i => D.isInward i = true).card =
      (univ.filter fun i => D.isInward i = false).card := by
  let out : (Fin D.numCrossings × Fin 4) ⊕ Fin b → Bool :=
    Sum.elim (fun y => ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward
  have hflip : (univ.filter fun x => out x = true).card =
      (univ.filter fun x => out x = false).card := by
    refine card_bij (fun x _ => D.edge x) (fun x hx => ?_) (fun _ _ _ _ h => D.edge.injective h)
      (fun y hy => ⟨D.edge y, ?_, D.edge_edge y⟩)
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [show out (D.edge x) = !out x from D.edge_outgoing x, hx]
      rfl
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [show out (D.edge y) = !out y from D.edge_outgoing y, hy]
      rfl
  have hsplit : ∀ v : Bool, (univ.filter fun x => out x = v).card =
      (∑ c : Fin D.numCrossings, (univ.filter fun s : Fin 4 =>
        ![false, D.isPositive c, true, !D.isPositive c] s = v).card) +
        (univ.filter fun i => D.isInward i = v).card := fun v => by
    simp only [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hfour : ∀ p : Bool, (univ.filter fun s : Fin 4 => ![false, p, true, !p] s = true).card =
      (univ.filter fun s : Fin 4 => ![false, p, true, !p] s = false).card := by decide
  rw [hsplit, hsplit, sum_congr rfl fun c _ => hfour (D.isPositive c)] at hflip
  omega

end VirtualTangleDiagram

end Canon
