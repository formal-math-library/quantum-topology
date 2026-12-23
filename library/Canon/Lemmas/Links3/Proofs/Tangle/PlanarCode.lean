import Canon.Lemmas.CombinatorialMap.SubmapCount
import Canon.Lemmas.Tangle.CutOpenCounts
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Planar codes of tangle diagrams

A code `Canon.UnorientedVirtualTangleDiagram (a + b)` numbers the end points round the boundary of
the strip; the official codes name the `a` end points on the bottom line and the `b` end points on
the top line. `Published3.Links.PlanarCode.isPlanar_agreement` shows that the two conditions of
planarity, both given by Euler's formula, agree.
-/

open CombinatorialMapB

namespace Published3.Links.PlanarCode

/-- The classes under two permutations are the orbits of the group that they generate. -/
theorem numClassesUnder_eq_numOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Equiv.Perm α) : Canon.numClassesUnder f g = numOrbits {f, g} := by
  rw [Canon.numClassesUnder_eq_card_quotient f.injective g.injective, ← numCircles_eq_numOrbits]
  exact congrArg (fun R => Nat.card (Quotient (Relation.EqvGen.setoid R)))
    (funext₂ fun _ _ => propext (or_congr eq_comm eq_comm))

variable {a b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram (a + b))

/-- The ends of strands of a code, with the end points numbered from the left on the two lines
instead of round the boundary of the strip. -/
def place : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b) ≃
    (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  Equiv.sumCongr (Equiv.refl _) (Canon.stripBoundaryEquiv a b).symm

/-- The arcs of a code as a pairing of the ends of strands at the crossings and of the end points
on the bottom and top lines. -/
def stripEdge (d : (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :
    (Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  place D (D.edge ((place D).symm d))

/-- The code without its condition of planarity, in the official form. -/
def rawCode : TangleB.RawPD a b where
  numCrossings := D.numCrossings
  edge := stripEdge D
  edge_edge d := by simp [stripEdge, D.edge_edge]
  edge_ne d h := D.edge_ne ((place D).symm d) ((place D).eq_symm_apply.2 h)
  oddOver _ := true
  loops := D.numFreeCircles

theorem place_edge (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    place D (D.edge x) = (rawCode D).edgePerm (place D x) := by
  change _ = place D (D.edge ((place D).symm (place D x)))
  rw [Equiv.symm_apply_apply]

/-- One step back and one step forth. -/
theorem finRotate_mod {m : ℕ} (i : Fin m) :
    finRotate m ⟨(i + (m - 1)) % m, Nat.mod_lt _ i.pos⟩ = i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [finRotate_apply]
    refine Fin.ext ?_
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_sub_cancel, add_assoc,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem place_turn (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    place D (D.turn x) = (rawCode D).rotPerm (place D x) := by
  rcases x with x | i
  · exact ((rawCode D).rotPerm_apply_inl x).symm
  · refine congrArg Sum.inr (congrArg (Canon.stripBoundaryEquiv a b).symm ?_)
    change _ = (finRotate (a + b)).symm (Canon.stripBoundaryEquiv a b
      ((Canon.stripBoundaryEquiv a b).symm i))
    rw [Equiv.apply_symm_apply, Equiv.eq_symm_apply]
    exact finRotate_mod i

/-- The vertices of the code on the sphere: the crossings, and the outside of the strip if there
are end points. -/
theorem numOrbits_rotPerm : numOrbits {(rawCode D).rotPerm} =
    D.numCrossings + if a + b = 0 then 0 else 1 := by
  have hin := (rawCode D).sameCycle_rotPerm_inl
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    have hE : ∀ p : Fin 0 ⊕ Fin 0, False := fun p => p.elim Fin.elim0 Fin.elim0
    rw [numOrbits_singleton_eq_card_of_classifier (rawCode D).rotPerm
      (fun d : (rawCode D).Dart => Sum.elim (fun y => y.1) (fun p => (hE p).elim) d)
      (K := Fin D.numCrossings), Nat.card_eq_fintype_card, Fintype.card_fin]
    · rfl
    · rintro (d | p)
      · rfl
      · exact (hE p).elim
    · exact fun c => ⟨Sum.inl (c, 0), rfl⟩
    · rintro (⟨c, i⟩ | p) (⟨c', i'⟩ | p') h
      · obtain rfl : c = c' := h
        exact (hin c i).symm.trans (hin c i')
      · exact (hE p').elim
      · exact (hE p).elim
      · exact (hE p).elim
  · rw [numOrbits_singleton_eq_card_of_classifier (rawCode D).rotPerm
      (fun d : (rawCode D).Dart => Sum.elim (fun y => some y.1) (fun _ => none) d)
      (K := Option (Fin D.numCrossings)), Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_fin]
    · rintro (d | p) <;> rfl
    · rintro (_ | c)
      · exact ⟨Sum.inr ((Canon.stripBoundaryEquiv a b).symm ⟨0, Nat.pos_of_ne_zero h⟩), rfl⟩
      · exact ⟨Sum.inl (c, 0), rfl⟩
    · rintro (⟨c, i⟩ | p) (⟨c', i'⟩ | p') h
      · obtain rfl : c = c' := Option.some_injective _ h
        exact (hin c i).symm.trans (hin c i')
      · exact absurd h (by simp)
      · exact absurd h (by simp)
      · exact (rawCode D).sameCycle_rotPerm_inr p p'

/-- **Planarity.** A code of a tangle diagram with numbered ends is planar exactly when its arcs,
as a pairing of the ends at the crossings and of the end points on the two lines, are planar. -/
theorem isPlanar_agreement : D.IsPlanar ↔ TangleB.PD.IsPlanar (stripEdge D) := by
  have hf : D.numFaces = numOrbits {(rawCode D).rotPerm * (rawCode D).edgePerm} := by
    have h : numOrbits {(rawCode D).rotPerm * (rawCode D).edgePerm} =
        numOrbits {(rawCode D).rotPerm * (rawCode D).edgePerm, 1} := by
      unfold numOrbits
      rw [Set.pair_comm, Subgroup.closure_insert_one]
    rw [h, ← numClassesUnder_eq_numOrbits]
    exact Canon.numClassesUnder_congr (place D)
      (fun x => (place_turn D _).trans (congrArg _ (place_edge D x))) fun _ => rfl
  have hp : Canon.numClassesUnder D.edge D.turn =
      numOrbits {(rawCode D).rotPerm, (rawCode D).edgePerm} := by
    rw [Set.pair_comm, ← numClassesUnder_eq_numOrbits]
    exact Canon.numClassesUnder_congr (place D) (place_edge D) (place_turn D)
  have he := card_eq_two_mul_numOrbits (α := (rawCode D).edgePerm) (rawCode D).edge_edge
    (rawCode D).edge_ne
  have hc : Fintype.card (rawCode D).Dart = 4 * D.numCrossings + (a + b) := by
    change Fintype.card ((Fin D.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)) = _
    simp [mul_comm]
  refine Iff.trans ?_ (((rawCode D).isPlanar_iff_euler).symm.trans (rawCode D).isPlanar_iff)
  rw [Canon.UnorientedVirtualTangleDiagram.IsPlanar, hf, hp, numOrbits_rotPerm]
  split_ifs <;> omega

end Published3.Links.PlanarCode
