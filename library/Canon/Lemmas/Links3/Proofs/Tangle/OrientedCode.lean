/-
Orientations of codes of tangle diagrams.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.PresentsRelabel
import Canon.Lemmas.Links3.Proofs.Tangle.ProjectionPresents

/-!
# Orientations of codes of tangle diagrams

An oriented code `Canon.VirtualTangleDiagram` starts the numbering of the four ends at each crossing
with the incoming end of the lower strand. An orientation of an official code comes from such an
oriented code once some of the crossings are given a half turn.

## Main results

* `Published3.Links.Slab.exists_isoCarrying`: isomorphic codes have the same orientations.
* `Published3.Links.Slab.isoCarrying_orient`: every orientation of a code comes from an oriented
  code.
-/

noncomputable section

open TangleB.RawPD

namespace Published3.Links.Slab

open PlanarCode

variable {n m : ℕ} {D D' : Canon.UnorientedVirtualTangleDiagram (n + m)}

/-- A renumbering of the crossings of a code with a half turn at some of them, on the places of the
code. -/
def turnMap (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → (Fin D'.numCrossings × Fin 4) ⊕ Fin (n + m) :=
  Sum.map (fun x => (e x.1, x.2 + if r x.1 then 2 else 0)) id

/-- The same renumbering on the darts of the official codes. -/
def turnDart (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool) :
    (rawCode D).Dart → (rawCode D').Dart :=
  dartMap e fun c => if r c then 2 else 0

/-- The renumbering on the places is the official relabelling of the darts. -/
theorem place_turnMap (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m)) :
    place D' (turnMap e r x) = turnDart e r (place D x) := by
  have key (j : Fin 4) (s : Bool) : (j + if s then 2 else 0) =
      (HAdd.hAdd (α := ZMod 4) (β := ZMod 4) j (if s then 2 else 0)) := by cases s <;> rfl
  rcases x with ⟨c, j⟩ | i
  exacts [congrArg Sum.inl (Prod.ext rfl (key j (r c))), rfl]

/-- An isomorphism of codes that respects given directions is a relabelling of the official
codes. -/
theorem isoCarrying_of_turnMap (hl : D.numFreeCircles = D'.numFreeCircles)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool)
    (h : ∀ x, turnMap e r (D.edge x) = D'.edge (turnMap e r x)) {dir : (rawCode D).Dart → Bool}
    {dir' : (rawCode D').Dart → Bool}
    (hdir : ∀ x, dir' (place D' (turnMap e r x)) = dir (place D x)) :
    IsoCarrying (rawCode D) (rawCode D') dir dir' := by
  refine ⟨hl, e, fun c => if r c then 2 else 0, fun d => ?_, fun x => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ := (place D).surjective d
    have h₁ : (rawCode D').edge (place D' (turnMap e r x)) = place D' (D'.edge (turnMap e r x)) :=
      (place_edge D' _).symm
    have h₂ : (rawCode D).edge (place D x) = place D (D.edge x) := (place_edge D x).symm
    rw [← h, place_turnMap, place_turnMap] at h₁
    rw [h₂]
    exact h₁
  · obtain ⟨c, j⟩ := x
    change ((decide (j + (if r c then 2 else 0) = 1 ∨ j + (if r c then 2 else 0) = 3)) == true) =
      (decide (j = 1 ∨ j = 3) == true)
    generalize r c = s
    revert j s
    decide
  · obtain ⟨x, rfl⟩ := (place D).surjective d
    exact (congrArg dir' (place_turnMap e r x)).symm.trans (hdir x)

/-- Isomorphic codes have the same orientations. -/
theorem exists_isoCarrying (h : D.IsIso D') (o : (rawCode D).Orientation) :
    ∃ o' : (rawCode D').Orientation, IsoCarrying (rawCode D) (rawCode D') o.out o'.out := by
  obtain ⟨hl, e, r, he⟩ := h
  obtain ⟨-, e', r', hedge, hover, -⟩ :=
    isoCarrying_of_turnMap hl e r he (dir := fun _ => true) (dir' := fun _ => true) fun _ => rfl
  exact ⟨o.relabel hedge, hl, e', r', hedge, hover, fun d =>
    congrArg o.out (dartInv_dartMap e' r' d)⟩

/-- The half turns at the crossings of a code that put the incoming end of the lower strand
first. -/
def orientTurn (o : (rawCode D).Orientation) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) :=
  turnMap (D' := D) (Equiv.refl _) fun c => o.out (Sum.inl (c, 0))

/-- Two half turns are a full turn. -/
theorem orientTurn_orientTurn (o : (rawCode D).Orientation)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m)) : orientTurn o (orientTurn o x) = x := by
  rcases x with ⟨c, j⟩ | i
  · refine congrArg Sum.inl (Prod.ext rfl ?_)
    change j + (if o.out (Sum.inl (c, 0)) then 2 else 0) +
      (if o.out (Sum.inl (c, 0)) then 2 else 0) = j
    generalize o.out (Sum.inl (c, 0)) = s
    revert j s
    decide
  · rfl

/-- The directions of an orientation at the ends after the half turns. -/
theorem out_orientTurn (o : (rawCode D).Orientation)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m)) :
    Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
      ![false, o.out (place D (orientTurn o (Sum.inl (y.1, 1)))), true,
        !o.out (place D (orientTurn o (Sum.inl (y.1, 1))))] y.2)
      (fun i => o.out (place D (Sum.inr i))) x = o.out (place D (orientTurn o x)) := by
  rcases x with ⟨c, j⟩ | i
  · have hopp (j : Fin 4) : o.out (place D (orientTurn o (Sum.inl (c, j + 2)))) =
        !o.out (place D (orientTurn o (Sum.inl (c, j)))) := by
      refine Eq.trans (congrArg (fun i : ZMod 4 => o.out (Sum.inl (c, i))) ?_)
        (o.out_opp (c, (j + if o.out (Sum.inl (c, 0)) then 2 else 0 : Fin 4)))
      exact add_right_comm (G := Fin 4) j 2 _
    have h0 : o.out (place D (orientTurn o (Sum.inl (c, 0)))) = false := by
      change o.out (Sum.inl (c, 0 + if o.out (Sum.inl (c, 0)) then 2 else 0)) = false
      cases h : o.out (Sum.inl (c, 0))
      · exact h
      · exact (o.out_opp (c, 0)).trans (congrArg Bool.not h)
    fin_cases j
    · exact h0.symm
    · rfl
    · exact ((hopp 0).trans (by rw [h0]; rfl)).symm
    · exact (hopp 1).symm
  · rfl

/-- The oriented code of a code with an orientation. -/
def orient (o : (rawCode D).Orientation) : Canon.VirtualTangleDiagram (n + m) where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := Function.Involutive.toPerm (fun x => orientTurn o (D.edge (orientTurn o x)))
    fun x => by simp [orientTurn_orientTurn, D.edge_edge]
  edge_edge x := Function.Involutive.toPerm_involutive _ x
  edge_ne x h := D.edge_ne (orientTurn o x)
    (((orientTurn_orientTurn o _).symm.trans (congrArg (orientTurn o) h)))
  isPositive c := o.out (place D (orientTurn o (Sum.inl (c, 1))))
  isInward i := o.out (place D (Sum.inr i))
  edge_outgoing x := by
    refine (out_orientTurn o _).trans (Eq.trans ?_ (congrArg Bool.not (out_orientTurn o x)).symm)
    change o.out (place D (orientTurn o (orientTurn o (D.edge (orientTurn o x))))) = _
    rw [orientTurn_orientTurn]
    exact (congrArg o.out (place_edge D _)).trans (o.out_edge _)

/-- The oriented code without its directions is the code. -/
theorem orient_isIso (o : (rawCode D).Orientation) :
    (orient o).toUnorientedVirtualTangleDiagram.IsIso D :=
  ⟨rfl, Equiv.refl _, fun c => o.out (Sum.inl (c, 0)), fun _ => orientTurn_orientTurn o _⟩

/-- **Orientations.** The oriented code has the directions of the orientation. -/
theorem isoCarrying_orient (o : (rawCode D).Orientation) :
    IsoCarrying (rawCode D) (rawCode (orient o).toUnorientedVirtualTangleDiagram) o.out
      (orientation (orient o)).out :=
  isoCarrying_of_turnMap (D := D) (D' := (orient o).toUnorientedVirtualTangleDiagram) rfl
    (Equiv.refl _) (fun c => o.out (Sum.inl (c, 0)))
    (fun x => congrArg (fun y => orientTurn o (D.edge y)) (orientTurn_orientTurn o x).symm)
    fun x => (congrArg (orient o).isOutgoing (Equiv.symm_apply_apply _ _)).trans
      ((out_orientTurn o (orientTurn o x)).trans
        (congrArg (fun y => o.out (place D y)) (orientTurn_orientTurn o x)))

end Published3.Links.Slab
