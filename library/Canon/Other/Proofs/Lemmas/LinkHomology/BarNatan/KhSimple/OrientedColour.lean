import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.ColourValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket

/-!
# The colours of the oriented resolution

In the oriented resolution of a planar tangle diagram colour each point by the orientation and the
checkerboard colour beside it: this is constant on each circle and arc, and the two strands at a
crossing differ. So every edge of the cube at this state has value zero.

## Main definitions

* `Canon.VirtualTangleDiagram.orientedState`: the oriented resolution;
* `Canon.VirtualTangleDiagram.IsOrientedColour`: colours as above.

## Main results

* `Canon.VirtualTangleDiagram.exists_isOrientedColour`;
* `Canon.VirtualTangleDiagram.IsOrientedColour.cobordismColour_stateSaddle_left`,
  `Canon.VirtualTangleDiagram.IsOrientedColour.cobordismColour_stateSaddle_right`: zero.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open Sum BarNatan UnorientedVirtualTangleDiagram

variable {b : ℕ} {T : VirtualTangleDiagram b}

variable (T) in
/-- The oriented resolution: the negative crossings have the `1`-smoothing. -/
def orientedState : Finset (Fin T.numCrossings) :=
  Finset.univ.filter fun c => T.isPositive c = false

variable (T) in
theorem card_orientedState : (T.orientedState.card : ℤ) - T.numNegative = 0 :=
  sub_self _

/-- A colouring of the places that is constant on the paths of the oriented resolution and differs
on the two strands at each crossing. -/
structure IsOrientedColour (T : VirtualTangleDiagram b) (col : T.Place → Bool) : Prop where
  /-- An edge has one colour. -/
  edge : ∀ x, col (T.edge x) = col x
  /-- A smoothed strand has one colour. -/
  smoothPartner : ∀ x, col (T.smoothPartner T.orientedState x) = col x
  /-- The two strands at a crossing differ. -/
  ne : ∀ c, col (inl (c, 0)) ≠ col (inl (c, 2))

/-- A planar diagram has such colours, with any given checkerboard round the rim. -/
theorem exists_isOrientedColour (hT : T.IsPlanar) (G : Fin b → Bool)
    (hG : ∀ j, G ((finRotate b).symm j) = !G j) :
    ∃ col, IsOrientedColour T col ∧ ∀ j, col (inr j) = xor (G j) (T.isInward j) := by
  obtain ⟨col₀, hturn, hedge⟩ := hT.exists_colouring
  obtain ⟨v, hv⟩ : ∃ v, ∀ j, xor (col₀ (inr j)) v = G j := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exact ⟨false, fun j => absurd j.pos (by omega)⟩
    refine ⟨xor (col₀ (inr ⟨0, h⟩)) (G ⟨0, h⟩), fun j => ?_⟩
    obtain ⟨m, hm⟩ := j
    induction m with
    | zero => simp
    | succ m ih =>
      have : NeZero b := ⟨h.ne'⟩
      have e : (finRotate b).symm ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
        refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        exact (Nat.mod_eq_of_lt hm).symm
      have h₁ := hturn (inr ⟨m + 1, hm⟩)
      rw [turn_inr, e] at h₁
      have h₂ := hG ⟨m + 1, hm⟩
      rw [e] at h₂
      have h₃ := ih (by omega)
      rw [h₁, h₂] at h₃
      revert h₃
      generalize col₀ (inr ⟨m + 1, hm⟩) = p, xor (col₀ (inr ⟨0, h⟩)) (G ⟨0, h⟩) = q,
        G ⟨m + 1, hm⟩ = r
      revert p q r
      decide
  let dir : T.Place → Bool :=
    Sum.elim (fun y => ![false, T.isPositive y.1, true, !T.isPositive y.1] y.2) T.isInward
  refine ⟨fun x => xor (xor (col₀ x) v) (dir x), ⟨fun x => ?_, fun x => ?_, fun c => ?_⟩,
    fun j => congrArg (xor · _) (hv j)⟩
  · show xor (xor (col₀ (T.edge x)) v) (dir (T.edge x)) = _
    rw [hedge, show dir (T.edge x) = !dir x from T.edge_outgoing x]
    cases col₀ x <;> cases v <;> cases dir x <;> rfl
  · rcases x with ⟨c, s⟩ | j
    swap
    · rfl
    have h₁ : col₀ (inl (c, 1)) = !col₀ (inl (c, 0)) := hturn (inl (c, 0))
    have h₂ : col₀ (inl (c, 2)) = !col₀ (inl (c, 1)) := hturn (inl (c, 1))
    have h₃ : col₀ (inl (c, 3)) = !col₀ (inl (c, 2)) := hturn (inl (c, 2))
    cases hc : T.isPositive c <;> fin_cases s <;>
      simp [UnorientedVirtualTangleDiagram.smoothPartner, orientedState, hc, dir, h₁, h₂, h₃]
  · have h₁ : col₀ (inl (c, 1)) = !col₀ (inl (c, 0)) := hturn (inl (c, 0))
    have h₂ : col₀ (inl (c, 2)) = !col₀ (inl (c, 1)) := hturn (inl (c, 1))
    simp [dir, h₁, h₂]

variable {col : T.Place → Bool} {hT : T.IsPlanar} {B : Finset (Fin T.numCrossings)}

variable (col hT) in
open scoped Classical in
/-- The colours of the circles of the oriented resolution; free circles have the first colour. -/
def circleColour : (stateSmoothing hT T.orientedState).Circle → Bool :=
  Sum.elim (fun K => decide (∃ z ∈ K.1, col z = true)) fun _ => false

theorem IsOrientedColour.eq_of_stateSetoid (h : IsOrientedColour T col) {x y : T.Place}
    (hxy : T.stateSetoid T.orientedState x y) : col x = col y := by
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    exacts [(h.edge x).symm, (h.smoothPartner x).symm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem IsOrientedColour.arc (h : IsOrientedColour T col) (j : Fin b) :
    col (inr ((stateSmoothing hT T.orientedState).arc j)) = col (inr j) := by
  rw [stateSmoothing_arc]
  exact (h.eq_of_stateSetoid
    ((T.stateJoins_iff _).1 (T.stateJoins_stateOtherEnd T.orientedState j)).2).symm

theorem IsOrientedColour.colour_stateAtom (h : IsOrientedColour T col) (x : T.Place) :
    Sum.elim (circleColour col hT) (col ∘ inr) (stateAtom hT T.orientedState x) = col x := by
  rw [stateAtom]
  split_ifs with hx
  · exact (h.eq_of_stateSetoid hx.choose_spec).symm
  · have key : ∀ z ∈ closureUnder T.edge (T.smoothPartner T.orientedState) x, col z = col x :=
      fun z hz => (h.eq_of_stateSetoid ((T.mem_stateClass_iff _).1 hz)).symm
    have hxx : x ∈ closureUnder T.edge (T.smoothPartner T.orientedState) x :=
      (T.mem_stateClass_iff _).2 (.refl _)
    show decide (∃ z ∈ closureUnder T.edge (T.smoothPartner T.orientedState) x, col z = true) =
      col x
    cases hc : col x
    · exact decide_eq_false fun ⟨z, hz, hz'⟩ => by simp [key z hz, hc] at hz'
    · exact decide_eq_true ⟨x, hxx, hc⟩

/-- Across an edge of the cube the two strands at its crossing are on one piece. -/
theorem exists_ne_on_piece (h : IsOrientedColour T col) {B B' : Finset (Fin T.numCrossings)}
    (hB : T.orientedState = B ∨ T.orientedState = B') (hlt : B ⋖ B') :
    ∃ c, col (inl (c, 0)) ≠ col (inl (c, 2)) ∧
      T.sweepClass B B' {inl (c, 0)} = T.sweepClass B B' {inl (c, 2)} := by
  obtain ⟨c, hc, rfl⟩ := Finset.covBy_iff_exists_insert.1 hlt
  refine ⟨c, h.ne c, sweepClass_singleton_eq_iff.2 ?_⟩
  have hl : ∀ x, T.sweepSetoid B (insert c B) x (T.smoothPartner B x) := fun x =>
    (le_sup_left : T.stateSetoid B ≤ _) (.rel _ _ (.inr rfl))
  have hr : ∀ x, T.sweepSetoid B (insert c B) x (T.smoothPartner (insert c B) x) := fun x =>
    (le_sup_right : T.stateSetoid (insert c B) ≤ _) (.rel _ _ (.inr rfl))
  have h₁ := hl (inl (c, 0))
  have h₂ := hr (inl (c, 1))
  simp only [UnorientedVirtualTangleDiagram.smoothPartner, hc, if_false, Finset.mem_insert_self,
    if_true] at h₁ h₂
  exact (T.sweepSetoid _ _).trans' h₁ h₂

theorem IsOrientedColour.cobordismColour_stateSaddle_left (h : IsOrientedColour T col)
    (hlt : T.orientedState ⋖ B) (w : (stateSmoothing hT B).Circle → Bool) :
    cobordismColour (stateSaddle hT hlt) (circleColour col hT) w (col ∘ inr) = 0 := by
  obtain ⟨c, hne, hpiece⟩ := exists_ne_on_piece h (.inl rfl) hlt
  obtain ⟨p, hp, ha, ha'⟩ := exists_component_of_piece_eq hT (B' := B)
    (a := Sum.map id inr (stateAtom hT T.orientedState (inl (c, 0))))
    (a' := Sum.map id inr (stateAtom hT T.orientedState (inl (c, 2))))
    (by rw [atomPiece_stateAtom_source, atomPiece_stateAtom_source, hpiece])
  refine colourValue_eq_zero _ hp (componentColourValue_eq_zero _ ha ha' ?_)
  have key : ∀ z : (stateSmoothing hT T.orientedState).Circle ⊕ Fin b,
      boundaryColour (circleColour col hT) w (col ∘ inr) (Sum.map id inr z) =
        Sum.elim (circleColour col hT) (col ∘ inr) z := by rintro (z | z) <;> rfl
  rwa [key, key, h.colour_stateAtom, h.colour_stateAtom]

theorem IsOrientedColour.cobordismColour_stateSaddle_right (h : IsOrientedColour T col)
    (hlt : B ⋖ T.orientedState) (w : (stateSmoothing hT B).Circle → Bool) :
    cobordismColour (stateSaddle hT hlt) w (circleColour col hT) (col ∘ inr) = 0 := by
  obtain ⟨c, hne, hpiece⟩ := exists_ne_on_piece h (.inr rfl) hlt
  obtain ⟨p, hp, ha, ha'⟩ := exists_component_of_piece_eq hT (B := B)
    (a := inr (stateAtom hT T.orientedState (inl (c, 0))))
    (a' := inr (stateAtom hT T.orientedState (inl (c, 2))))
    (by rw [atomPiece_stateAtom_target, atomPiece_stateAtom_target, hpiece])
  refine colourValue_eq_zero _ hp (componentColourValue_eq_zero _ ha ha' ?_)
  simp only [boundaryColour, Sum.elim_inr]
  rwa [h.colour_stateAtom, h.colour_stateAtom]

end Canon.VirtualTangleDiagram

end
