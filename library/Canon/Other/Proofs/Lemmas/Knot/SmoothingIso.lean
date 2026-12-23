import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso

/-!
# Renumbering a code renumbers its local changes

An isomorphism of codes carries the smoothings and the switch of a crossing to those of the
crossing that corresponds to it.
-/

noncomputable section

namespace Canon.UnorientedDiagram

open Finset

variable {D D' : UnorientedDiagram}

/-- A renumbering of slots renames the crossing. -/
theorem slotEquiv_fst (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool)
    (x : Fin D.numCrossings × Fin 4) : (slotEquiv e r x).1 = e x.1 := rfl

/-- A renumbering carries smoothing arcs to smoothing arcs. -/
theorem slotEquiv_arcPartner (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : Fin D.numCrossings → Bool) (b : Bool) (x : Fin D.numCrossings × Fin 4) :
    slotEquiv e r (D.arcPartner b x) = D'.arcPartner b (slotEquiv e r x) := by
  obtain ⟨d, s⟩ := x
  cases b <;> cases h : r d <;> fin_cases s <;>
    simp [slotEquiv, arcPartner, smoothPartner, h]

section

variable (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool)

/-- The renumbering of the crossings other than `c`. -/
def skipCongr (c : Fin D.numCrossings) :
    Fin (D.numCrossings - 1) ≃ Fin (D'.numCrossings - 1) :=
  (skipEquiv c).symm.trans ((e.subtypeEquiv (q := (· ≠ e c)) fun _ => e.injective.ne_iff.symm).trans
    (skipEquiv (e c)))

variable {e r}
variable (h : ∀ x, slotEquiv e r (D.edge x) = D'.edge (slotEquiv e r x))

include h

/-- A renumbering carries runs through a smoothed crossing to runs through its image. -/
theorem slotEquiv_bypass (c : Fin D.numCrossings) (b : Bool) (x : Fin D.numCrossings × Fin 4) :
    slotEquiv e r (D.bypass c b x) = D'.bypass (e c) b (slotEquiv e r x) := by
  have hc : ∀ y : Fin D.numCrossings × Fin 4, (slotEquiv e r y).1 ≠ e c ↔ y.1 ≠ c := fun y =>
    e.injective.ne_iff
  simp only [bypass, ← h, ← slotEquiv_arcPartner, hc]
  split_ifs <;> rfl

/-- Corresponding crossings have as many loops at them. -/
theorem loopsAt_congr (c : Fin D.numCrossings) (b : Bool) :
    D.loopsAt c b = D'.loopsAt (e c) b := by
  have hmap := closureUnder_map (slotEquiv e r) h (slotEquiv_arcPartner e r b)
  unfold loopsAt
  rw [← card_image_of_injective _ (image_injective (slotEquiv e r).injective)]
  congr 1
  ext S
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨T, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
    refine ⟨⟨_, (hmap x).symm⟩, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    exact congrArg e (hx z hz)
  · rintro ⟨⟨y, rfl⟩, hy⟩
    refine ⟨_, ⟨⟨(slotEquiv e r).symm y, rfl⟩, fun z hz => e.injective ?_⟩, ?_⟩
    · exact hy _ (by
        rw [← (slotEquiv e r).apply_symm_apply y, ← hmap]
        exact mem_image_of_mem _ hz)
    · rw [hmap, Equiv.apply_symm_apply]

/-- An isomorphism carries a smoothing to the smoothing of the same kind. -/
theorem isIso_smooth (hfree : D.numFreeCircles = D'.numFreeCircles) (c : Fin D.numCrossings)
    (b : Bool) : (D.smooth c b).IsIso (D'.smooth (e c) b) := by
  refine isIso_iff.2 ⟨congrArg₂ (· + ·) hfree (loopsAt_congr h c b), skipCongr e c,
    fun i => r ((skipEquiv c).symm i : Fin D.numCrossings), fun y => ?_⟩
  obtain ⟨z, rfl⟩ := (D.slotsAway c).surjective y
  have hne : ∀ w : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}, (slotEquiv e r w.1).1 ≠ e c :=
    fun w => e.injective.ne w.2
  have hφ : ∀ w : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c},
      slotEquiv (D := D.smooth c b) (D' := D'.smooth (e c) b) (skipCongr e c)
          (fun i => r ((skipEquiv c).symm i : Fin D.numCrossings)) (D.slotsAway c w) =
        D'.slotsAway (e c) ⟨slotEquiv e r w.1, hne w⟩ := by
    rintro ⟨⟨d, s⟩, hd⟩
    have hu := (skipEquiv c).symm_apply_apply ⟨d, hd⟩
    refine Prod.ext
      (congrArg (skipEquiv (e c)) (Subtype.ext (congrArg (fun u : {i : Fin D.numCrossings // i ≠ c} => e u.1) hu))) ?_
    exact congrArg (fun u : {i : Fin D.numCrossings // i ≠ c} => s + if r u.1 then 2 else 0) hu
  have hedge : ∀ (G : UnorientedDiagram) (a : Fin G.numCrossings)
      (w : {x : Fin G.numCrossings × Fin 4 // x.1 ≠ a}),
      (G.smooth a b).edge (G.slotsAway a w) = G.slotsAway a (G.bypassPerm a b w) := fun G a w =>
    congrArg (fun v => G.slotsAway a (G.bypassPerm a b v)) ((G.slotsAway a).symm_apply_apply w)
  rw [hedge, hφ, hφ]
  refine Eq.trans ?_ (hedge D' (e c) _).symm
  exact congrArg _ (Subtype.ext (slotEquiv_bypass h c b z.1))

/-- An isomorphism carries a switched crossing to a switched crossing. -/
theorem isIso_switchCrossing (hfree : D.numFreeCircles = D'.numFreeCircles)
    (c : Fin D.numCrossings) : (D.switchCrossing c).IsIso (D'.switchCrossing (e c)) := by
  set k := fun d : Fin D.numCrossings => if d = c then (1 : Fin 4) else 0
  set k' := fun d : Fin D'.numCrossings => if d = e c then (1 : Fin 4) else 0
  have hk : ∀ x, slotEquiv e r (D.rotateSlots k x) = D'.rotateSlots k' (slotEquiv e r x) :=
    fun x => (slotEquiv_add e r x.1 x.2 (k x.1)).trans (by
      simp [rotateSlots, slotEquiv_fst, k, k'])
  refine isIso_iff.2 ⟨hfree, e, r, fun (x : Fin D.numCrossings × Fin 4) => ?_⟩
  show slotEquiv e r ((D.rotateSlots k).symm (D.edge (D.rotateSlots k x))) =
    (D'.rotateSlots k').symm (D'.edge (D'.rotateSlots k' (slotEquiv e r x)))
  rw [← hk, ← h, Equiv.eq_symm_apply, ← hk, Equiv.apply_symm_apply]

end

/-- Every crossing of one of two isomorphic codes has one in the other at which the two
smoothings and the switch are isomorphic. -/
theorem IsIso.exists_crossing (h : D.IsIso D') (c : Fin D.numCrossings) :
    ∃ c' : Fin D'.numCrossings, (∀ b, (D.smooth c b).IsIso (D'.smooth c' b)) ∧
      (D.switchCrossing c).IsIso (D'.switchCrossing c') := by
  obtain ⟨hfree, e, r, hedge⟩ := h
  exact ⟨e c, fun b => isIso_smooth hedge hfree c b, isIso_switchCrossing hedge hfree c⟩

end Canon.UnorientedDiagram
