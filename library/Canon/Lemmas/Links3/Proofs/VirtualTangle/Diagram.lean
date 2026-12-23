import Canon.Lemmas.BarNatan.TangleActRegions
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Published3.VirtualTangle.Diagram

/-!
# Virtual tangle diagrams and their codes

A code `Canon.UnorientedVirtualTangleDiagram b` joins the four slots of every crossing and `b`
numbered ends in pairs, and the upper strand of a crossing always runs through its slots `1` and
`3`. A record `Published3.VirtualTangleDiagram b` joins the same points in pairs and says of each
crossing which of its two strands is the upper one.

## Main results

* `Published3.Links.VirtualTangleCode.range_ofCode`: the codes are the records in which the strand
  through the darts `1` and `3` is the upper one at every crossing.
* `Published3.Links.VirtualTangleCode.isIso_ofCode_iff`: two codes are codes of one diagram exactly
  when the two records are records of one diagram.
* `Published3.Links.VirtualTangleCode.exists_isIso_ofCode`: every diagram has a code.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.TangleDiagram

variable {b : ℕ}

/-- The slots of `n` crossings and the `b` ends of a code, as the marked points of a wiring
diagram. -/
def slotEquiv (n b : ℕ) : (Fin n × Fin 4) ⊕ Fin b ≃ ArcEnd (Fin n) (fun _ => 4) b :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaEquivProd _ _).symm)

/-- The record that belongs to a code. -/
def ofCode (D : Canon.UnorientedVirtualTangleDiagram b) : VirtualTangleDiagram b where
  numCrossings := D.numCrossings
  arcs :=
    { pair := fun x => slotEquiv _ b (D.edge ((slotEquiv _ b).symm x))
      pair_pair := fun x => by simp [D.edge_edge]
      pair_ne := fun x hx => D.edge_ne _ ((Equiv.eq_symm_apply _).2 hx)
      loops := D.numFreeCircles }
  oddOver _ := true

theorem ofCode_injective : Function.Injective (ofCode (b := b)) := by
  rintro ⟨n, l, e, _, _⟩ ⟨n', l', e', _, _⟩ H
  obtain rfl : n = n' := congrArg VirtualTangleDiagram.numCrossings H
  have H' := eq_of_heq (VirtualTangleDiagram.mk.inj H).2.1
  obtain rfl : l = l' := congrArg ArcDiagram.loops H'
  obtain rfl : e = e' := Equiv.ext fun x => by
    have := congrFun (congrArg ArcDiagram.pair H') (slotEquiv _ b x)
    simpa using this
  rfl

/-- **The codes** are the records in which the strand through the darts `1` and `3` is the upper one
at every crossing. -/
theorem range_ofCode : Set.range (ofCode (b := b)) = {X | ∀ c, X.oddOver c = true} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨D, rfl⟩ c
    rfl
  · rintro ⟨n, ⟨p, hp, hp', l⟩, o⟩ hX
    obtain rfl : o = fun _ => true := funext hX
    refine ⟨⟨n, l, (slotEquiv n b).trans ((Function.Involutive.toPerm p hp).trans
      (slotEquiv n b).symm), fun x => ?_, fun x hx => hp' (slotEquiv n b x)
        ((slotEquiv n b).symm_apply_eq.1 hx)⟩, ?_⟩
    · change (slotEquiv n b).symm (p (slotEquiv n b ((slotEquiv n b).symm (p (slotEquiv n b x))))) =
        x
      rw [Equiv.apply_symm_apply, hp, Equiv.symm_apply_apply]
    · simp only [ofCode, Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl

/-- The arcs of the record of a code are its edges. -/
theorem pair_slotEquiv (D : Canon.UnorientedVirtualTangleDiagram b)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (ofCode D).arcs.pair (slotEquiv D.numCrossings b x) =
      slotEquiv D.numCrossings b (D.edge x) :=
  congrArg (fun y => slotEquiv _ b (D.edge y)) ((slotEquiv _ b).symm_apply_apply x)

/-- Renumbering the crossings and turning some of them by a half turn, in the two forms. -/
theorem slotEquiv_map {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (x : (Fin n × Fin 4) ⊕ Fin b) :
    slotEquiv n' b (Sum.map (fun x => (e x.1, x.2 + r x.1)) id x) =
      relabel e r (slotEquiv n b x) := by
  rcases x with x | i <;> rfl

/-- **Two codes of one diagram.** Two codes are the same unoriented virtual tangle diagram exactly
when their records are records of one virtual tangle diagram. -/
theorem isIso_ofCode_iff {D D' : Canon.UnorientedVirtualTangleDiagram b} :
    (ofCode D).IsIso (ofCode D') ↔ D.IsIso D' := by
  have key (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Fin 4) :
      (∀ x, (ofCode D').arcs.pair (relabel e r x) = relabel e r ((ofCode D).arcs.pair x)) ↔
        ∀ x, Sum.map (fun x : Fin D.numCrossings × Fin 4 => (e x.1, x.2 + r x.1)) id (D.edge x) =
          D'.edge (Sum.map (fun x => (e x.1, x.2 + r x.1)) id x) := by
    refine (slotEquiv D.numCrossings b).forall_congr_right.symm.trans (forall_congr' fun x => ?_)
    have h := congrArg (ofCode D').arcs.pair (slotEquiv_map e r x)
    have h' := congrArg (relabel e r) (pair_slotEquiv D x)
    exact (Eq.congr (h.symm.trans (pair_slotEquiv D' _))
      (h'.trans (slotEquiv_map e r _).symm)).trans
        ((slotEquiv _ b).apply_eq_iff_eq.trans eq_comm)
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨e, r, h, ho⟩
    have hr : ∀ i : Fin 4, true = (true != decide (i = 1 ∨ i = 3)) →
        i = if decide (i = 2) = true then (2 : Fin 4) else 0 := by
      decide
    refine ⟨e, fun c => decide (r c = 2), ?_⟩
    have hr' : r = fun c => if decide (r c = 2) = true then (2 : Fin 4) else 0 :=
      funext fun c => hr _ (ho c)
    rw [hr'] at h
    exact (key e _).1 h
  · rintro ⟨e, r, h⟩
    refine ⟨e, fun c => if r c then 2 else 0, (key e _).2 h, fun c => ?_⟩
    have hr : ∀ a : Bool, true = (true != decide ((if a = true then (2 : Fin 4) else 0) = 1 ∨
        (if a = true then (2 : Fin 4) else 0) = 3)) := by
      decide
    exact hr _

/-- **Every diagram has a code.** -/
theorem exists_isIso_ofCode (X : VirtualTangleDiagram b) :
    ∃ D : Canon.UnorientedVirtualTangleDiagram b, (ofCode D).IsIso X := by
  let r : Fin X.numCrossings → Fin 4 := fun c => if X.oddOver c then 0 else 1
  let ρ : Equiv.Perm (ArcEnd (Fin X.numCrossings) (fun _ => 4) b) :=
    ⟨relabel (Equiv.refl _) r, relabel (Equiv.refl _) fun c => -r c,
      relabel_symm_relabel (Equiv.refl _) r, relabel_relabel_symm (Equiv.refl _) r⟩
  let Y : VirtualTangleDiagram b := ⟨X.numCrossings,
    { pair := fun x => ρ.symm (X.arcs.pair (ρ x))
      pair_pair := fun x => by
        rw [Equiv.apply_symm_apply, X.arcs.pair_pair, Equiv.symm_apply_apply]
      pair_ne := fun x hx => X.arcs.pair_ne _ ((Equiv.symm_apply_eq _).1 hx)
      loops := X.arcs.loops }, fun _ => true⟩
  obtain ⟨D, hD⟩ : Y ∈ Set.range ofCode := by
    rw [range_ofCode]
    exact fun _ => rfl
  refine ⟨D, hD ▸ ⟨rfl, Equiv.refl _, r, fun x => ?_, fun c => ?_⟩⟩
  · exact (ρ.apply_symm_apply _).symm
  · have key : ∀ a : Bool, a = (true != decide ((if a then (0 : Fin 4) else 1) = 1 ∨
        (if a then (0 : Fin 4) else 1) = 3)) := by
      decide
    exact key _

end Published3.Links.VirtualTangleCode
