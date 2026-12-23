import Canon.Bridge.Proofs.Diagram.Code
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Links3.Proofs.Diagram.VirtualCode
import Canon.Lemmas.Virtual.StateBands
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.StandardForms.VirtualAlexander

/-!
# The states of a virtual link diagram and of its code

A virtual link diagram `Virtual.LinkDiagram` is a plane picture with two kinds of double points.
Its code in the sense of `Canon.UnorientedDiagram` keeps the classical crossings, numbered by `ν`,
and joins their ends as the strands do that run straight through the virtual crossings; curves
without classical crossings become free circles. This is `Published3.Links.VirtualStates.code`. An
oriented diagram has its oriented code `Published3.Links.VirtualCode.virtualCode`.

## Main results

* `Published3.Links.VirtualStates.stateCircles_agreement`: a state has as many circles in the code
  as in the picture.
* `Published3.Links.VirtualStates.numNegative_agreement`: the code of an oriented diagram has as
  many negative crossings as the picture.
-/

namespace Published3.Links.VirtualStates

open Diagram StateCircles

variable (X : Virtual.LinkDiagram) {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing)

/-- The virtual crossings of a diagram, in increasing order. -/
def virtualCrossings : List X.code.Crossing :=
  (List.finRange X.code.numCrossings).filter fun c => X.isVirtual c

/-- The listed crossings are those marked as virtual. -/
theorem mem_virtualCrossings {c : X.code.Crossing} :
    c ∈ virtualCrossings X ↔ X.isVirtual c = true := by
  simp [virtualCrossings]

/-- The crossings that are not listed are the classical ones. -/
theorem notMem_virtualCrossings {c : X.code.Crossing} :
    c ∉ virtualCrossings X ↔ X.isVirtual c = false := by
  simp [virtualCrossings]

/-- The ends of strands at the classical crossings. -/
abbrev ClassicalDart : Type := {d : X.code.Dart // X.isVirtual d.1 = false}

/-- The other end of the strand that starts at an end of a classical crossing and runs straight
through all virtual crossings on its way. -/
def strand : Equiv.Perm (ClassicalDart X) where
  toFun d := ⟨X.code.straightened (virtualCrossings X) d.1, (notMem_virtualCrossings X).1
    (X.code.straightened_fst_not_mem ((notMem_virtualCrossings X).2 d.2))⟩
  invFun d := ⟨X.code.straightened (virtualCrossings X) d.1, (notMem_virtualCrossings X).1
    (X.code.straightened_fst_not_mem ((notMem_virtualCrossings X).2 d.2))⟩
  left_inv _ := Subtype.ext (X.code.straightened_straightened _ _)
  right_inv _ := Subtype.ext (X.code.straightened_straightened _ _)

/-- The slots of the classical crossings, numbered by `ν`, with the upper strand of every crossing
at the odd slots. -/
def slotDart : Fin n × Fin 4 ≃ ClassicalDart X where
  toFun x := ⟨((ν x.1).1, X.code.slotShift (ν x.1).1 + ZMod.finEquiv 4 x.2), (ν x.1).2⟩
  invFun d := (ν.symm ⟨d.1.1, d.2⟩, (ZMod.finEquiv 4).symm (d.1.2 - X.code.slotShift d.1.1))
  left_inv x := by simp
  right_inv d := by simp

/-- The code of a virtual link diagram whose classical crossings are numbered by `ν`. -/
def code : Canon.UnorientedDiagram where
  numCrossings := n
  numFreeCircles := X.code.loops + X.code.closedStrands (virtualCrossings X)
  edge := (slotDart X ν).trans ((strand X).trans (slotDart X ν).symm)
  edge_edge x := by
    have h (d : ClassicalDart X) : strand X (strand X d) = d := (strand X).left_inv d
    simp [h]
  edge_ne x h := X.code.straightened_ne (virtualCrossings X) (slotDart X ν x).1
    (congrArg Subtype.val ((slotDart X ν).symm_apply_eq.1 h))

/-- The closed curves of two separate systems of darts are those of the one and those of the
other. -/
theorem numCircles_sumMap {L M : Type*} [Finite L] [Finite M] (α τ : L → L) (β σ : M → M) :
    numCircles (Sum.map α β) (Sum.map τ σ) = numCircles α τ + numCircles β σ := by
  have hl : ∀ {x y : L}, circleSetoid α τ x y →
      circleSetoid (Sum.map α β) (Sum.map τ σ) (Sum.inl x) (Sum.inl y) := fun h => by
    induction h with
    | rel a b h => exact .rel _ _ (h.imp (congrArg Sum.inl) (congrArg Sum.inl))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ i j => exact .trans _ _ _ i j
  have hr : ∀ {x y : M}, circleSetoid β σ x y →
      circleSetoid (Sum.map α β) (Sum.map τ σ) (Sum.inr x) (Sum.inr y) := fun h => by
    induction h with
    | rel a b h => exact .rel _ _ (h.imp (congrArg Sum.inr) (congrArg Sum.inr))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ i j => exact .trans _ _ _ i j
  let F : L ⊕ M → Quotient (circleSetoid α τ) ⊕ Quotient (circleSetoid β σ) :=
    Sum.map (Quotient.mk _) (Quotient.mk _)
  have hF : ∀ x y, circleSetoid (Sum.map α β) (Sum.map τ σ) x y → F x = F y := fun x y h => by
    induction h with
    | rel a b h =>
      rcases a with a | a
      · rcases h with h | h <;> subst h
        · exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inl rfl)))
        · exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inr rfl)))
      · rcases h with h | h <;> subst h
        · exact congrArg Sum.inr (Quotient.sound (.rel _ _ (Or.inl rfl)))
        · exact congrArg Sum.inr (Quotient.sound (.rel _ _ (Or.inr rfl)))
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ i j => exact i.trans j
  rw [numCircles, numCircles, numCircles, ← Nat.card_sum]
  refine Nat.card_eq_of_bijective (Quotient.lift F hF) ⟨?_, ?_⟩
  · intro p q h
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    rcases a with a | a <;> rcases b with b | b
    · exact Quotient.sound (hl (Quotient.exact (Sum.inl_injective h)))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact Quotient.sound (hr (Quotient.exact (Sum.inr_injective h)))
  · rintro (p | p) <;> induction p using Quotient.inductionOn with | _ a => ?_
    · exact ⟨Quotient.mk _ (Sum.inl a), rfl⟩
    · exact ⟨Quotient.mk _ (Sum.inr a), rfl⟩

/-- Crossings whose ends are joined straight across have two closed curves each. -/
theorem numCircles_opp {V : Type*} [Finite V] :
    numCircles (fun d : V × ZMod 4 => (d.1, d.2 + 2)) (fun d => (d.1, d.2 + 2)) =
      Nat.card V * 2 := by
  let F : V × ZMod 4 → V × Bool := fun d => (d.1, decide (d.2 = 1 ∨ d.2 = 3))
  have h2 : ∀ i : ZMod 4, decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by decide
  have hF : ∀ x y, circleSetoid (fun d : V × ZMod 4 => (d.1, d.2 + 2)) (fun d => (d.1, d.2 + 2))
      x y → F x = F y := fun x y h => by
    induction h with
    | rel a b h =>
      have h' : b = (a.1, a.2 + 2) := h.elim id id
      subst h'
      exact Prod.ext rfl (h2 a.2).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ i j => exact i.trans j
  have hb : Nat.card Bool = 2 := by simp
  rw [numCircles, ← hb, ← Nat.card_prod]
  refine Nat.card_eq_of_bijective (Quotient.lift F hF) ⟨?_, ?_⟩
  · intro p q h
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    obtain ⟨c, i⟩ := a
    obtain ⟨c', j⟩ := b
    obtain rfl : c = c' := congrArg Prod.fst h
    have key : ∀ i j : ZMod 4, decide (i = 1 ∨ i = 3) = decide (j = 1 ∨ j = 3) →
        j = i ∨ j = i + 2 := by decide
    rcases key i j (congrArg Prod.snd h) with rfl | rfl
    · rfl
    · exact Quotient.sound (.rel _ _ (Or.inl rfl))
  · rintro ⟨c, b⟩
    exact ⟨Quotient.mk _ (c, if b then 1 else 0), by cases b <;> rfl⟩

/-- The number of virtual crossings. -/
theorem card_virtual :
    Nat.card {c : X.code.Crossing // X.isVirtual c = true} = (virtualCrossings X).length := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, virtualCrossings,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext c
  simp

/-- The ends of strands, those at the classical crossings named by slots. -/
def dartEquiv :
    (Fin n × Fin 4) ⊕ ({c : X.code.Crossing // X.isVirtual c = true} × ZMod 4) ≃ X.code.Dart :=
  (Equiv.sumCongr (slotDart X ν)
    ({ toFun := fun d => ⟨(d.1.1, d.2), by simp [d.1.2]⟩
       invFun := fun d => (⟨d.1.1, by simpa using d.2⟩, d.1.2)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      {c : X.code.Crossing // X.isVirtual c = true} × ZMod 4 ≃
        {d : X.code.Dart // ¬X.isVirtual d.1 = false})).trans
    (Equiv.sumCompl fun d : X.code.Dart => X.isVirtual d.1 = false)

/-- The numbers of the classical crossings that a state smooths in the second way. -/
def secondSmoothings (s : X.State) : Finset (Fin n) := Finset.univ.filter fun i => s (ν i) = true

/-- A crossing is listed when the state smooths it in the second way. -/
theorem mem_secondSmoothings {s : X.State} {i : Fin n} :
    i ∈ secondSmoothings X ν s ↔ s (ν i) = true := by
  simp [secondSmoothings]

/-- The upper strand of a classical crossing is at the odd slots. -/
theorem isOver_slotDart (x : Fin n × Fin 4) :
    X.code.isOver (slotDart X ν x).1 = decide (x.2 = 1 ∨ x.2 = 3) := by
  have key : ∀ (b : Bool) (t : Fin 4),
      (decide ((if b = true then (0 : ZMod 4) else 1) + ZMod.finEquiv 4 t = 1 ∨
        (if b = true then (0 : ZMod 4) else 1) + ZMod.finEquiv 4 t = 3) == b) =
          decide (t = 1 ∨ t = 3) := by decide
  exact (X.code.isOver_eq _ _).trans (key (X.code.oddOver (ν x.1).1) x.2)

/-- A state has as many circles in the code of a virtual link diagram as in the diagram. -/
theorem stateCircles_code (s : X.State) :
    (code X ν).stateCircles (secondSmoothings X ν s) = X.numCircles s := by
  have hopp : ∀ c ∈ virtualCrossings X, ∀ i, X.smooth s (c, i) = (c, i + 2) := fun c hc i =>
    dif_neg (by rw [(mem_virtualCrossings X).1 hc]; exact Bool.noConfusion)
  have h1 := X.code.numCircles_straightened _ (X.smooth s) (X.smooth_involutive s) hopp
  let e : Fin n × Fin 4 → Fin n × Fin 4 := (code X ν).edge
  let p : Fin n × Fin 4 → Fin n × Fin 4 := (code X ν).smoothPartner (secondSmoothings X ν s)
  have h2 : StateCircles.numCircles (X.code.straightened (virtualCrossings X)) (X.smooth s) =
      StateCircles.numCircles e p + (virtualCrossings X).length * 2 := by
    rw [← card_virtual, ← numCircles_opp, ← numCircles_sumMap]
    refine StateCircles.Contraction.numCircles_congr _ _ _ _ (dartEquiv X ν) ?_ ?_
    · rintro (x | ⟨⟨c, hc⟩, i⟩)
      · exact congrArg Subtype.val ((slotDart X ν).apply_symm_apply (strand X _))
      · exact (X.code.straightened_of_mem ((mem_virtualCrossings X).2 hc) i).symm
    · rintro (⟨i, t⟩ | ⟨⟨c, hc⟩, i⟩)
      · have key : ∀ (a : ZMod 4) (b : Bool) (t : Fin 4),
            a + ZMod.finEquiv 4 (if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) t
              else ![1, 0, 3, 2] t) = if decide (t = 1 ∨ t = 3) = b
                then a + ZMod.finEquiv 4 t + 1 else a + ZMod.finEquiv 4 t - 1 := by decide
        have h3 : X.smooth s (slotDart X ν (i, t)).1 =
            X.code.smooth (fun _ => s (ν i)) (slotDart X ν (i, t)).1 := dif_pos (ν i).2
        have h4 : p (i, t) = (i, if s (ν i) = true then ![3, 2, 1, 0] t else ![1, 0, 3, 2] t) :=
          Prod.ext rfl (if_congr (mem_secondSmoothings X ν) rfl rfl)
        change (slotDart X ν (p (i, t))).1 = X.smooth s (slotDart X ν (i, t)).1
        rw [h3, PD.smooth, isOver_slotDart, h4]
        exact (congrArg (Prod.mk (ν i).1) (key (X.code.slotShift (ν i).1) (s (ν i)) t)).trans
          (apply_ite (Prod.mk (ν i).1) _ _ _)
      · exact (hopp c ((mem_virtualCrossings X).2 hc) i).symm
  have h5 : (code X ν).stateCircles (secondSmoothings X ν s) =
      StateCircles.numCircles e p +
        (X.code.loops + X.code.closedStrands (virtualCrossings X)) :=
    (Canon.UnorientedDiagram.stateCircles_eq _ _).trans (congrArg (· + _)
      (congrArg (fun R => Nat.card (Quotient (Relation.EqvGen.setoid R)))
        (funext₂ fun _ _ => propext (or_congr eq_comm eq_comm))))
  rw [h5, X.numCircles_eq]
  omega

/-- The code of a link diagram as the code of a tangle diagram without ends. -/
def closedTangle (D : Canon.UnorientedDiagram) : Canon.UnorientedVirtualTangleDiagram 0 where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := Equiv.sumCongr D.edge (Equiv.refl _)
  edge_edge x := by cases x <;> simp [D.edge_edge]
  edge_ne x := by
    cases x with
    | inl x => simp [D.edge_ne x]
    | inr i => exact i.elim0

/-- Forgetting that there are no ends gives the code back. -/
theorem toUnorientedDiagram_closedTangle (D : Canon.UnorientedDiagram) :
    (closedTangle D).toUnorientedDiagram = D := by
  obtain ⟨n, k, e, h1, h2⟩ := D
  rfl

/-- **Negative crossings.** An oriented virtual link diagram has as many negative classical
crossings as its code, read as the code of a tangle diagram without ends. -/
theorem numNegative_agreement (X : Virtual.OrientedDiagram) (ν : Fin n ≃ X.ClassicalCrossing) :
    (Canon.VirtualTangleDiagram.ofLinkDiagram (VirtualCode.virtualCode X ν)).numNegative =
      StandardForms.VirtualAlexander.numNegative X := by
  refine Finset.card_equiv ν fun i => ?_
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ, PD.sign_eq_ite_isPositiveAt]
  change X.code.isPositiveAt X.orientation (ν i).1 = false ↔ _
  cases X.code.isPositiveAt X.orientation (ν i).1 <;> simp

/-- **Circles of states.** A state of a virtual link diagram has as many closed curves as the same
state of its code, read as the code of a tangle diagram without ends. -/
theorem stateCircles_agreement (s : X.State) :
    (closedTangle (code X ν)).stateCircles (secondSmoothings X ν s) = X.numCircles s :=
  (Canon.UnorientedVirtualTangleDiagram.stateCircles_toUnorientedDiagram
    (closedTangle (code X ν)) _).symm.trans (stateCircles_code X ν s)

end Published3.Links.VirtualStates
