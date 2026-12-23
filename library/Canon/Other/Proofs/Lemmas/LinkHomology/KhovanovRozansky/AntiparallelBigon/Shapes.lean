import Canon.Other.Proofs.Lemmas.Knot.Tangle.ParallelBigon
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Marking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CodeInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingInvariance

/-!
# Reduction of antiparallel bigons to normal forms

A bigon of opposite strands is one of two normal forms, perhaps with the crossings exchanged and
the ends turned half round. Renumbering the ends keeps shifted complexes, so it is enough to
treat the normal forms.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open VirtualTangleDiagram

/-- The code with no crossing, circle or end. -/
def emptyCode : VirtualTangleDiagram 0 where
  __ := UnorientedVirtualTangleDiagram.circles 0
  isPositive := fun c => c.elim0
  isInward := fun i => i.elim0
  edge_outgoing := by rintro (⟨c, -⟩ | i); exacts [c.elim0, i.elim0]

/-- Renumbering the ends of a code is the same as doing so beside the empty code. -/
lemma isIso_juxtapose_emptyCode {b b' : ℕ} (e : Fin b ≃ Fin b') (L : VirtualTangleDiagram b) :
    (renumberEnds ((finCongr (Nat.zero_add b)).trans e)
      (VirtualTangleDiagram.juxtapose emptyCode L)).IsIso (renumberEnds e L) := by
  let e' := (finCongr (Nat.zero_add b)).trans e
  let Φ := (juxtaposePlace emptyCode.numCrossings L.numCrossings 0 b).trans
    ((Equiv.refl _).sumCongr e')
  let Ψ := (Equiv.refl (Fin L.numCrossings × Fin 4)).sumCongr e
  let f : Fin (0 + L.numCrossings) ≃ Fin L.numCrossings := finCongr (Nat.zero_add _)
  refine ⟨Nat.zero_add _, funext fun j => ?_, f, ?_, ?_⟩
  · show Fin.append emptyCode.isInward L.isInward (e'.symm j) = L.isInward (e.symm j)
    rw [show e'.symm j = Fin.natAdd 0 (e.symm j) from Fin.ext (Nat.zero_add _).symm,
      Fin.append_right]
  · intro c
    induction c using Fin.addCases with
    | left c => exact Fin.elim0 (c : Fin 0)
    | right c =>
      show L.isPositive _ = Fin.append emptyCode.isPositive L.isPositive (Fin.natAdd _ c)
      exact (congrArg L.isPositive (Fin.ext (Nat.zero_add _))).trans
        (Fin.append_right emptyCode.isPositive L.isPositive c).symm
  · intro x
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rcases y with ((⟨c, -⟩ | i) | y)
    · exact c.elim0
    · exact i.elim0
    · have hΦ : ∀ z, Sum.map (Prod.map f id) id (Φ (Sum.inr z)) = Ψ z := by
        rintro (⟨c, k⟩ | i)
        · exact congrArg (fun a => Sum.inl (a, k)) (Fin.ext (Nat.zero_add _))
        · exact congrArg (fun a => Sum.inr (e a)) (Fin.ext (Nat.zero_add _))
      show Sum.map (Prod.map f id) id
          (Φ (Sum.map emptyCode.edge L.edge (Φ.symm (Φ (Sum.inr y))))) =
        Ψ (L.edge (Ψ.symm (Sum.map (Prod.map f id) id (Φ (Sum.inr y)))))
      rw [Equiv.symm_apply_apply, hΦ, Equiv.symm_apply_apply, Sum.map_inr, hΦ]

/-- Renumbering the ends keeps shifted complexes. -/
theorem IsShiftedComplex.renumberEnds {n b b' : ℕ} (e : Fin b ≃ Fin b')
    {L L' : VirtualTangleDiagram b} (h : IsShiftedComplex n L L') :
    IsShiftedComplex n (VirtualTangleDiagram.renumberEnds e L)
      (VirtualTangleDiagram.renumberEnds e L') :=
  (IsShiftedComplex.of_isIso n (isIso_juxtapose_emptyCode e L)).symm.trans
    ((h.juxtapose (keepsShiftRight n) emptyCode ((finCongr (Nat.zero_add b)).trans e)).trans
      (IsShiftedComplex.of_isIso n (isIso_juxtapose_emptyCode e L')))

namespace AntiparallelBigon

/-- A bigon of opposite strands is a normal form, turned half round if its first crossing is
left-handed. -/
theorem isIso_bigon {p q : Bool} {s t : Fin 4} (h : IsBigonShape p q s t)
    (hanti : (bigonAt p q s t h).isInward 0 ≠ (bigonAt p q s t h).isInward 1) :
    (bigonAt p q s t h).IsIso
      (VirtualTangleDiagram.renumberEnds (halfTurnEnds (!p))
        (bigon ((bigonAt p q s t h).isInward 0))) := by
  let φ : Bool → (Fin 2 × Fin 4) ⊕ Fin 4 → (Fin 2 × Fin 4) ⊕ Fin 4 := fun c =>
    Sum.map (fun y => (if c then y.1 + 1 else y.1, y.2)) id
  let slots : Fin 4 → Fin 4 → (Fin 2 × Fin 4) ⊕ Fin 4 → (Fin 2 × Fin 4) ⊕ Fin 4 := fun s t =>
    Sum.elim (bigonSlots s t) fun j => Sum.inl (bigonEnds s t j)
  let inw : Bool → Bool → Fin 4 → Fin 4 → Fin 4 → Bool := fun p q s t j =>
    !slotLeaves (![p, q] (bigonEnds s t j).1) (bigonEnds s t j).2
  suffices key : ∀ (p q : Bool) (s t : Fin 4), IsBigonShape p q s t →
      inw p q s t 0 ≠ inw p q s t 1 → ∀ r : Bool, inw p q s t 0 = r →
      ∀ u : Fin 4, u = (if r then 3 else 1) →
        (∀ j, inw p q s t j = inw true false u u ((halfTurnEnds (!p)).symm j)) ∧
        (∀ a : Fin 2, ![true, false] (if !p then a + 1 else a) = ![p, q] a) ∧
        ∀ x : (Fin 2 × Fin 4) ⊕ Fin 4, φ (!p) (slots s t x) =
          Sum.map id (halfTurnEnds (!p))
            (slots u u (Sum.map id (halfTurnEnds (!p)).symm (φ (!p) x))) by
    obtain ⟨hin, hsign, hedge⟩ := key p q s t h hanti _ rfl _ rfl
    let e : Fin 2 ≃ Fin 2 :=
      { toFun := fun a => if !p then a + 1 else a
        invFun := fun a => if !p then a + 1 else a
        left_inv := by clear hin hsign hedge h hanti; revert p; decide
        right_inv := by clear hin hsign hedge h hanti; revert p; decide }
    exact ⟨rfl, funext hin, e, hsign, hedge⟩
  set_option synthInstance.maxSize 1024 in set_option synthInstance.maxHeartbeats 400000 in
    decide +kernel

/-- Two arcs of opposite directions are kept by turning the ends half round. -/
lemma isIso_arcsPair_halfTurn (c ρ : Bool) :
    (VirtualTangleDiagram.renumberEnds (halfTurnEnds c) (arcsPair ρ (!ρ))).IsIso
      (arcsPair ρ (!ρ)) := by
  refine ⟨rfl, funext fun j => ?_, Equiv.refl _, fun a => Fin.elim0 (a : Fin 0), fun x => ?_⟩
  · show ![ρ, !ρ, !!ρ, !ρ] ((halfTurnEnds c).symm j) = ![ρ, !ρ, !!ρ, !ρ] j
    revert c ρ j; decide
  · rcases x with ⟨a, -⟩ | j
    · exact Fin.elim0 (a : Fin 0)
    · show Sum.inr ((halfTurnEnds c) (![3, 2, 1, 0] ((halfTurnEnds c).symm j))) =
        Sum.inr (![3, 2, 1, 0] j)
      congr 1
      revert c j; decide

end AntiparallelBigon

/-- If the complexes of the two normal forms are those of two arcs, so are those of every bigon of
opposite strands. -/
theorem IsShiftedComplex.bigonAt_of_normal {n : ℕ}
    (H : ∀ ρ, IsShiftedComplex n (AntiparallelBigon.bigon ρ) (arcsPair ρ (!ρ)))
    {p q : Bool} {s t : Fin 4} (h : IsBigonShape p q s t)
    (hanti : (VirtualTangleDiagram.bigonAt p q s t h).isInward 0 ≠
      (VirtualTangleDiagram.bigonAt p q s t h).isInward 1) :
    IsShiftedComplex n (VirtualTangleDiagram.bigonAt p q s t h)
      (arcsPair ((VirtualTangleDiagram.bigonAt p q s t h).isInward 0)
        ((VirtualTangleDiagram.bigonAt p q s t h).isInward 1)) := by
  have key := (IsShiftedComplex.of_isIso n (AntiparallelBigon.isIso_bigon h hanti)).trans
    (((H _).renumberEnds (halfTurnEnds (!p))).trans (IsShiftedComplex.of_isIso n
      (AntiparallelBigon.isIso_arcsPair_halfTurn (!p)
        ((VirtualTangleDiagram.bigonAt p q s t h).isInward 0))))
  rwa [Bool.eq_not_of_ne hanti.symm]

end Canon.LinkHomology.KhovanovRozansky
