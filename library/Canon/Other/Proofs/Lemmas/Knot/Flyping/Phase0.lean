import Canon.Other.Proofs.Lemmas.Knot.Flyping.ReducedCode
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PrimeDiagram

/-!
# The frame of a reduced alternating code of a prime link

Black faces are the faces of over slots and white faces those of under slots. So the frame of a
connected planar code is spherical, and its black faces are as many as the circles of the all-`A`
state. For a prime link the code is connected and has no free circle. Two such codes of one link
share the numbers of crossings and of black faces.

## Main results

* `Canon.Flyping.isSpherical_ofDiagram`, `Canon.Flyping.isReduced_ofDiagram`
* `Canon.Flyping.isConnected_of_isPrime`
* `Canon.Flyping.numBlack_ofDiagram_eq`
-/

namespace Canon.Flyping

open UnorientedDiagram

variable {D D' : UnorientedDiagram} {L : Link} (h : D.IsAlternating)

/-- The edge from an under slot ends at the over slot of that edge. -/
theorem Frame.edge_underSlot (m : Fin D.numCrossings × Bool) :
    D.edge (Frame.underSlot m) = Frame.overSlot ((Frame.ofDiagram h).under.symm m) := by
  conv_lhs => rw [← (Frame.ofDiagram h).under.apply_symm_apply m]
  rw [← Frame.edge_ofDiagram h, D.edge_edge]

/-- Turning from an under slot gives the over slot of the same corner pair. -/
theorem Frame.turn_underSlot (k : Fin D.numCrossings × Bool) :
    D.turn (Frame.underSlot k) = Frame.overSlot k := by
  obtain ⟨c, i⟩ := k
  cases i <;> rfl

/-- Turning from an over slot gives the under slot of the other corner. -/
theorem Frame.turn_overSlot (k : Fin D.numCrossings × Bool) :
    D.turn (Frame.overSlot k) = Frame.underSlot (Frame.flip k) := by
  obtain ⟨c, i⟩ := k
  cases i <;> simp [UnorientedDiagram.turn, Frame.overSlot, Frame.underSlot]

/-- The face after the over slot of an edge is black. -/
theorem Frame.turn_edge_overSlot (k : Fin D.numCrossings × Bool) :
    D.turn (D.edge (Frame.overSlot k)) = Frame.overSlot ((Frame.ofDiagram h).under k) := by
  rw [Frame.edge_ofDiagram h, Frame.turn_underSlot]

/-- The face after an under slot is white. -/
theorem Frame.turn_edge_underSlot (m : Fin D.numCrossings × Bool) :
    D.turn (D.edge (Frame.underSlot m)) = Frame.underSlot ((Frame.ofDiagram h).whiteNext m) := by
  rw [Frame.edge_underSlot h, Frame.turn_overSlot]
  rfl

/-- Edges of one black face have their over slots on one face. -/
theorem faceSetoid_overSlot {k l : Fin D.numCrossings × Bool}
    (hkl : Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k l) :
    D.faceSetoid (Frame.overSlot k) (Frame.overSlot l) := by
  induction hkl with
  | rel a b hab => exact hab ▸ .rel _ _ (Or.inl (Frame.turn_edge_overSlot h a))
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Corners of one white face have their under slots on one face. -/
theorem faceSetoid_underSlot {k l : Fin D.numCrossings × Bool}
    (hkl : Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k l) :
    D.faceSetoid (Frame.underSlot k) (Frame.underSlot l) := by
  induction hkl with
  | rel a b hab => exact hab ▸ .rel _ _ (Or.inl (Frame.turn_edge_underSlot h a))
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The black and white faces are all faces. -/
theorem numBlack_add_numWhite :
    (Frame.ofDiagram h).numBlack + (Frame.ofDiagram h).numWhite = D.numFaces := by
  set F := Frame.ofDiagram h
  let S := Relation.EqvGen.setoid fun a b => F.under a = b
  let T := Relation.EqvGen.setoid fun a b => F.whiteNext a = b
  let π : Fin D.numCrossings × Fin 4 → Quotient S ⊕ Quotient T := fun x =>
    if (Frame.slot.symm x).2 then Sum.inl (Quotient.mk'' (Frame.slot.symm x).1)
    else Sum.inr (Quotient.mk'' (Frame.slot.symm x).1)
  have πo : ∀ k, π (Frame.overSlot k) = Sum.inl (Quotient.mk'' k) := fun k => by
    rw [show Frame.overSlot k = Frame.slot (k, true) from rfl]
    simp only [π, Equiv.symm_apply_apply, if_true]
  have πu : ∀ k, π (Frame.underSlot k) = Sum.inr (Quotient.mk'' k) := fun k => by
    rw [show Frame.underSlot k = Frame.slot (k, false) from rfl]
    simp only [π, Equiv.symm_apply_apply, Bool.false_eq_true, if_false]
  have key : ∀ x y, D.faceSetoid x y → π x = π y := fun x y hxy =>
    (Setoid.eqvGen_le (s := Setoid.ker π) (by
      rintro a b (rfl | rfl)
      · show π a = π (D.turn (D.edge a))
        obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective a
        cases o
        · show π (Frame.underSlot k) = π (D.turn (D.edge (Frame.underSlot k)))
          rw [Frame.turn_edge_underSlot h, πu, πu]
          exact congrArg Sum.inr (Quotient.sound' (.rel _ _ rfl))
        · show π (Frame.overSlot k) = π (D.turn (D.edge (Frame.overSlot k)))
          rw [Frame.turn_edge_overSlot h, πo, πo]
          exact congrArg Sum.inl (Quotient.sound' (.rel _ _ rfl))
      · rfl)) hxy
  let e : Quotient D.faceSetoid ≃ Quotient S ⊕ Quotient T :=
    { toFun := fun q => Quotient.liftOn' q π key
      invFun := Sum.elim
        (Quotient.map' Frame.overSlot fun _ _ hkl => faceSetoid_overSlot h hkl)
        (Quotient.map' Frame.underSlot fun _ _ hkl => faceSetoid_underSlot h hkl)
      left_inv := fun q => Quotient.inductionOn' q fun x => by
        obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective x
        cases o
        · show Sum.elim _ _ (π (Frame.underSlot k)) = _
          rw [πu]
          rfl
        · show Sum.elim _ _ (π (Frame.overSlot k)) = _
          rw [πo]
          rfl
      right_inv := fun q => by
        rcases q with q | q <;> induction q using Quotient.inductionOn' with | h k => ?_
        · exact πo k
        · exact πu k }
  have hinj : Function.Injective fun x => D.turn (D.edge x) :=
    D.turn_injective.comp D.edge.injective
  rw [numFaces, numClassesUnder_eq_card_quotient hinj Function.injective_id,
    Nat.card_congr e, Nat.card_sum]
  rfl

/-- The frame of a connected planar code with a crossing is spherical. -/
theorem isSpherical_ofDiagram (hp : D.IsPlanar) (hc : D.IsConnected) (hn : 0 < D.numCrossings) :
    (Frame.ofDiagram h).IsSpherical := by
  set F := Frame.ofDiagram h
  let S := Relation.EqvGen.setoid fun a b => F.under a = b ∨ Frame.flip a = b
  refine ⟨?_, ?_⟩
  · let π : Fin D.numCrossings × Fin 4 → Quotient S := fun x =>
      Quotient.mk'' (Frame.slot.symm x).1
    have πo : ∀ k, π (Frame.overSlot k) = Quotient.mk'' k := fun k => by
      simp only [π, show Frame.overSlot k = Frame.slot (k, true) from rfl, Equiv.symm_apply_apply]
    have πu : ∀ k, π (Frame.underSlot k) = Quotient.mk'' k := fun k => by
      simp only [π, show Frame.underSlot k = Frame.slot (k, false) from rfl,
        Equiv.symm_apply_apply]
    have key : ∀ x y, generatedSetoid D.edge D.turn x y → π x = π y := fun x y hxy =>
      (Setoid.eqvGen_le (s := Setoid.ker π) (by
        rintro a b (rfl | rfl)
        · show π a = π (D.edge a)
          obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective a
          cases o
          · show π (Frame.underSlot k) = π (D.edge (Frame.underSlot k))
            rw [Frame.edge_underSlot h, πu, πo]
            exact (Quotient.sound' (show S (F.under.symm k) k from
              .rel _ _ (Or.inl (F.under.apply_symm_apply k)))).symm
          · show π (Frame.overSlot k) = π (D.edge (Frame.overSlot k))
            rw [Frame.edge_ofDiagram h, πu, πo]
            exact Quotient.sound' (.rel _ _ (Or.inl rfl))
        · show π a = π (D.turn a)
          obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective a
          cases o
          · show π (Frame.underSlot k) = π (D.turn (Frame.underSlot k))
            rw [Frame.turn_underSlot, πu, πo]
          · show π (Frame.overSlot k) = π (D.turn (Frame.overSlot k))
            rw [Frame.turn_overSlot, πu, πo]
            exact Quotient.sound' (.rel _ _ (Or.inr rfl)))) hxy
    have : Subsingleton (Quotient S) := ⟨fun p q => Quotient.inductionOn₂' p q fun k l => by
      rw [← πo k, ← πo l]
      exact key _ _ (hc.rel _ _)⟩
    have : Nonempty (Quotient S) := ⟨Quotient.mk'' (⟨0, hn⟩, false)⟩
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  · have h₁ : numClassesUnder D.edge D.turn = 1 := by
      rw [numClassesUnder_eq_card_quotient D.edge.injective D.turn_injective]
      have : Subsingleton (Quotient (generatedSetoid D.edge D.turn)) :=
        ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (hc.rel x y)⟩
      have : Nonempty (Quotient (generatedSetoid D.edge D.turn)) :=
        ⟨Quotient.mk _ (⟨0, hn⟩, 0)⟩
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    have hf : D.numFaces = D.numCrossings + 2 * numClassesUnder D.edge D.turn := hp
    rw [numBlack_add_numWhite h, Fintype.card_fin, hf, h₁]

/-- The frame of a reduced planar code is reduced. -/
theorem isReduced_ofDiagram (hp : D.IsPlanar) (hr : D.IsReduced) :
    (Frame.ofDiagram h).IsReduced := by
  intro k
  have key : ∀ x : Fin D.numCrossings × Fin 4, ¬ D.faceSetoid x (x.1, x.2 + 2) := fun x =>
    hp.not_faceSetoid_opposite (hr x.1) x.2
  obtain ⟨c, i⟩ := k
  refine ⟨fun hk => key (Frame.overSlot (c, i)) ?_, fun hk => key (Frame.underSlot (c, i)) ?_⟩
  · convert faceSetoid_overSlot h hk using 1
    cases i <;> simp [Frame.overSlot]
  · convert faceSetoid_underSlot h hk using 1
    cases i <;> simp [Frame.underSlot]

/-- The black faces are the circles of the all-`A` state, free circles aside. -/
theorem numBlack_add_numFreeCircles :
    (Frame.ofDiagram h).numBlack + D.numFreeCircles = D.stateCircles ∅ := by
  set F := Frame.ofDiagram h
  let S := Relation.EqvGen.setoid fun a b => F.under a = b
  let R := generatedSetoid D.edge (D.smoothPartner ∅)
  let π : Fin D.numCrossings × Fin 4 → Quotient S := fun x => Quotient.mk'' (Frame.slot.symm x).1
  have smoothed : ∀ k, D.smoothPartner ∅ (Frame.overSlot k) = Frame.underSlot k ∧
      D.smoothPartner ∅ (Frame.underSlot k) = Frame.overSlot k := by
    rintro ⟨c, i⟩
    cases i <;> simp [UnorientedDiagram.smoothPartner, Frame.overSlot, Frame.underSlot]
  have πo : ∀ k, π (Frame.overSlot k) = Quotient.mk'' k := fun k => by
    simp only [π, show Frame.overSlot k = Frame.slot (k, true) from rfl, Equiv.symm_apply_apply]
  have πu : ∀ k, π (Frame.underSlot k) = Quotient.mk'' k := fun k => by
    simp only [π, show Frame.underSlot k = Frame.slot (k, false) from rfl, Equiv.symm_apply_apply]
  have key : ∀ x y, R x y → π x = π y := fun x y hxy =>
    (Setoid.eqvGen_le (s := Setoid.ker π) (by
      rintro a b (rfl | rfl)
      · show π a = π (D.edge a)
        obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective a
        cases o
        · show π (Frame.underSlot k) = π (D.edge (Frame.underSlot k))
          rw [Frame.edge_underSlot h, πu, πo]
          exact (Quotient.sound' (show S (F.under.symm k) k from
            .rel _ _ (F.under.apply_symm_apply k))).symm
        · show π (Frame.overSlot k) = π (D.edge (Frame.overSlot k))
          rw [Frame.edge_ofDiagram h, πu, πo]
          exact Quotient.sound' (.rel _ _ rfl)
      · show π a = π (D.smoothPartner ∅ a)
        obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective a
        cases o
        · show π (Frame.underSlot k) = π (D.smoothPartner ∅ (Frame.underSlot k))
          rw [(smoothed k).2, πu, πo]
        · show π (Frame.overSlot k) = π (D.smoothPartner ∅ (Frame.overSlot k))
          rw [(smoothed k).1, πu, πo])) hxy
  have back : ∀ k l, S k l → R (Frame.overSlot k) (Frame.overSlot l) := by
    intro k l hkl
    refine (Setoid.eqvGen_le (s := R.comap Frame.overSlot) ?_) hkl
    rintro a _ rfl
    refine .trans _ _ _ (.rel _ _ (Or.inl (Frame.edge_ofDiagram h a)))
      (.rel _ _ (Or.inr ?_))
    exact (smoothed _).2
  let e : Quotient R ≃ Quotient S :=
    { toFun := fun q => Quotient.liftOn' q π key
      invFun := Quotient.map' Frame.overSlot back
      left_inv := fun q => Quotient.inductionOn' q fun x => by
        obtain ⟨⟨k, o⟩, rfl⟩ := Frame.slot.surjective x
        cases o
        · show Quotient.map' Frame.overSlot back (π (Frame.underSlot k)) = _
          rw [πu]
          exact Quotient.sound' (.rel _ _ (Or.inr (smoothed k).1))
        · show Quotient.map' Frame.overSlot back (π (Frame.overSlot k)) = _
          rw [πo]
          rfl
      right_inv := fun q => Quotient.inductionOn' q fun k => πo k }
  rw [UnorientedDiagram.stateCircles, numClassesUnder_eq_card_quotient D.edge.injective
    (D.smoothPartner_involutive _).injective, Nat.card_congr e]
  rfl

/-- A reduced alternating code of a prime link is connected, and has a crossing and no free
circle. -/
theorem isConnected_of_isPrime (hD : D.Represents L) (hL : L.IsPrime) (hr : D.IsReduced)
    (h : D.IsAlternating) :
    D.IsPlanar ∧ D.IsConnected ∧ D.numFreeCircles = 0 ∧ 0 < D.numCrossings := by
  obtain ⟨E, hE, hEL⟩ := hD.exists_linkDiagram
  have hn := LinkDiagram.numCrossings_pos_of_isPrime hEL hL
  have hc := LinkDiagram.isConnected_of_isPrime hEL hL (hE.isAlternating_iff.2 h)
    (hE.isReduced_iff.2 hr)
  refine ⟨hE.isPlanar_iff.1 hEL.isPlanar, hE.isConnected_iff.1 hc, ?_, hE.numCrossings_eq ▸ hn⟩
  exact hE.1.symm.trans (E.numFreeCircles_eq_zero hc hn)

/-- Reduced alternating codes of one prime link have equally many crossings and, in their
frames, equally many black faces. -/
theorem numBlack_ofDiagram_eq (h' : D'.IsAlternating) (hD : D.Represents L)
    (hD' : D'.Represents L) (hL : L.IsPrime) (hr : D.IsReduced) (hr' : D'.IsReduced) :
    D.numCrossings = D'.numCrossings ∧
      (Frame.ofDiagram h).numBlack = (Frame.ofDiagram h').numBlack := by
  obtain ⟨E, hE, hEL⟩ := hD.exists_linkDiagram
  obtain ⟨E', hE', hEL'⟩ := hD'.exists_linkDiagram
  have a := hE.isAlternating_iff.2 h
  have a' := hE'.isAlternating_iff.2 h'
  have r := hE.isReduced_iff.2 hr
  have r' := hE'.isReduced_iff.2 hr'
  refine ⟨?_, ?_⟩
  · rw [← hE.numCrossings_eq, ← hE'.numCrossings_eq]
    exact hEL.numCrossings_eq hEL' a r a' r'
  · have hs := hEL.stateCircles_empty_eq hEL' a r a' r'
    obtain ⟨e, he⟩ := hE.exists_stateCircles_eq
    obtain ⟨e', he'⟩ := hE'.exists_stateCircles_eq
    have hb := numBlack_add_numFreeCircles h
    have hb' := numBlack_add_numFreeCircles h'
    rw [(isConnected_of_isPrime hD hL hr h).2.2.1] at hb
    rw [(isConnected_of_isPrime hD' hL hr' h').2.2.1] at hb'
    rw [he, he', Finset.map_empty, Finset.map_empty] at hs
    omega

end Canon.Flyping
