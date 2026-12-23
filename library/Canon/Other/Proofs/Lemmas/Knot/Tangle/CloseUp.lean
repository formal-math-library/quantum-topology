import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves

/-!
# Closing up a tangle code

A pairing of the ends closes a tangle code to a link code; so that no circle is left without a
crossing, every end gets a kink of its own. The circles of such a code under a pairing of slots are
those of the tangle that meet no end, those of the two pairings of the ends and one for each
cut-off monogon.
-/

namespace Canon

/-- A pairing of `b` ends: an involution without fixed points. -/
abbrev EndPairing (b : ℕ) : Type := {q : Fin b → Fin b // q.Involutive ∧ ∀ i, q i ≠ i}

namespace EndPairing

variable {b : ℕ}

/-- The number of circles formed by two pairings of the same ends. -/
noncomputable def loops (P Q : EndPairing b) : ℕ :=
  Nat.card (Quotient (generatedSetoid P.1 Q.1))

/-- Two different pairings form fewer circles than a pairing with itself. -/
theorem loops_lt {P Q : EndPairing b} (h : P ≠ Q) : loops P Q < loops Q Q := by
  obtain ⟨i, hi⟩ : ∃ i, P.1 i ≠ Q.1 i := Function.ne_iff.1 fun e => h (Subtype.ext e)
  have hle : generatedSetoid Q.1 Q.1 ≤ generatedSetoid P.1 Q.1 :=
    Setoid.eqvGen_le fun x y hxy => .rel _ _ (Or.inr (by simpa using hxy))
  have hcl : generatedSetoid Q.1 Q.1 ≤ Setoid.ker (fun x => x = i ∨ x = Q.1 i) :=
    Setoid.eqvGen_le fun x y hxy => by
      obtain rfl : Q.1 x = y := by simpa using hxy
      refine propext ?_
      constructor
      · rintro (rfl | rfl)
        exacts [Or.inr rfl, Or.inl (Q.2.1 i)]
      · rintro (hx | hx)
        exacts [Or.inr (by rw [← hx, Q.2.1 x]), Or.inl (Q.2.1.injective hx)]
  refine Setoid.card_quotient_lt_of_rel hle (a := i) (c := P.1 i) (fun hr => ?_)
    (.rel _ _ (Or.inl rfl))
  rcases (iff_of_eq (hcl hr)).1 (Or.inl rfl) with h1 | h1
  exacts [P.2.2 i h1, hi h1]

end EndPairing

namespace UnorientedVirtualTangleDiagram

open Finset

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b)

/-- A place of the tangle as a slot of a closed-up code: end `i` is slot `2` of crossing `i` of
the new ones. -/
def closePlace : (Fin D.numCrossings × Fin 4) ⊕ Fin b → Fin (D.numCrossings + b) × Fin 4 :=
  Sum.elim (fun y => (Fin.castAdd b y.1, y.2)) fun i => (Fin.natAdd D.numCrossings i, 2)

theorem closePlace_injective : Function.Injective D.closePlace := by
  rintro (⟨c, s⟩ | i) (⟨c', s'⟩ | i') h <;>
    simp [closePlace, Fin.ext_iff] at h ⊢ <;> omega

/-- The edges of the closed-up code: each new crossing carries a monogon, and the pairing joins
the free slots of the new crossings. -/
def closeEdge (Q : EndPairing b) (x : Fin (D.numCrossings + b) × Fin 4) :
    Fin (D.numCrossings + b) × Fin 4 :=
  Fin.addCases (fun c => D.closePlace (D.edge (.inl (c, x.2))))
    (fun i => ![(Fin.natAdd _ i, 1), (Fin.natAdd _ i, 0), D.closePlace (D.edge (.inr i)),
      (Fin.natAdd _ (Q.1 i), 3)] x.2) x.1

theorem closeEdge_closePlace (Q : EndPairing b) (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    D.closeEdge Q (D.closePlace x) = D.closePlace (D.edge x) := by
  rcases x with ⟨c, s⟩ | i <;> simp [closeEdge, closePlace]

theorem closeEdge_zero (Q : EndPairing b) (i : Fin b) :
    D.closeEdge Q (Fin.natAdd _ i, 0) = (Fin.natAdd _ i, 1) := by simp [closeEdge]

theorem closeEdge_one (Q : EndPairing b) (i : Fin b) :
    D.closeEdge Q (Fin.natAdd _ i, 1) = (Fin.natAdd _ i, 0) := by simp [closeEdge]

theorem closeEdge_three (Q : EndPairing b) (i : Fin b) :
    D.closeEdge Q (Fin.natAdd _ i, 3) = (Fin.natAdd _ (Q.1 i), 3) := by simp [closeEdge]

theorem exists_closePlace_or (x : Fin (D.numCrossings + b) × Fin 4) :
    (∃ y, x = D.closePlace y) ∨ ∃ i, x = (Fin.natAdd _ i, 0) ∨ x = (Fin.natAdd _ i, 1) ∨
      x = (Fin.natAdd _ i, 3) := by
  obtain ⟨k, s⟩ := x
  induction k using Fin.addCases with
  | left c => exact Or.inl ⟨.inl (c, s), rfl⟩
  | right i =>
    have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
    rcases hs with rfl | rfl | rfl | rfl
    exacts [Or.inr ⟨i, Or.inl rfl⟩, Or.inr ⟨i, Or.inr (Or.inl rfl)⟩, Or.inl ⟨.inr i, rfl⟩,
      Or.inr ⟨i, Or.inr (Or.inr rfl)⟩]

theorem closeEdge_closeEdge (Q : EndPairing b) (x : Fin (D.numCrossings + b) × Fin 4) :
    D.closeEdge Q (D.closeEdge Q x) = x := by
  rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
  · rw [closeEdge_closePlace, closeEdge_closePlace, D.edge_edge]
  · rw [closeEdge_zero, closeEdge_one]
  · rw [closeEdge_one, closeEdge_zero]
  · rw [closeEdge_three, closeEdge_three, Q.2.1 i]

theorem closeEdge_ne (Q : EndPairing b) (x : Fin (D.numCrossings + b) × Fin 4) :
    D.closeEdge Q x ≠ x := by
  rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
  · rw [closeEdge_closePlace]
    exact D.closePlace_injective.ne (D.edge_ne y)
  · simp [closeEdge_zero]
  · simp [closeEdge_one]
  · simp [closeEdge_three, Fin.ext_iff, Fin.val_ne_of_ne (Q.2.2 i)]

/-- The link code got by closing the ends along a pairing, with a kink at each end. -/
@[reducible]
def closeUp (Q : EndPairing b) : UnorientedDiagram where
  numCrossings := D.numCrossings + b
  numFreeCircles := D.numFreeCircles
  edge := Function.Involutive.toPerm _ (D.closeEdge_closeEdge Q)
  edge_edge := D.closeEdge_closeEdge Q
  edge_ne := D.closeEdge_ne Q

variable {D}

/-- A pairing of the places at the crossings that leaves the ends where they are. -/
structure IsPartner (h : (Fin D.numCrossings × Fin 4) ⊕ Fin b →
    (Fin D.numCrossings × Fin 4) ⊕ Fin b) : Prop where
  inl : ∀ y, ∃ z, h (.inl y) = .inl z ∧ z ≠ y
  inr : ∀ i, h (.inr i) = .inr i
  involutive : Function.Involutive h

theorem isPartner_smoothPartner (B : Finset (Fin D.numCrossings)) :
    D.IsPartner (D.smoothPartner B) where
  inl := fun y => ⟨_, rfl, fun e => by
    obtain ⟨c, s⟩ := y
    revert e
    simp only [Prod.mk.injEq, true_and]
    split_ifs <;> (clear * -; revert s; decide)⟩
  inr _ := rfl
  involutive := by
    rintro (⟨c, s⟩ | i)
    · simp only [smoothPartner]
      refine congrArg Sum.inl (Prod.ext rfl ?_)
      dsimp only
      split_ifs <;> (clear * -; revert s; decide)
    · rfl

theorem isPartner_opposite (D : UnorientedVirtualTangleDiagram b) : D.IsPartner D.opposite where
  inl := fun y => ⟨_, rfl, fun e => by
    obtain ⟨c, s⟩ := y
    revert e
    simp only [Prod.mk.injEq, true_and]
    clear * -; revert s; decide⟩
  inr _ := rfl
  involutive := by
    rintro (⟨c, s⟩ | i)
    · have key : ∀ r : Fin 4, r + 2 + 2 = r := by decide
      exact congrArg Sum.inl (Prod.ext rfl (key s))
    · rfl

theorem passThrough_involutive (S : Finset (Fin D.numCrossings)) :
    Function.Involutive (D.passThrough S) := by
  rintro (⟨c, s⟩ | i)
  · by_cases hc : c ∈ S
    · simp [passThrough, opposite, hc, add_assoc]
    · simp [passThrough, hc]
  · rfl

theorem generatedSetoid_passThrough_le (S : Finset (Fin D.numCrossings)) :
    generatedSetoid D.edge (D.passThrough S) ≤ generatedSetoid D.edge D.opposite := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact .rel _ _ (Or.inl rfl)
  · obtain ⟨c, s⟩ | i := x
    · by_cases hc : c ∈ S
      · exact .rel _ _ (Or.inr (by simp [passThrough, hc]))
      · simp [passThrough, hc]
    · simp [passThrough]

/-- The crossings paired by `h` and the ends by `Q`. -/
def pairPartner (h : (Fin D.numCrossings × Fin 4) ⊕ Fin b →
    (Fin D.numCrossings × Fin 4) ⊕ Fin b) (Q : EndPairing b) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
  Sum.elim (fun y => h (.inl y)) fun i => .inr (Q.1 i)

/-- The circles under `h` that meet no end. -/
noncomputable def numClosed (h : (Fin D.numCrossings × Fin 4) ⊕ Fin b →
    (Fin D.numCrossings × Fin 4) ⊕ Fin b) : ℕ :=
  Nat.card {q : Quotient (generatedSetoid D.edge h) // ∀ i, q ≠ Quotient.mk _ (.inr i)}

namespace IsPartner

variable {h : (Fin D.numCrossings × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b}

theorem pairPartner_involutive (hh : D.IsPartner h) (Q : EndPairing b) :
    Function.Involutive (D.pairPartner h Q) := by
  rintro (y | i)
  · obtain ⟨z, hz, -⟩ := hh.inl y
    show Sum.elim _ _ (h (.inl y)) = _
    rw [hz]
    exact (congrArg h hz).symm.trans (hh.involutive _)
  · exact congrArg Sum.inr (Q.2.1 i)

theorem pairPartner_ne (hh : D.IsPartner h) (Q : EndPairing b)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) : D.pairPartner h Q x ≠ x := by
  obtain y | i := x
  · obtain ⟨z, hz, hne⟩ := hh.inl y
    simpa [pairPartner, hz] using hne
  · simpa [pairPartner] using Q.2.2 i

theorem isStopAt (hh : D.IsPartner h) (Q : EndPairing b) :
    IsStopAt (D.pairPartner h Q) h (Sum.inr : Fin b → _) where
  kept := hh.inr
  other := by
    rintro (y | i) hx
    exacts [rfl, absurd ⟨i, rfl⟩ hx]
  map_kept i := ⟨Q.1 i, rfl⟩

theorem existsUnique_end (hh : D.IsPartner h) (Q : EndPairing b) (i : Fin b) :
    ∃! j, j ≠ i ∧ generatedSetoid D.edge h (.inr i) (.inr j) :=
  (hh.isStopAt Q).existsUnique_exit Sum.inr_injective D.edge_edge D.edge_ne
    (hh.pairPartner_involutive Q) (hh.pairPartner_ne Q) i

/-- The pairing of the ends by the paths under `h`; `Q` only shows that there is one. -/
noncomputable def endPairing (hh : D.IsPartner h) (Q : EndPairing b) : EndPairing b :=
  ⟨fun i => (hh.existsUnique_end Q i).choose, fun i => by
    refine ((hh.existsUnique_end Q _).choose_spec.2 i ?_).symm
    obtain ⟨hne, hrel⟩ := (hh.existsUnique_end Q i).choose_spec.1
    exact ⟨hne.symm, .symm _ _ hrel⟩, fun i => (hh.existsUnique_end Q i).choose_spec.1.1⟩

theorem rel_endPairing (hh : D.IsPartner h) (Q : EndPairing b) (i : Fin b) :
    generatedSetoid D.edge h (.inr i) (.inr ((hh.endPairing Q).1 i)) :=
  (hh.existsUnique_end Q i).choose_spec.1.2

theorem endPairing_eq (hh : D.IsPartner h) (Q : EndPairing b) {P : EndPairing b}
    (hP : ∀ i, generatedSetoid D.edge h (.inr i) (.inr (P.1 i))) : hh.endPairing Q = P :=
  Subtype.ext (funext fun i => ((hh.existsUnique_end Q i).choose_spec.2 _ ⟨P.2.2 i, hP i⟩).symm)

/-- With the ends paired by `Q`: the circles that meet no end and those of the two pairings. -/
theorem card_pairPartner (hh : D.IsPartner h) (Q : EndPairing b) :
    Nat.card (Quotient (generatedSetoid D.edge (D.pairPartner h Q))) =
      EndPairing.loops (hh.endPairing Q) Q + D.numClosed h :=
  (hh.isStopAt Q).card_quotient_eq Sum.inr_injective D.edge_edge D.edge_ne
    (hh.pairPartner_involutive Q) (hh.pairPartner_ne Q) (hh.rel_endPairing Q)
    (hh.endPairing Q).2.2 fun _ => rfl

/-- The circles of the closed-up code under a pairing of slots that is `h` on the old crossings and
at each new one either cuts off the monogon or runs through it. -/
theorem card_closeUp (hh : D.IsPartner h) (Q : EndPairing b)
    {g : Fin (D.numCrossings + b) × Fin 4 → Fin (D.numCrossings + b) × Fin 4} {A : Finset (Fin b)}
    {π : Fin b → Fin 4 → Fin 4} (hold : ∀ y, g (D.closePlace (.inl y)) = D.closePlace (h (.inl y)))
    (hnew : ∀ i r, g (Fin.natAdd _ i, r) = (Fin.natAdd _ i, π i r))
    (hπ : ∀ i, i ∈ A ∧ π i = ![1, 0, 3, 2] ∨
      i ∉ A ∧ (π i = ![3, 2, 1, 0] ∨ π i = fun r => r + 2)) :
    Nat.card (Quotient (generatedSetoid (D.closeEdge Q) g)) =
      Nat.card (Quotient (generatedSetoid D.edge (D.pairPartner h Q))) + A.card := by
  set R := generatedSetoid D.edge (D.pairPartner h Q) with hR
  set R' := generatedSetoid (D.closeEdge Q) g with hR'
  have e01 : ∀ i : Fin b, R' (Fin.natAdd _ i, 0) (Fin.natAdd _ i, 1) := fun i =>
    .rel _ _ (Or.inl (D.closeEdge_zero Q i))
  have gstep : ∀ i r r', π i r = r' → R' (Fin.natAdd _ i, r) (Fin.natAdd _ i, r') :=
    fun i r r' h => .rel _ _ (Or.inr ((hnew i r).trans (by rw [h])))
  -- each free slot of a new crossing lies on the circle of its end
  have e23 : ∀ i : Fin b, R' (Fin.natAdd _ i, 2) (Fin.natAdd _ i, 3) := fun i => by
    rcases hπ i with ⟨-, hi⟩ | ⟨-, hi | hi⟩
    · exact gstep i 2 3 (by rw [hi]; rfl)
    · exact .trans _ _ _ (gstep i 2 1 (by rw [hi]; rfl))
        (.trans _ _ _ (.symm _ _ (e01 i)) (gstep i 0 3 (by rw [hi]; rfl)))
    · exact .trans _ _ _ (gstep i 2 0 (by rw [hi]; rfl))
        (.trans _ _ _ (e01 i) (gstep i 1 3 (by rw [hi]; rfl)))
  have e20 : ∀ i ∉ A, R' (Fin.natAdd _ i, 2) (Fin.natAdd _ i, 0) := fun i hi' => by
    rcases hπ i with ⟨hi, -⟩ | ⟨-, hi | hi⟩
    · exact absurd hi hi'
    · exact .trans _ _ _ (gstep i 2 1 (by rw [hi]; rfl)) (.symm _ _ (e01 i))
    · exact gstep i 2 0 (by rw [hi]; rfl)
  let F : Fin (D.numCrossings + b) × Fin 4 → Quotient R ⊕ A := fun x =>
    Fin.addCases (fun c => Sum.inl (Quotient.mk R (.inl (c, x.2))))
      (fun i => if hi : i ∈ A ∧ (x.2 = 0 ∨ x.2 = 1) then Sum.inr ⟨i, hi.1⟩
        else Sum.inl (Quotient.mk R (.inr i))) x.1
  have F_place : ∀ y, F (D.closePlace y) = Sum.inl (Quotient.mk R y) := by
    rintro (⟨c, s⟩ | i) <;> simp [F, closePlace]
  have F_step : ∀ x y, R' x y → F x = F y := by
    intro x y hxy
    induction hxy with
    | rel x y r =>
      rcases r with rfl | rfl
      · rcases D.exists_closePlace_or x with ⟨z, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [closeEdge_closePlace, F_place, F_place]
          exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inl rfl)))
        · simp [F, closeEdge_zero]
        · simp [F, closeEdge_one]
        · simp only [F, closeEdge_three, Fin.addCases_right]
          rw [dif_neg (by simp), dif_neg (by simp)]
          exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inr rfl)))
      · obtain ⟨k, s⟩ := x
        induction k using Fin.addCases with
        | left c =>
          obtain ⟨z, hz, -⟩ := hh.inl (c, s)
          rw [show (Fin.castAdd b c, s) = D.closePlace (.inl (c, s)) from rfl, hold, F_place,
            F_place]
          exact congrArg Sum.inl (Quotient.sound (.rel _ _ (Or.inr rfl)))
        | right i =>
          rw [hnew]
          simp only [F, Fin.addCases_right]
          rcases hπ i with ⟨hiA, hi⟩ | ⟨hiA, -⟩
          · have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by clear * -; revert s; decide
            rcases hs with rfl | rfl | rfl | rfl <;> simp [hiA, hi]
          · simp [hiA]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have back : ∀ x y, R x y → R' (D.closePlace x) (D.closePlace y) := by
    intro x y hxy
    refine generatedSetoid_map D.closePlace (fun z => ?_) (fun z => ?_) hxy
    · exact .rel _ _ (Or.inl (D.closeEdge_closePlace Q z))
    · obtain z | i := z
      · exact .rel _ _ (Or.inr (hold z))
      · exact .trans _ _ _ (e23 i) (.trans _ _ _ (.rel _ _ (Or.inl (D.closeEdge_three Q i)))
          (.symm _ _ (e23 (Q.1 i))))
  let e : Quotient R' ≃ Quotient R ⊕ A :=
    { toFun := Quotient.lift F F_step
      invFun := Sum.elim (Quotient.map' D.closePlace back)
        fun i => Quotient.mk R' (Fin.natAdd _ i.1, 0)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with | _ x => ?_
        show Sum.elim _ _ (F x) = _
        rcases D.exists_closePlace_or x with ⟨z, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [F_place]; rfl
        · by_cases hi : i ∈ A <;> simp only [F, Fin.addCases_right, hi, true_and, false_and,
            true_or, dite_true, dite_false, Sum.elim_inl, Sum.elim_inr]
          exact Quotient.sound (e20 i hi)
        · by_cases hi : i ∈ A <;> simp only [F, Fin.addCases_right, hi, true_and, false_and,
            or_true, dite_true, dite_false, Sum.elim_inl, Sum.elim_inr]
          · exact Quotient.sound (e01 i)
          · exact Quotient.sound (.trans _ _ _ (e20 i hi) (e01 i))
        · simp only [F, Fin.addCases_right]
          rw [dif_neg (by simp)]
          exact Quotient.sound (e23 i)
      right_inv := by
        rintro (q | ⟨i, hi⟩)
        · induction q using Quotient.inductionOn with | _ y => ?_
          exact F_place y
        · show F _ = _
          simp [F, hi] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_finsetCard]

/-- The end pairing of an erased code is that of the code. -/
theorem endPairing_eq_of_map (hh : D.IsPartner h) (Q : EndPairing b)
    {D' : UnorientedVirtualTangleDiagram b}
    {h' : (Fin D'.numCrossings × Fin 4) ⊕ Fin b → (Fin D'.numCrossings × Fin 4) ⊕ Fin b}
    (hh' : D'.IsPartner h')
    (φ : (Fin D'.numCrossings × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b)
    (hφ : ∀ i, φ (.inr i) = .inr i)
    (hedge : ∀ x, generatedSetoid D.edge h (φ x) (φ (D'.edge x)))
    (hstep : ∀ x, generatedSetoid D.edge h (φ x) (φ (h' x))) :
    hh.endPairing Q = hh'.endPairing Q :=
  hh.endPairing_eq Q fun i => by
    simpa [hφ] using generatedSetoid_map φ hedge hstep (hh'.rel_endPairing Q i)

end IsPartner

/-- The components are the classes of straight passage with each end paired to the other end
of its component. -/
theorem numComponents_eq_card_pairPartner (P : EndPairing b)
    (hP : ∀ i, generatedSetoid D.edge D.opposite (.inr i) (.inr (P.1 i))) :
    D.numComponents = Nat.card (Quotient (generatedSetoid D.edge (D.pairPartner D.opposite P))) +
      D.numFreeCircles := by
  have h : generatedSetoid D.edge D.opposite =
      generatedSetoid D.edge (D.pairPartner D.opposite P) := by
    refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_) <;>
      rintro (y | i) z (rfl | rfl)
    all_goals first
      | exact .rel _ _ (Or.inl rfl)
      | exact .rel _ _ (Or.inr rfl)
      | exact hP i
      | exact .refl _
  rw [numComponents,
    numClassesUnder_eq_card_quotient D.edge.injective D.isPartner_opposite.involutive.injective, h]

section Moves

variable {Q : EndPairing b}

theorem IsKink.closeUp {c : Fin D.numCrossings} {s : Fin 4} (h : D.IsKink c s) :
    (D.closeUp Q).IsKink (Fin.castAdd b c) s :=
  (D.closeEdge_closePlace Q (.inl (c, s))).trans (congrArg D.closePlace h)

theorem IsBigon.closeUp {c d : Fin D.numCrossings} {s t : Fin 4} (h : D.IsBigon c d s t) :
    (D.closeUp Q).IsBigon (Fin.castAdd b c) (Fin.castAdd b d) s t :=
  ⟨fun e => h.1 (Fin.castAdd_injective _ _ e),
    (D.closeEdge_closePlace Q (.inl (c, s))).trans (congrArg D.closePlace h.2.1),
    (D.closeEdge_closePlace Q (.inl (c, s + 3))).trans (congrArg D.closePlace h.2.2.1), h.2.2.2⟩

/-- Closing up turns the erasure of crossings of a tangle code into one of a link code. -/
theorem IsErasure.closeUp {D' : UnorientedVirtualTangleDiagram b} {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D' e) (Q : EndPairing b) :
    (D.closeUp Q).IsErasure (S.map (Fin.castAddEmb b)) (D'.closeUp Q)
      (Fin.addCases (fun c => Fin.castAdd b (e c)) (Fin.natAdd D.numCrossings)) := by
  obtain ⟨hinj, hrange, hpath, hcomp⟩ := h
  set e' := Fin.addCases (motive := fun _ => Fin (D.numCrossings + b))
    (fun c => Fin.castAdd b (e c)) (Fin.natAdd D.numCrossings) with he'
  have hi := D.passThrough_involutive S
  have hrel := fun x => (mem_closureUnder_iff D.edge.injective hi.injective).1 (hpath x)
  have hopp := D.generatedSetoid_passThrough_le S
  have hplace : ∀ x, Prod.map e' id (D'.closePlace x) =
      D.closePlace (Sum.map (Prod.map e id) id x) := by
    rintro (⟨c, s⟩ | i) <;> simp [closePlace, he']
  have hmem : ∀ c, Fin.castAdd b c ∈ S.map (Fin.castAddEmb b) ↔ c ∈ S := fun c =>
    Finset.mem_map' (Fin.castAddEmb b)
  have hmem' : ∀ i, Fin.natAdd D.numCrossings i ∉ S.map (Fin.castAddEmb b) := fun i hm => by
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hm
    have := congrArg Fin.val hc
    simp at this
    omega
  have hpass : ∀ x, (D.closeUp Q).passThrough (S.map (Fin.castAddEmb b)) (D.closePlace x) =
      D.closePlace (D.passThrough S x) := by
    rintro (⟨c, s⟩ | i)
    · by_cases hc : c ∈ S
      · simp [UnorientedDiagram.passThrough, UnorientedDiagram.opposite, passThrough, opposite,
          closePlace, hc, hmem]
      · simp [UnorientedDiagram.passThrough, passThrough, closePlace, hc, hmem]
    · simp [UnorientedDiagram.passThrough, passThrough, closePlace, hmem']
  have comp : ∀ E : UnorientedVirtualTangleDiagram b, (E.closeUp Q).numComponents =
        EndPairing.loops ((E.isPartner_opposite).endPairing Q) Q + E.numClosed E.opposite +
          E.numFreeCircles ∧
      E.numComponents = EndPairing.loops ((E.isPartner_opposite).endPairing Q)
        ((E.isPartner_opposite).endPairing Q) + E.numClosed E.opposite + E.numFreeCircles := by
    intro E
    have hE := E.isPartner_opposite
    constructor
    · rw [UnorientedDiagram.numComponents_eq_card_quotient, ← hE.card_pairPartner Q]
      refine congrArg (· + E.numFreeCircles) ?_
      refine (hE.card_closeUp Q (g := (E.closeUp Q).opposite) (A := ∅) (π := fun _ r => r + 2)
        (fun y => rfl) (fun i r => rfl) fun i => Or.inr ⟨by simp, Or.inr rfl⟩).trans ?_
      simp
    · set P := hE.endPairing Q
      have hP : hE.endPairing P = P := hE.endPairing_eq P (hE.rel_endPairing Q)
      have hcard := hE.card_pairPartner P
      rw [hP] at hcard
      rw [← hcard]
      exact E.numComponents_eq_card_pairPartner P (hE.rel_endPairing Q)
  refine ⟨?_, fun k => ?_, fun x => ?_, ?_⟩
  · intro k l hkl
    induction k using Fin.addCases <;> induction l using Fin.addCases <;>
      simp [he', Fin.ext_iff] at hkl ⊢
    all_goals first
      | omega
      | exact congrArg Fin.val (hinj (Fin.ext hkl))
  · induction k using Fin.addCases with
    | left c =>
      rw [show (Fin.castAdd b c ∉ S.map (Fin.castAddEmb b)) ↔ c ∉ S by simp, ← hrange]
      refine ⟨fun ⟨l, hl⟩ => ?_, fun ⟨l, hl⟩ => ⟨Fin.castAdd b l, by simp [he', hl]⟩⟩
      induction l using Fin.addCases with
      | left l => exact ⟨l, Fin.castAdd_injective D.numCrossings b (by simpa [he'] using hl)⟩
      | right l =>
        simp [he', Fin.ext_iff] at hl
        omega
    | right i =>
      refine ⟨fun _ hm => ?_, fun _ => ⟨Fin.natAdd _ i, by simp [he']⟩⟩
      simp [Fin.ext_iff] at hm
      obtain ⟨c, -, hc⟩ := hm
      omega
  · refine ((UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_)
    rcases D'.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
    · show UnorientedDiagram.throughSetoid (D.closeUp Q) (S.map (Fin.castAddEmb b))
        (Prod.map e' id (D'.closePlace y)) (Prod.map e' id (D'.closeEdge Q _))
      rw [closeEdge_closePlace, hplace, hplace]
      exact generatedSetoid_map D.closePlace
        (fun z => .rel _ _ (Or.inl (D.closeEdge_closePlace Q z)))
        (fun z => .rel _ _ (Or.inr (hpass z))) (hrel y)
    · refine .rel _ _ (Or.inl ?_)
      show D.closeEdge Q _ = Prod.map e' id (D'.closeEdge Q _)
      simp [he', closeEdge_zero]
    · refine .rel _ _ (Or.inl ?_)
      show D.closeEdge Q _ = Prod.map e' id (D'.closeEdge Q _)
      simp [he', closeEdge_one]
    · refine .rel _ _ (Or.inl ?_)
      show D.closeEdge Q _ = Prod.map e' id (D'.closeEdge Q _)
      simp [he', closeEdge_three]
  · have heq : D.isPartner_opposite.endPairing Q = D'.isPartner_opposite.endPairing Q := by
      refine D.isPartner_opposite.endPairing_eq_of_map Q D'.isPartner_opposite
        (Sum.map (Prod.map e id) id) (fun _ => rfl) (fun x => hopp (hrel x)) ?_
      rintro (⟨c, s⟩ | i)
      · exact .rel _ _ (Or.inr rfl)
      · exact .refl _
    obtain ⟨h₁, h₂⟩ := comp D
    obtain ⟨h₁', h₂'⟩ := comp D'
    rw [h₁, h₁', heq]
    rw [h₂, h₂', heq] at hcomp
    omega

theorem triangleSlide_closePlace (Q : EndPairing b) (a d c : Fin D.numCrossings) (s t u : Fin 4)
    (z : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    (D.closeUp Q).triangleSlide (Fin.castAdd b a) (Fin.castAdd b d) (Fin.castAdd b c) s t u
      (D.closePlace z) = D.closePlace (D.triangleSlide a d c s t u z) := by
  have key : ∀ k r k' r' z, Equiv.swap ((Fin.castAdd b k, r) :
      Fin (D.numCrossings + b) × Fin 4) (Fin.castAdd b k', r') (D.closePlace z) =
        D.closePlace (Equiv.swap (.inl (k, r)) (.inl (k', r')) z) :=
    fun k r k' r' z => D.closePlace_injective.swap_apply (.inl (k, r)) (.inl (k', r')) z
  simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply]
  rw [key, key, key, key, key, key]
  rcases z with y | i
  · simp only [Sum.inl_injective.swap_apply, triangleSlide, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Perm.mul_apply]
  · have hne : ∀ x : Fin D.numCrossings × Fin 4,
        (Sum.inr i : (Fin D.numCrossings × Fin 4) ⊕ Fin b) ≠ .inl x := fun x => Sum.inr_ne_inl
    simp only [Equiv.swap_apply_of_ne_of_ne (hne _) (hne _), triangleSlide, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply]

theorem triangleSlide_natAdd (Q : EndPairing b) (a d c : Fin D.numCrossings) (s t u : Fin 4)
    (i : Fin b) (r : Fin 4) :
    (D.closeUp Q).triangleSlide (Fin.castAdd b a) (Fin.castAdd b d) (Fin.castAdd b c) s t u
      (Fin.natAdd D.numCrossings i, r) = (Fin.natAdd D.numCrossings i, r) := by
  have key : ∀ k q k' q', Equiv.swap ((Fin.castAdd b k, q) : Fin (D.numCrossings + b) × Fin 4)
      (Fin.castAdd b k', q') (Fin.natAdd D.numCrossings i, r) =
        (Fin.natAdd D.numCrossings i, r) := by
    intro k q k' q'
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      exact fun h => by
        have := congrArg (fun p => (p.1 : ℕ)) h
        simp at this
        omega
  simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply]
  rw [key, key, key, key, key, key]

/-- Closing up turns a triangle slide of tangle codes into one of link codes. -/
theorem closeUp_isReidemeisterThree {D' : UnorientedVirtualTangleDiagram b} {a d c : Fin D.numCrossings}
    {s t u : Fin 4} {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (hfree : D'.numFreeCircles = D.numFreeCircles) (hT : D.IsTriangle a d c s t u)
    (he : ∀ x, Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u (D.edge x)) =
      D'.edge (Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u x))) (Q : EndPairing b) :
    (D.closeUp Q).IsReidemeisterThree (D'.closeUp Q) := by
  obtain ⟨h₁, h₂, h₃, k₁, k₂, k₃, hs, ht⟩ := hT
  let E : Fin (D.numCrossings + b) ≃ Fin (D'.numCrossings + b) :=
    finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  have hE : ∀ x, Prod.map E id (D.closePlace x) =
      D'.closePlace (Sum.map (Prod.map e id) id x) := by
    rintro (⟨k, r⟩ | i) <;> simp [E, closePlace]
  refine ⟨hfree, Fin.castAdd b a, Fin.castAdd b d, Fin.castAdd b c, s, t, u, E,
    ⟨(Fin.castAdd_injective _ _).ne h₁, (Fin.castAdd_injective _ _).ne h₂,
      (Fin.castAdd_injective _ _).ne h₃,
      (D.closeEdge_closePlace Q (.inl (a, s))).trans (congrArg D.closePlace k₁),
      (D.closeEdge_closePlace Q (.inl (d, t + 1))).trans (congrArg D.closePlace k₂),
      (D.closeEdge_closePlace Q (.inl (c, u + 1))).trans (congrArg D.closePlace k₃), hs, ht⟩,
    fun x => ?_⟩
  have hslide := triangleSlide_closePlace (D := D) Q a d c s t u
  have hfix := triangleSlide_natAdd (D := D) Q a d c s t u
  rw [show (D.closeUp Q).edge x = D.closeEdge Q x from rfl]
  refine Eq.trans ?_ (show D'.closeEdge Q _ = (D'.closeUp Q).edge _ from rfl)
  rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
  · rw [closeEdge_closePlace, hslide, hslide, hE, hE, he, closeEdge_closePlace]
  · simp [closeEdge_zero, hfix, E]
  · simp [closeEdge_one, hfix, E]
  · simp [closeEdge_three, hfix, E]

/-- Isomorphic tangle codes close up to isomorphic link codes. -/
theorem IsIso.closeUp {D' : UnorientedVirtualTangleDiagram b} (h : D.IsIso D') (Q : EndPairing b) :
    (D.closeUp Q).IsIso (D'.closeUp Q) := by
  obtain ⟨hfree, e, r, he⟩ := isIso_iff.1 h
  let E : Fin (D.numCrossings + b) ≃ Fin (D'.numCrossings + b) :=
    finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  let r' : Fin (D.numCrossings + b) → Bool := Fin.addCases r fun _ => false
  refine UnorientedDiagram.isIso_iff.2 ⟨hfree, E, r', fun x => ?_⟩
  have hE : ∀ z, UnorientedDiagram.slotEquiv (D := D.closeUp Q) (D' := D'.closeUp Q) E r'
      (D.closePlace z) = D'.closePlace (placeEquiv e r z) := by
    rintro (⟨c, s⟩ | i) <;>
      simp [UnorientedDiagram.slotEquiv, placeEquiv, closePlace, E, r']
  rw [show (D.closeUp Q).edge x = D.closeEdge Q x from rfl]
  refine Eq.trans ?_ (show D'.closeEdge Q _ = (D'.closeUp Q).edge _ from rfl)
  rcases D.exists_closePlace_or x with ⟨y, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
  · rw [closeEdge_closePlace, hE, hE, he, closeEdge_closePlace]
  · simp [UnorientedDiagram.slotEquiv, E, r', closeEdge_zero]
  · simp [UnorientedDiagram.slotEquiv, E, r', closeEdge_one]
  · simp [UnorientedDiagram.slotEquiv, E, r', closeEdge_three]

end Moves

end UnorientedVirtualTangleDiagram

end Canon
