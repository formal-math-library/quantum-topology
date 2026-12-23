import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.MixedStates

/-!
# Alternating diagrams

In an alternating diagram the circles of the two extreme states are the faces. A planar reduced
alternating diagram is therefore adequate, and its extreme states have together `n + 2k` circles.
-/

open Finset Function

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- The faces of an alternating diagram are the circles of its two extreme states. -/
theorem IsAlternating.numFaces_eq (h : D.IsAlternating) :
    D.numFaces = (D.numMixedPieces fun _ => some false) + D.numMixedPieces fun _ => some true := by
  classical
  let f : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x => D.turn (D.edge x)
  have hf : f.Injective := D.turn_injective.comp D.edge_injective
  rw [numFaces, numClassesUnder_eq_card_quotient hf injective_id, numMixedPieces, numMixedPieces,
    ← Nat.card_sum]
  set F := generatedSetoid f id
  set RA := D.mixedSetoid fun _ => some false
  set RB := D.mixedSetoid fun _ => some true
  let p : Fin D.numCrossings × Fin 4 → Prop := fun x => (x.2 : ℕ) % 2 = 0
  have hE : ∀ x, p (D.edge x) ↔ ¬ p x := fun x => by
    have := h x
    simp only [p]
    omega
  have hturn : ∀ x, p (f x) ↔ p x := fun x => by
    have h' : p (D.turn (D.edge x)) ↔ ¬ p (D.edge x) := by
      obtain ⟨c, s⟩ := D.edge x
      show ((s + 1 : Fin 4) : ℕ) % 2 = 0 ↔ ¬ (s : ℕ) % 2 = 0
      revert s; decide
    simp only [f, h', hE, not_not]
  let stepA := D.mixedStep fun _ => some false
  let stepB := D.mixedStep fun _ => some true
  have slot : ∀ s : Fin 4,
      (((![1, 0, 3, 2] s : Fin 4) : ℕ) % 2 = 0 ↔ ¬ (s : ℕ) % 2 = 0) ∧
      (((![3, 2, 1, 0] s : Fin 4) : ℕ) % 2 = 0 ↔ ¬ (s : ℕ) % 2 = 0) ∧
      ((s : ℕ) % 2 = 0 → ![1, 0, 3, 2] s = s + 1 ∧ ![3, 2, 1, 0] s + 1 = s) ∧
      (¬ (s : ℕ) % 2 = 0 → ![3, 2, 1, 0] s = s + 1 ∧ ![1, 0, 3, 2] s + 1 = s) := by decide
  have hpA : ∀ x, p (stepA x) ↔ ¬ p x := fun x => (slot x.2).1
  have hpB : ∀ x, p (stepB x) ↔ ¬ p x := fun x => (slot x.2).2.1
  have even_A : ∀ x, p x → stepA x = D.turn x := fun x hx =>
    congrArg (Prod.mk x.1) ((slot x.2).2.2.1 hx).1
  have even_B : ∀ x, p x → D.turn (stepB x) = x := fun x hx =>
    congrArg (Prod.mk x.1) ((slot x.2).2.2.1 hx).2
  have odd_B : ∀ x, ¬ p x → stepB x = D.turn x := fun x hx =>
    congrArg (Prod.mk x.1) ((slot x.2).2.2.2 hx).1
  have odd_A : ∀ x, ¬ p x → D.turn (stepA x) = x := fun x hx =>
    congrArg (Prod.mk x.1) ((slot x.2).2.2.2 hx).2
  let even : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun x => if p x then x else D.edge x
  let odd : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun x => if p x then D.edge x else x
  -- the face of an even slot follows a `B`-circle, that of an odd slot an `A`-circle
  let toSum : Quotient F → Quotient RA ⊕ Quotient RB := Quotient.lift
      (fun x => if p x then Sum.inr (Quotient.mk RB x) else Sum.inl (Quotient.mk RA x))
      fun x y hxy => by
    induction hxy with
    | rel x y hr =>
      rcases hr with rfl | rfl
      · by_cases hx : p x
        · simp only [hturn, hx, if_true]
          refine congrArg Sum.inr (Quotient.sound (.trans _ (D.edge x) _ (mixedSetoid_edge _) ?_))
          show RB (D.edge x) (D.turn (D.edge x))
          rw [← odd_B _ ((hE x).not.2 (not_not.2 hx))]
          exact mixedSetoid_step _
        · simp only [hturn, hx, if_false]
          refine congrArg Sum.inl (Quotient.sound (.trans _ (D.edge x) _ (mixedSetoid_edge _) ?_))
          show RA (D.edge x) (D.turn (D.edge x))
          rw [← even_A _ ((hE x).2 hx)]
          exact mixedSetoid_step _
      · rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  let ofA : Quotient RA → Quotient F := Quotient.lift (fun x => Quotient.mk F (odd x)) fun x y hxy => by
    induction hxy with
    | rel x y hr =>
      rcases hr with rfl | rfl
      · by_cases hx : p x
        · simp [odd, hE, hx]
        · simp [odd, hE, hx, D.edge_edge]
      · show Quotient.mk F (odd x) = Quotient.mk F (odd (stepA x))
        by_cases hx : p x
        · simp only [odd, hpA, hx, not_true_eq_false, if_true, if_false]
          refine Quotient.sound (.rel _ _ (Or.inl ?_))
          simp only [f, D.edge_edge, even_A x hx]
        · simp only [odd, hpA, hx, not_false_eq_true, if_true, if_false]
          refine Quotient.sound (.symm _ _ (.rel _ _ (Or.inl ?_)))
          simp only [f, D.edge_edge, odd_A x hx]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  let ofB : Quotient RB → Quotient F := Quotient.lift (fun x => Quotient.mk F (even x)) fun x y hxy => by
    induction hxy with
    | rel x y hr =>
      rcases hr with rfl | rfl
      · by_cases hx : p x
        · simp [even, hE, hx, D.edge_edge]
        · simp [even, hE, hx]
      · show Quotient.mk F (even x) = Quotient.mk F (even (stepB x))
        by_cases hx : p x
        · simp only [even, hpB, hx, not_true_eq_false, if_true, if_false]
          refine Quotient.sound (.symm _ _ (.rel _ _ (Or.inl ?_)))
          simp only [f, D.edge_edge, even_B x hx]
        · simp only [even, hpB, hx, not_false_eq_true, if_true, if_false]
          refine Quotient.sound (.rel _ _ (Or.inl ?_))
          simp only [f, D.edge_edge, odd_B x hx]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  refine Nat.card_congr ⟨toSum, Sum.elim ofA ofB, fun q => ?_, ?_⟩
  · induction q using Quotient.inductionOn with | _ x => ?_
    by_cases hx : p x <;> simp [toSum, ofA, ofB, odd, even, hx]
  · rintro (q | q) <;> induction q using Quotient.inductionOn with | _ x => ?_
    · by_cases hx : p x
      · simp only [Sum.elim_inl, ofA, toSum, Quotient.lift_mk, odd, hx, if_true, hE, not_true_eq_false,
          if_false]
        exact congrArg Sum.inl (Quotient.sound (.symm _ _ (mixedSetoid_edge x)))
      · simp [ofA, toSum, odd, hx]
    · by_cases hx : p x
      · simp [ofB, toSum, even, hx]
      · simp only [Sum.elim_inr, ofB, toSum, Quotient.lift_mk, even, hx, if_false, hE,
          not_false_eq_true, if_true]
        exact congrArg Sum.inr (Quotient.sound (.symm _ _ (mixedSetoid_edge x)))

/-- The extreme states of a planar alternating diagram with `n` crossings in `k` pieces have
together `n + 2k` circles. -/
theorem IsAlternating.stateCircles_add_eq (h : D.IsAlternating) (hp : D.IsPlanar) :
    D.stateCircles ∅ + D.stateCircles univ = D.numCrossings + 2 * D.numPieces := by
  have hp' : D.numFaces = D.numCrossings + 2 * numClassesUnder D.edge D.turn := hp
  rw [numClassesUnder_turn_eq, h.numFaces_eq] at hp'
  rw [stateCircles_eq_numMixedPieces, stateCircles_eq_numMixedPieces, numPieces_eq]
  simp at hp' ⊢
  omega

/-- No smoothing of one crossing cuts a reduced diagram. -/
theorem IsReduced.numMixedPieces_update (h : D.IsReduced) (c : Fin D.numCrossings) (b : Bool) :
    D.numMixedPieces (update (fun _ => none) c (some b)) = D.numMixedPieces fun _ => none := by
  refine le_antisymm ?_ ?_
  · have hc : ¬ numClassesUnder D.edge D.turn < numClassesUnder D.edge (D.turnExcept c) := h c
    rw [not_lt, numClassesUnder_turn_eq] at hc
    refine le_trans ?_ hc
    rw [numClassesUnder_eq_card_quotient D.edge_injective, numMixedPieces]
    · refine Setoid.card_quotient_le_of_le_o (Setoid.eqvGen_le ?_)
      rintro x _ (rfl | rfl)
      · exact mixedSetoid_edge x
      · by_cases hx : x.1 = c
        · simp only [turnExcept, hx, if_true]
          exact Setoid.refl' _ x
        · convert mixedSetoid_step x using 1
          simp [turnExcept, hx, mixedStep]
    · intro x y hxy
      by_cases hx : x.1 = c <;> by_cases hy : y.1 = c <;> simp only [turnExcept, hx, hy, if_true,
        if_false] at hxy
      · exact hxy
      · exact absurd (congrArg Prod.fst hxy ▸ hx) hy
      · exact absurd ((congrArg Prod.fst hxy).symm ▸ hy) hx
      · exact D.turn_injective hxy
  · have := numMixedPieces_update_le (D := D) (update (fun _ => none) c (some b)) c
    rwa [update_idem, show update (fun _ => none) c none = fun _ => none from
      update_eq_self c _] at this

theorem not_rel_of_isReduced (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPlanar)
    (c : Fin D.numCrossings) (b : Bool) : ¬ D.mixedSetoid (fun _ => some b) (c, 0) (c, 2) :=
  fun h => (D.stateCircles_add_lt_of_rel c b (hr.numMixedPieces_update c _) h).ne
    (ha.stateCircles_add_eq hp)

/-- A reduced alternating planar diagram is adequate. -/
theorem IsReduced.isAdequate (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPlanar) :
    D.IsAdequate := by
  constructor <;> intro c hc <;>
    rw [mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective] at hc
  · refine not_rel_of_isReduced hr ha hp c false ?_
    convert hc using 2
    funext ⟨d, s⟩
    simp [smoothPartner, mixedStep]
  · refine not_rel_of_isReduced hr ha hp c true ?_
    convert hc using 2
    funext ⟨d, s⟩
    simp [smoothPartner, mixedStep]

/-- A knot diagram is connected. -/
theorem IsKnotDiagram.isConnected (h : D.IsKnotDiagram) : D.IsConnected := by
  have h' : numClassesUnder D.edge D.opposite + D.numFreeCircles = 1 := h
  have hopp : Injective D.opposite := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hxy
    exact Prod.ext h1 (add_right_cancel h2)
  rw [numClassesUnder_eq_card_quotient D.edge_injective hopp] at h'
  show numClassesUnder D.edge D.turn + D.numFreeCircles = 1
  rw [numClassesUnder_eq_card_quotient D.edge_injective D.turn_injective]
  have hle : Nat.card (Quotient (generatedSetoid D.edge D.turn)) ≤
      Nat.card (Quotient (generatedSetoid D.edge D.opposite)) := by
    refine Setoid.card_quotient_le_of_le_o (Setoid.eqvGen_le ?_)
    rintro x _ (rfl | rfl)
    · exact .rel _ _ (Or.inl rfl)
    · refine .trans _ (D.turn x) _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inr ?_))
      simp [opposite, turn, add_assoc]
  rcases Nat.eq_zero_or_pos D.numCrossings with hn | hn
  · have : IsEmpty (Fin D.numCrossings × Fin 4) := by rw [hn]; infer_instance
    simp at h' ⊢
    exact h'
  · have : Nonempty (Quotient (generatedSetoid D.edge D.turn)) := ⟨Quotient.mk _ (⟨0, hn⟩, 0)⟩
    have := Nat.card_pos (α := Quotient (generatedSetoid D.edge D.turn))
    omega

end Canon.UnorientedDiagram
