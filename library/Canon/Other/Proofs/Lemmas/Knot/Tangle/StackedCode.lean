import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StateMatching

/-!
# States of stacked tangle codes

A code from `n` to `k` ends is a stack of a code from `n` to `m` and one from `m` to `k` ends when
it has the crossings of both and each of its edges runs through edges of the two, crossing the
middle line from an end of one to the end of the other above it. A state of the stack then is a
pair of states, its matching is the composite of their matchings, and its circles are theirs, with
those that lie on the middle line and the loops of the two matchings.
-/

namespace Setoid

variable {α β γ : Type*}

/-- The classes are those that avoid the points `f i` and, one for each class of these, those that
contain one. -/
theorem card_quotient_eq_add_comap [Finite α] (r : Setoid α) (f : γ → α) :
    Nat.card (Quotient r) =
      Nat.card {q : Quotient r // ∀ i, q ≠ Quotient.mk r (f i)} +
        Nat.card (Quotient (r.comap f)) := by
  classical
  rw [Nat.card_congr (comapQuotientEquiv f r), ← Nat.card_sum, eq_comm]
  refine Nat.card_congr ((Equiv.sumCongr (Equiv.refl _) (Equiv.setCongr ?_)).trans
    (Equiv.Set.sumCompl {q : Quotient r | ∀ i, q ≠ Quotient.mk r (f i)}))
  ext q
  simp [eq_comm]

end Setoid

namespace Canon

variable {α β : Type*} {f g : α → α} {f' g' : β → β}

/-- The classes of a disjoint union that avoid given points are those of its sides that do. -/
theorem card_avoiding_sumMap [Finite α] [Finite β] {γ γ' : Type*} (a : γ → α) (b : γ' → β) :
    Nat.card {q : Quotient (generatedSetoid (Sum.map f f') (Sum.map g g')) //
        ∀ z, q ≠ Quotient.mk _ (Sum.map a b z)} =
      Nat.card {q : Quotient (generatedSetoid f g) // ∀ z, q ≠ Quotient.mk _ (a z)} +
        Nat.card {q : Quotient (generatedSetoid f' g') // ∀ z, q ≠ Quotient.mk _ (b z)} := by
  refine (Nat.card_congr ((quotientSumMapEquiv.subtypeEquiv fun q => ?_).trans
    (Equiv.subtypeSum (p := Sum.elim (fun q => ∀ z, q ≠ Quotient.mk _ (a z))
      fun q => ∀ z, q ≠ Quotient.mk _ (b z))))).trans Nat.card_sum
  induction q using Quotient.inductionOn with | _ x => ?_
  rcases x with x | x
  · refine ⟨fun h z hz => h (.inl z) (Quotient.sound (generatedSetoid_sumMap_iff.2
      (.inl (Quotient.exact hz)))), fun h y hy => ?_⟩
    rcases y with z | z
    · obtain ⟨hh⟩ | ⟨⟩ := generatedSetoid_sumMap_iff.1 (Quotient.exact hy)
      exact h z (Quotient.sound hh)
    · cases generatedSetoid_sumMap_iff.1 (Quotient.exact hy)
  · refine ⟨fun h z hz => h (.inr z) (Quotient.sound (generatedSetoid_sumMap_iff.2
      (.inr (Quotient.exact hz)))), fun h y hy => ?_⟩
    rcases y with z | z
    · cases generatedSetoid_sumMap_iff.1 (Quotient.exact hy)
    · obtain ⟨⟩ | ⟨hh⟩ := generatedSetoid_sumMap_iff.1 (Quotient.exact hy)
      exact h z (Quotient.sound hh)

namespace UnorientedVirtualTangleDiagram

open Sum PlanarMatching

variable {n m k : ℕ} (D : UnorientedVirtualTangleDiagram (n + m))
  (E : UnorientedVirtualTangleDiagram (m + k))

/-- The places of two codes, one above the other. -/
abbrev StackPlace : Type := D.Place ⊕ E.Place

/-- Across the middle line from each end on it to the other; the outer ends stay put. -/
def endWire (n m k : ℕ) : Fin (n + m) ⊕ Fin (m + k) → Fin (n + m) ⊕ Fin (m + k) :=
  Sum.elim
    (fun i => ((stripBoundaryEquiv n m).symm i).elim (fun _ => inl i)
      fun j => inr (stripBoundaryEquiv m k (inl j)))
    fun i => ((stripBoundaryEquiv m k).symm i).elim
      (fun j => inl (stripBoundaryEquiv n m (inr j))) fun _ => inr i

/-- An end of one of the two codes, as a place. -/
def endPlace : Fin (n + m) ⊕ Fin (m + k) → StackPlace D E :=
  Sum.map inr inr

/-- The wire across the middle line, on places. -/
def stackWire : StackPlace D E → StackPlace D E
  | inl (inr i) => endPlace D E (endWire n m k (inl i))
  | inr (inr i) => endPlace D E (endWire n m k (inr i))
  | x => x

/-- The place of the stack at an outer end or at a crossing of one of the two codes. -/
def stackPlace {G : UnorientedVirtualTangleDiagram (n + k)}
    (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings) :
    G.Place → StackPlace D E :=
  Sum.elim (fun y => (e.symm y.1).map (fun c => inl (c, y.2)) fun c => inl (c, y.2))
    fun i => endPlace D E (((stripBoundaryEquiv n k).symm i).map
      (fun a => stripBoundaryEquiv n m (inl a)) fun l => stripBoundaryEquiv m k (inr l))

/-- The circles through the middle line that meet no crossing. -/
noncomputable def numMiddleCircles : ℕ :=
  Nat.card {q : Quotient (generatedSetoid (Sum.map D.edge E.edge) (stackWire D E)) //
    ∀ x, stackWire D E x = x → q ≠ Quotient.mk _ x}

/-- `G` is `E` stacked on `D`, with the crossings numbered by `e`. -/
structure IsStack (G : UnorientedVirtualTangleDiagram (n + k))
    (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings) : Prop where
  edge : ∀ x, generatedSetoid (Sum.map D.edge E.edge) (stackWire D E) (stackPlace D E e x)
    (stackPlace D E e (G.edge x))
  numFreeCircles : G.numFreeCircles =
    D.numFreeCircles + E.numFreeCircles + numMiddleCircles D E

variable {D E} {G : UnorientedVirtualTangleDiagram (n + k)}
  {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings}

theorem endWire_involutive : Function.Involutive (endWire n m k) := by
  rintro (i | i)
  · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i <;> simp [endWire]
  · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i <;> simp [endWire]

theorem stackWire_endPlace (z : Fin (n + m) ⊕ Fin (m + k)) :
    stackWire D E (endPlace D E z) = endPlace D E (endWire n m k z) := by
  rcases z with i | i <;> rfl

theorem stackWire_involutive : Function.Involutive (stackWire D E) := by
  rintro ((y | i) | (y | i))
  · rfl
  · show stackWire D E (stackWire D E (endPlace D E (inl i))) = endPlace D E (inl i)
    rw [stackWire_endPlace, stackWire_endPlace, endWire_involutive]
  · rfl
  · show stackWire D E (stackWire D E (endPlace D E (inr i))) = endPlace D E (inr i)
    rw [stackWire_endPlace, stackWire_endPlace, endWire_involutive]

theorem endPlace_injective : Function.Injective (endPlace D E) :=
  inr_injective.sumMap inr_injective

theorem stackPlace_injective : Function.Injective (stackPlace D E e) := by
  rintro (⟨c, s⟩ | i) (⟨c', s'⟩ | i')
  · obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨c', rfl⟩ := e.surjective c'
    rcases c with c | c <;> rcases c' with c' | c' <;>
      simp (config := { contextual := true }) [stackPlace]
  · obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨a | a, rfl⟩ := (stripBoundaryEquiv n k).surjective i' <;>
      rcases c with c | c <;> simp [stackPlace, endPlace]
  · obtain ⟨c', rfl⟩ := e.surjective c'
    obtain ⟨a | a, rfl⟩ := (stripBoundaryEquiv n k).surjective i <;>
      rcases c' with c | c <;> simp [stackPlace, endPlace]
  · obtain ⟨a | a, rfl⟩ := (stripBoundaryEquiv n k).surjective i <;>
      obtain ⟨a' | a', rfl⟩ := (stripBoundaryEquiv n k).surjective i' <;>
      simp [stackPlace, endPlace]

theorem stackWire_eq_self_iff (x : StackPlace D E) :
    stackWire D E x = x ↔ x ∈ Set.range (stackPlace D E e) := by
  constructor
  · rcases x with (⟨c, s⟩ | i) | (⟨c, s⟩ | i) <;> intro h
    · exact ⟨inl (e (inl c), s), by simp [stackPlace]⟩
    · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i
      · exact ⟨inr (stripBoundaryEquiv n k (inl a)), by simp [stackPlace, endPlace]⟩
      · simp [stackWire, endWire, endPlace] at h
    · exact ⟨inl (e (inr c), s), by simp [stackPlace]⟩
    · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i
      · simp [stackWire, endWire, endPlace] at h
      · exact ⟨inr (stripBoundaryEquiv n k (inr l)), by simp [stackPlace, endPlace]⟩
  · rintro ⟨⟨c, s⟩ | i, rfl⟩
    · obtain ⟨c | c, rfl⟩ := e.surjective c <;> simp [stackPlace, stackWire]
    · obtain ⟨a | a, rfl⟩ := (stripBoundaryEquiv n k).surjective i <;>
        simp [stackPlace, endPlace, stackWire, endWire]

variable (D E) in
/-- The steps of a pair of states: the smoothings, and the wire across the middle line. -/
def stackStep (BD : Finset (Fin D.numCrossings)) (BE : Finset (Fin E.numCrossings)) :
    StackPlace D E → StackPlace D E :=
  stackWire D E ∘ Sum.map (D.smoothPartner BD) (E.smoothPartner BE)

/-- The crossings with the `B`-smoothing of a pair of states. -/
def stackState (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings) :
    Finset (Fin D.numCrossings) × Finset (Fin E.numCrossings) ≃
      Finset (Fin G.numCrossings) :=
  Finset.sumEquiv.symm.toEquiv.trans e.finsetCongr

theorem stackStep_stackPlace (BD : Finset (Fin D.numCrossings))
    (BE : Finset (Fin E.numCrossings)) (x : G.Place) :
    stackPlace D E e (G.smoothPartner (stackState e (BD, BE)) x) =
      stackStep D E BD BE (stackPlace D E e x) := by
  rcases x with ⟨c, s⟩ | i
  · have hl : ∀ c, e (inl c) ∈ stackState e (BD, BE) ↔ c ∈ BD := fun c =>
      (Finset.mem_map' e.toEmbedding (a := .inl c)).trans Finset.inl_mem_disjSum
    have hr : ∀ c, e (inr c) ∈ stackState e (BD, BE) ↔ c ∈ BE := fun c =>
      (Finset.mem_map' e.toEmbedding (a := .inr c)).trans Finset.inr_mem_disjSum
    obtain ⟨c | c, rfl⟩ := e.surjective c <;>
      simp [stackPlace, stackStep, smoothPartner, stackWire, hl, hr]
  · obtain ⟨a | a, rfl⟩ := (stripBoundaryEquiv n k).surjective i <;>
      simp [stackPlace, stackStep, smoothPartner, stackWire, endPlace, endWire]

theorem isStopAt_stackWire (BD : Finset (Fin D.numCrossings))
    (BE : Finset (Fin E.numCrossings)) :
    IsStopAt (stackStep D E BD BE) (stackWire D E) (stackPlace D E e) where
  kept y := (stackWire_eq_self_iff _).2 ⟨y, rfl⟩
  other x hx := by
    rcases x with (⟨c, s⟩ | i) | (⟨c, s⟩ | i)
    · exact absurd ⟨inl (e (inl c), s), by simp [stackPlace]⟩ hx
    · rfl
    · exact absurd ⟨inl (e (inr c), s), by simp [stackPlace]⟩ hx
    · rfl
  map_kept y := ⟨_, stackStep_stackPlace BD BE y⟩

theorem isStopAt_smoothPartner (BD : Finset (Fin D.numCrossings))
    (BE : Finset (Fin E.numCrossings)) :
    IsStopAt (stackStep D E BD BE) (Sum.map (D.smoothPartner BD) (E.smoothPartner BE))
      (endPlace D E) where
  kept y := by rcases y with i | i <;> rfl
  other x hx := by
    rcases x with (⟨c, s⟩ | i) | (⟨c, s⟩ | i)
    · rfl
    · exact absurd ⟨inl i, rfl⟩ hx
    · rfl
    · exact absurd ⟨inr i, rfl⟩ hx
  map_kept y := ⟨endWire n m k y, by rcases y with i | i <;> rfl⟩

/-- The classes of the ends of two states, across the middle line. -/
abbrev endSetoid (BD : Finset (Fin D.numCrossings)) (BE : Finset (Fin E.numCrossings)) :
    Setoid (Fin (n + m) ⊕ Fin (m + k)) :=
  generatedSetoid (Sum.map (D.stateOtherEnd BD) (E.stateOtherEnd BE)) (endWire n m k)

theorem eq_or_eq_stateOtherEnd (BD : Finset (Fin D.numCrossings))
    (BE : Finset (Fin E.numCrossings)) (y z : Fin (n + m) ⊕ Fin (m + k))
    (h : generatedSetoid (Sum.map D.edge E.edge)
      (Sum.map (D.smoothPartner BD) (E.smoothPartner BE)) (endPlace D E y) (endPlace D E z)) :
    z = y ∨ z = Sum.map (D.stateOtherEnd BD) (E.stateOtherEnd BE) y := by
  rcases y with i | i <;> rcases z with j | j
  · obtain ⟨h⟩ | ⟨⟩ := generatedSetoid_sumMap_iff.1 h
    exact ((D.stateSetoid_inr_iff BD).1 h).imp (congrArg inl) (congrArg inl)
  · cases generatedSetoid_sumMap_iff.1 h
  · cases generatedSetoid_sumMap_iff.1 h
  · obtain ⟨⟩ | ⟨h⟩ := generatedSetoid_sumMap_iff.1 h
    exact ((E.stateSetoid_inr_iff BE).1 h).imp (congrArg inr) (congrArg inr)

theorem rel_stateOtherEnd (BD : Finset (Fin D.numCrossings))
    (BE : Finset (Fin E.numCrossings)) (y : Fin (n + m) ⊕ Fin (m + k)) :
    generatedSetoid (Sum.map D.edge E.edge)
      (Sum.map (D.smoothPartner BD) (E.smoothPartner BE)) (endPlace D E y)
      (endPlace D E (Sum.map (D.stateOtherEnd BD) (E.stateOtherEnd BE) y)) := by
  rcases y with i | i
  exacts [generatedSetoid_sumMap_iff.2 (.inl ((D.stateSetoid_inr_iff BD).2 (.inr rfl))),
    generatedSetoid_sumMap_iff.2 (.inr ((E.stateSetoid_inr_iff BE).2 (.inr rfl)))]

/-- An end as a point of the three lines. -/
def endLine (n m k : ℕ) : Fin (n + m) ⊕ Fin (m + k) → Fin n ⊕ (Fin m ⊕ Fin k) :=
  Sum.elim (fun i => ((stripBoundaryEquiv n m).symm i).map id inl)
    fun i => inr ((stripBoundaryEquiv m k).symm i)

/-- An end at a point of the three lines, on the middle line the one of the lower code. -/
def lineEnd (n m k : ℕ) : Fin n ⊕ (Fin m ⊕ Fin k) → Fin (n + m) ⊕ Fin (m + k) :=
  Sum.elim (fun i => inl (stripBoundaryEquiv n m (inl i))) (Sum.elim
    (fun j => inl (stripBoundaryEquiv n m (inr j))) fun l => inr (stripBoundaryEquiv m k (inr l)))

variable {hD : D.IsPlanar} {hE : E.IsPlanar} {BD : Finset (Fin D.numCrossings)}
  {BE : Finset (Fin E.numCrossings)}

theorem endSetoid_iff {a b : Fin (n + m) ⊕ Fin (m + k)} :
    endSetoid BD BE a b ↔
      stackSetoid (stripMatching hD BD) (stripMatching hE BE) (endLine n m k a)
        (endLine n m k b) := by
  refine ⟨generatedSetoid_map (endLine n m k) ?_ ?_, fun h => ?_⟩
  · rintro (i | i)
    · obtain ⟨v, rfl⟩ := (stripBoundaryEquiv n m).surjective i
      have := stackSetoid_rel_lower (stripMatching hD BD) (stripMatching hE BE) v
      simp [endLine, stripMatching] at this ⊢
      exact this
    · obtain ⟨v, rfl⟩ := (stripBoundaryEquiv m k).surjective i
      have := stackSetoid_rel_upper (stripMatching hD BD) (stripMatching hE BE) v
      simp [endLine, stripMatching] at this ⊢
      exact this
  · rintro (i | i)
    · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i <;>
        simp [endLine, endWire]
    · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i <;>
        simp [endLine, endWire]
  · have hline : ∀ z, endSetoid BD BE z (lineEnd n m k (endLine n m k z)) := by
      rintro (i | i)
      · obtain ⟨a | j, rfl⟩ := (stripBoundaryEquiv n m).surjective i <;>
          simp [endLine, lineEnd]
      · obtain ⟨j | l, rfl⟩ := (stripBoundaryEquiv m k).surjective i
        · exact .rel _ _ (.inr (by simp [endLine, lineEnd, endWire]))
        · simp [endLine, lineEnd]
    have hlow : ∀ v : Fin n ⊕ Fin m,
        lineEnd n m k (v.map id inl) = inl (stripBoundaryEquiv n m v) := by
      rintro (i | j) <;> rfl
    have hup : ∀ v : Fin m ⊕ Fin k,
        endSetoid BD BE (lineEnd n m k (inr v)) (inr (stripBoundaryEquiv m k v)) := by
      rintro (j | l)
      · exact .rel _ _ (.inr (by simp [lineEnd, endWire]))
      · simp [lineEnd]
    refine .trans _ _ _ (hline a) (.trans _ _ _ ?_ (.symm _ _ (hline b)))
    refine generatedSetoid_map (f := lowerStep (stripMatching hD BD))
      (g := upperStep (stripMatching hE BE)) (lineEnd n m k) (fun x => ?_) (fun x => ?_) h
    · rcases x with i | j | l
      · rw [show lowerStep (stripMatching hD BD) (inl i : Fin n ⊕ (Fin m ⊕ Fin k)) =
          ((stripMatching hD BD).partner (inl i)).map id inl from rfl, hlow]
        exact .rel _ _ (.inl (by simp [lineEnd, stripMatching]))
      · rw [show lowerStep (stripMatching hD BD) (inr (inl j) : Fin n ⊕ (Fin m ⊕ Fin k)) =
          ((stripMatching hD BD).partner (inr j)).map id inl from rfl, hlow]
        exact .rel _ _ (.inl (by simp [lineEnd, stripMatching]))
      · exact .refl _
    · rcases x with i | v
      · exact .refl _
      · refine .trans _ _ _ (hup v) (.trans _ _ _ ?_ (.symm _ _ (hup _)))
        exact .rel _ _ (.inl (by simp [stripMatching]))

theorem endLine_lineEnd (x : Fin n ⊕ (Fin m ⊕ Fin k)) :
    endLine n m k (lineEnd n m k x) = x := by
  rcases x with i | j | l <;> simp [endLine, lineEnd]

namespace IsStack

variable (H : IsStack D E G e) (BD BE)

include H

omit BD BE in
/-- A run along edges and the wire from a place of the stack ends at the other end of its edge. -/
theorem eq_or_eq_edge (x y : G.Place) (h : generatedSetoid (Sum.map D.edge E.edge) (stackWire D E)
    (stackPlace D E e x) (stackPlace D E e y)) : y = x ∨ y = G.edge x :=
  IsStopAt.eq_or_eq_of_run stackPlace_injective
    (Sum.rec (fun a => congrArg inl (D.edge_edge a)) fun a => congrArg inr (E.edge_edge a))
    (Sum.rec (fun a h => D.edge_ne a (inl_injective h)) fun a h =>
      E.edge_ne a (inr_injective h))
    stackWire_involutive stackWire_eq_self_iff H.edge G.edge_ne x y h

/-- Two places of a state of the stack are joined exactly when they are so in the two states. -/
theorem stateSetoid_iff (x y : G.Place) :
    G.stateSetoid (stackState e (BD, BE)) x y ↔
      generatedSetoid (Sum.map D.edge E.edge) (stackStep D E BD BE)
        (stackPlace D E e x) (stackPlace D E e y) :=
  ((isStopAt_stackWire BD BE).rel_iff_of_exit H.edge
    H.eq_or_eq_edge
    (stackStep_stackPlace BD BE) x y).symm

/-- Two ends of a state of the stack are joined exactly when they are so in the stack of the
matchings. -/
theorem stateSetoid_end_iff (hD : D.IsPlanar) (hE : E.IsPlanar) (x y : Fin n ⊕ Fin k) :
    G.stateSetoid (stackState e (BD, BE)) (inr (stripBoundaryEquiv n k x))
        (inr (stripBoundaryEquiv n k y)) ↔
      stackSetoid (stripMatching hD BD) (stripMatching hE BE) (outer x) (outer y) := by
  have hp : ∀ z : Fin n ⊕ Fin k, stackPlace D E e (inr (stripBoundaryEquiv n k z)) =
      endPlace D E (lineEnd n m k (outer z)) := by
    rintro (a | a) <;> simp [stackPlace, lineEnd, outer, endPlace]
  rw [H.stateSetoid_iff, hp, hp, (isStopAt_smoothPartner BD BE).rel_iff_of_exit
    (rel_stateOtherEnd BD BE) (eq_or_eq_stateOtherEnd BD BE)
    (fun y => by rcases y with i | i <;> rfl), endSetoid_iff (hD := hD) (hE := hE),
    endLine_lineEnd, endLine_lineEnd]

/-- The matching of a state of the stack is the composite of the matchings. -/
theorem comp_stripMatching (hD : D.IsPlanar) (hE : E.IsPlanar) (hG : G.IsPlanar) :
    (stripMatching hD BD).comp (stripMatching hE BE) =
      stripMatching hG (stackState e (BD, BE)) :=
  comp_eq_of_forall fun _ => (H.stateSetoid_end_iff BD BE hD hE _ _).1
    ((stateSetoid_stripBoundaryEquiv_iff hG _).2 (.inr rfl))

/-- The circles of a state of the stack. -/
theorem numClosed_add (hD : D.IsPlanar) (hE : E.IsPlanar) :
    G.numClosed (G.smoothPartner (stackState e (BD, BE))) + G.numFreeCircles =
      D.numClosed (D.smoothPartner BD) + D.numFreeCircles +
        (E.numClosed (E.smoothPartner BE) + E.numFreeCircles) +
          loopCount (stripMatching hD BD) (stripMatching hE BE) := by
  have h₁ := (isStopAt_stackWire BD BE).card_quotient_eq_of_exit stackPlace_injective H.edge
    H.eq_or_eq_edge (stackStep_stackPlace BD BE)
  have hmid : IsStopAt.numLost (isStopAt_stackWire (e := e) BD BE) (Sum.map D.edge E.edge) =
      numMiddleCircles D E :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q => ⟨fun h x hx => by
      obtain ⟨y, rfl⟩ := (stackWire_eq_self_iff (e := e) x).1 hx
      exact h y, fun h y => h _ ((stackWire_eq_self_iff _).2 ⟨y, rfl⟩)⟩)
  have h₂ := (isStopAt_smoothPartner BD BE).card_quotient_eq_of_exit endPlace_injective
    (rel_stateOtherEnd BD BE) (eq_or_eq_stateOtherEnd BD BE)
    (fun y => by rcases y with i | i <;> rfl)
  have hlost : IsStopAt.numLost (isStopAt_smoothPartner BD BE) (Sum.map D.edge E.edge) =
      D.numClosed (D.smoothPartner BD) + E.numClosed (E.smoothPartner BE) :=
    card_avoiding_sumMap inr inr
  have h₃ : Nat.card (Quotient (endSetoid BD BE)) =
      Nat.card (Quotient (stackSetoid (stripMatching hD BD) (stripMatching hE BE))) :=
    Nat.card_congr
      { toFun := Quotient.map' (endLine n m k) fun _ _ h => endSetoid_iff.1 h
        invFun := Quotient.map' (lineEnd n m k) fun a b h => (endSetoid_iff (hD := hD)
          (hE := hE)).2 (by rw [endLine_lineEnd, endLine_lineEnd]; exact h)
        left_inv := fun q => Quotient.inductionOn q fun a => Quotient.sound
          ((endSetoid_iff (hD := hD) (hE := hE)).2 (by rw [endLine_lineEnd]))
        right_inv := fun q => Quotient.inductionOn q fun a =>
          congrArg (Quotient.mk _) (endLine_lineEnd a) }
  have h₄ := Setoid.card_quotient_eq_add_comap (G.stateSetoid (stackState e (BD, BE)))
    fun z : Fin (n + k) => (inr z : G.Place)
  have h₅ := Setoid.card_quotient_eq_add_comap
    (stackSetoid (stripMatching hD BD) (stripMatching hE BE)) (outer (n := n) (m := m) (k := k))
  have h₆ : Nat.card (Quotient ((G.stateSetoid (stackState e (BD, BE))).comap
      fun z : Fin (n + k) => (inr z : G.Place))) =
      Nat.card (Quotient ((stackSetoid (stripMatching hD BD) (stripMatching hE BE)).comap
        (outer (n := n) (m := m) (k := k)))) := by
    exact (Nat.card_congr (Quotient.congr (stripBoundaryEquiv n k)
      fun x y => (H.stateSetoid_end_iff BD BE hD hE x y).symm)).symm
  have hloop : Nat.card {q : Quotient (stackSetoid (stripMatching hD BD) (stripMatching hE BE)) //
      ∀ i, q ≠ Quotient.mk _ (outer i)} =
      loopCount (stripMatching hD BD) (stripMatching hE BE) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun q => forall_congr' fun i => ne_comm)
  have hfree := H.numFreeCircles
  show Nat.card {q : Quotient (G.stateSetoid (stackState e (BD, BE))) //
    ∀ i, q ≠ Quotient.mk _ (inr i)} + _ = _
  simp only [endSetoid, stateSetoid] at *
  rw [hmid] at h₁
  rw [hlost] at h₂
  omega

end IsStack

end UnorientedVirtualTangleDiagram

end Canon
