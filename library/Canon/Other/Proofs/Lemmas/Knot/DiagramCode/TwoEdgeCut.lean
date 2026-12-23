import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Spliced
import Canon.Other.Proofs.Lemmas.Knot.AlternatingDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram

/-!
# Diagrams cut through two edges

A circle in the plane that meets a diagram in two edges only divides its crossings into two sides.
Each side with the two cut ends joined is a planar diagram, and the diagram is their splice. In an
alternating diagram both are alternating, and they are reduced when it is reduced and connected.

## Main definitions

* `Canon.LinkDiagram.TwoEdgeCut`
* `Canon.LinkDiagram.TwoEdgeCut.part`: the diagram on the side of a cut.

## Main results

* `Canon.LinkDiagram.TwoEdgeCut.isSpliceVia`, `Canon.LinkDiagram.TwoEdgeCut.isPlanar_part`
-/

noncomputable section

namespace Canon

namespace UnorientedDiagram

variable {D : UnorientedDiagram}

/-- Turning at all crossings but one is injective. -/
theorem turnExcept_inj (c : Fin D.numCrossings) : Function.Injective (D.turnExcept c) := by
  intro x y hxy
  by_cases hx : x.1 = c <;> by_cases hy : y.1 = c <;>
    simp only [turnExcept, hx, hy, if_true, if_false] at hxy
  · exact hxy
  · exact absurd (congrArg Prod.fst hxy ▸ hx) hy
  · exact absurd ((congrArg Prod.fst hxy).symm ▸ hy) hx
  · exact D.turn_injective hxy

/-- A code whose slots stay joined when any one crossing is taken out is reduced. -/
theorem isReduced_of_rel
    (h : ∀ c x y, generatedSetoid D.edge (D.turnExcept c) x y) : D.IsReduced := by
  intro c hc
  rw [IsNugatory, numClassesUnder_eq_card_quotient D.edge.injective D.turn_injective,
    numClassesUnder_eq_card_quotient D.edge.injective (turnExcept_inj c)] at hc
  have : Subsingleton (Quotient (generatedSetoid D.edge (D.turnExcept c))) :=
    ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (h c x y)⟩
  have : Nonempty (Quotient (generatedSetoid D.edge D.turn)) := ⟨Quotient.mk _ (c, 0)⟩
  have := Finite.card_le_one_iff_subsingleton.2 ‹Subsingleton _›
  have : 0 < Nat.card (Quotient (generatedSetoid D.edge D.turn)) := Nat.card_pos
  omega

/-- In a reduced code a piece stays in one when a crossing is taken out. -/
theorem IsReduced.rel (hr : D.IsReduced) (c : Fin D.numCrossings)
    {x y : Fin D.numCrossings × Fin 4} (h : generatedSetoid D.edge D.turn x y) :
    generatedSetoid D.edge (D.turnExcept c) x y := by
  by_contra hn
  refine hr c ?_
  rw [IsNugatory, numClassesUnder_eq_card_quotient D.edge.injective D.turn_injective,
    numClassesUnder_eq_card_quotient D.edge.injective (turnExcept_inj c)]
  refine Setoid.card_quotient_lt_of_rel ?_ hn h
  refine Setoid.eqvGen_le ?_
  rintro a b (rfl | rfl)
  · exact .rel _ _ (Or.inl rfl)
  · unfold turnExcept
    split_ifs
    · exact .refl _
    · exact .rel _ _ (Or.inr rfl)

/-- A connected code has one piece. -/
theorem IsConnected.rel (hc : D.IsConnected) (x y : Fin D.numCrossings × Fin 4) :
    generatedSetoid D.edge D.turn x y := by
  have h : numClassesUnder D.edge D.turn + D.numFreeCircles = 1 := hc
  have h' : Nat.card (Quotient (generatedSetoid D.edge D.turn)) ≤ 1 := by
    rw [← numClassesUnder_eq_card_quotient D.edge.injective D.turn_injective]
    omega
  have := Finite.card_le_one_iff_subsingleton.1 h'
  exact Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))

end UnorientedDiagram

namespace LinkDiagram

variable {D : LinkDiagram}

/-- Weights that are odd along edges and sum to zero at crossings balance on two edges that are
all the edges between two sides. -/
theorem add_eq_zero_of_side_edge {side : Fin D.numCrossings → Bool}
    {a b : Fin D.numCrossings × Fin 4} (ha : side a.1 = true) (hb : side b.1 = true) (hne : b ≠ a)
    (hside : ∀ z, side (D.edge z).1 ≠ side z.1 ↔ z = a ∨ z = D.edge a ∨ z = b ∨ z = D.edge b)
    (w : Fin D.numCrossings × Fin 4 → ℝ) (he : ∀ z, w (D.edge z) = -w z)
    (hc : ∀ c, ∑ s, w (c, s) = 0) : w a + w b = 0 := by
  have ha' : side (D.edge a).1 = false := by simpa [ha] using (hside a).2 (Or.inl rfl)
  have hb' : side (D.edge b).1 = false := by
    simpa [hb] using (hside b).2 (Or.inr (Or.inr (Or.inl rfl)))
  let χ : Fin D.numCrossings × Fin 4 → ℝ := fun z => if side z.1 then 1 else 0
  have h₁ : ∑ z, χ z * w z = 0 := by
    simp only [χ, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hs : side c = true <;> simp [hs, hc]
  have h₂ : ∑ z, χ (D.edge z) * w z = 0 := by
    rw [← Equiv.sum_comp D.edge]
    simp only [D.edge_edge, he, mul_neg, Finset.sum_neg_distrib, h₁, neg_zero]
  have h₃ : ∑ z, (χ z - χ (D.edge z)) * w z = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, h₁, h₂, sub_zero]
  have n₁ : a ≠ D.edge a := (D.edge_ne _).symm
  have n₂ : b ≠ D.edge b := (D.edge_ne _).symm
  have n₃ : a ≠ D.edge b := fun e => by simp [← e, ha] at hb'
  have n₄ : D.edge a ≠ b := fun e => by simp [e, hb] at ha'
  have n₅ : D.edge a ≠ D.edge b := fun e => hne (D.edge.injective e).symm
  rw [← Finset.sum_subset (Finset.subset_univ {a, D.edge a, b, D.edge b}) fun z _ hz => ?_] at h₃
  · rw [Finset.sum_insert (by simp [n₁, hne.symm, n₃]), Finset.sum_insert (by simp [n₄, n₅]),
      Finset.sum_pair n₂] at h₃
    simp only [χ, D.edge_edge, ha, hb, ha', hb', Bool.false_eq_true, if_true, if_false, he] at h₃
    linarith
  · have : side (D.edge z).1 = side z.1 := by
      by_contra h
      exact hz (by simpa using (hside z).1 h)
    simp [χ, this]

/-- A cut of a diagram through the two edges at `a` and `b`: those are all the edges between the
two sides, and the two faces between which they lie are shared. -/
structure TwoEdgeCut (D : LinkDiagram) where
  /-- The side of each crossing. -/
  side : Fin D.numCrossings → Bool
  /-- The end of one cut edge on the side. -/
  a : Fin D.numCrossings × Fin 4
  /-- The end of the other cut edge on the side. -/
  b : Fin D.numCrossings × Fin 4
  side_a : side a.1 = true
  side_b : side b.1 = true
  ne : b ≠ a
  side_edge : ∀ z, side (D.edge z).1 ≠ side z.1 ↔ z = a ∨ z = D.edge a ∨ z = b ∨ z = D.edge b
  face_a : D.faceSetoid a (D.turn b)
  face_b : D.faceSetoid b (D.turn a)

namespace TwoEdgeCut

variable (C : D.TwoEdgeCut)

/-- The far end of the first cut edge is on the other side. -/
theorem side_edge_a : C.side (D.edge C.a).1 = false := by
  simpa [C.side_a] using (C.side_edge C.a).2 (Or.inl rfl)

/-- The far end of the second cut edge is on the other side. -/
theorem side_edge_b : C.side (D.edge C.b).1 = false := by
  simpa [C.side_b] using (C.side_edge C.b).2 (Or.inr (Or.inr (Or.inl rfl)))

/-- Other edges stay on their side. -/
theorem side_edge_of_ne {z : Fin D.numCrossings × Fin 4} (hz : C.side z.1 = true) (ha : z ≠ C.a)
    (hb : z ≠ C.b) : C.side (D.edge z).1 = true := by
  by_contra h
  rcases (C.side_edge z).1 (by rwa [hz]) with rfl | rfl | rfl | rfl
  exacts [ha rfl, by simp [C.side_edge_a] at hz, hb rfl, by simp [C.side_edge_b] at hz]

/-- The cut seen from the other side. -/
def other : D.TwoEdgeCut where
  side c := !C.side c
  a := D.edge C.a
  b := D.edge C.b
  side_a := by simp [C.side_edge_a]
  side_b := by simp [C.side_edge_b]
  ne e := C.ne (D.edge.injective e)
  side_edge z := by
    have h := C.side_edge z
    simp only [D.edge_edge, ne_eq, Bool.not_inj_iff] at h ⊢
    rw [h]
    tauto
  face_a := by
    refine D.faceSetoid.trans' ?_ (D.faceSetoid.trans' (D.faceSetoid.symm' C.face_b) ?_)
    · exact .rel _ _ (Or.inl (by simp [D.edge_edge]))
    · exact .rel _ _ (Or.inl rfl)
  face_b := by
    refine D.faceSetoid.trans' ?_ (D.faceSetoid.trans' (D.faceSetoid.symm' C.face_a) ?_)
    · exact .rel _ _ (Or.inl (by simp [D.edge_edge]))
    · exact .rel _ _ (Or.inl rfl)

/-- Weights that are odd along edges and sum to zero at crossings balance on the two cut edges. -/
theorem balance (w : Fin D.numCrossings × Fin 4 → ℝ) (he : ∀ z, w (D.edge z) = -w z)
    (hc : ∀ c, ∑ s, w (c, s) = 0) : w C.a + w C.b = 0 :=
  add_eq_zero_of_side_edge C.side_a C.side_b C.ne C.side_edge w he hc

/-- The direction of a slot as a weight. -/
def direction (D : LinkDiagram) (z : Fin D.numCrossings × Fin 4) : ℝ :=
  if D.isOutgoing z then 1 else -1

/-- Directions are odd along edges. -/
theorem direction_edge (z : Fin D.numCrossings × Fin 4) :
    direction D (D.edge z) = -direction D z := by
  simp only [direction, isOutgoing_edge]
  cases D.isOutgoing z <;> simp

/-- As many strands enter a crossing as leave it. -/
theorem sum_direction (c : Fin D.numCrossings) : ∑ s, direction D (c, s) = 0 := by
  rw [Fin.sum_univ_four]
  cases h : D.isPositive c <;> simp [direction, isOutgoing, h]

/-- One cut edge enters the side and the other leaves it. -/
theorem isOutgoing_b : D.isOutgoing C.b = !D.isOutgoing C.a := by
  have h := C.balance (direction D) direction_edge sum_direction
  simp only [direction] at h
  revert h
  cases D.isOutgoing C.a <;> cases D.isOutgoing C.b <;> norm_num

/-- In an alternating diagram one cut edge is over and the other under at the ends on the side. -/
theorem parity_b (h : D.IsAlternating) : (C.b.2 : ℕ) % 2 ≠ (C.a.2 : ℕ) % 2 := by
  let w : Fin D.numCrossings × Fin 4 → ℝ := fun z => if (z.2 : ℕ) % 2 = 1 then 1 else -1
  have hb := C.balance w (fun z => by
    have := h z
    simp only [w]
    rcases Nat.mod_two_eq_zero_or_one z.2 with e | e <;>
      rcases Nat.mod_two_eq_zero_or_one (D.edge z).2 with e' | e' <;> simp_all) fun c => by
      rw [Fin.sum_univ_four]; simp [w]
  intro e
  simp only [w, e] at hb
  revert hb
  split_ifs <;> norm_num

/-- The edges with the ends of the cut edges joined on each side. -/
def closed (z : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if z = C.a then C.b else if z = C.b then C.a else D.edge z

/-- The two ends on the side are joined. -/
@[simp] theorem closed_a : C.closed C.a = C.b := if_pos rfl

/-- The two ends on the side are joined. -/
@[simp] theorem closed_b : C.closed C.b = C.a := (if_neg C.ne).trans (if_pos rfl)

/-- Other edges are kept. -/
theorem closed_of_ne {z : Fin D.numCrossings × Fin 4} (ha : z ≠ C.a) (hb : z ≠ C.b) :
    C.closed z = D.edge z :=
  (if_neg ha).trans (if_neg hb)

/-- Joined edges stay on the side. -/
theorem side_closed {z : Fin D.numCrossings × Fin 4} (hz : C.side z.1 = true) :
    C.side (C.closed z).1 = true := by
  by_cases ha : z = C.a
  · rw [ha, closed_a, C.side_b]
  by_cases hb : z = C.b
  · rw [hb, closed_b, C.side_a]
  rw [C.closed_of_ne ha hb]
  exact C.side_edge_of_ne hz ha hb

/-- Joining pairs the slots of the side. -/
theorem closed_closed {z : Fin D.numCrossings × Fin 4} (hz : C.side z.1 = true) :
    C.closed (C.closed z) = z := by
  by_cases ha : z = C.a
  · rw [ha, closed_a, closed_b]
  by_cases hb : z = C.b
  · rw [hb, closed_b, closed_a]
  rw [C.closed_of_ne ha hb, C.closed_of_ne, D.edge_edge]
  · intro e
    have := C.side_edge_a
    rw [← e, D.edge_edge, hz] at this
    simp at this
  · intro e
    have := C.side_edge_b
    rw [← e, D.edge_edge, hz] at this
    simp at this

/-- Joining moves every slot. -/
theorem closed_ne (z : Fin D.numCrossings × Fin 4) : C.closed z ≠ z := by
  by_cases ha : z = C.a
  · rw [ha, closed_a]; exact C.ne
  by_cases hb : z = C.b
  · rw [hb, closed_b]; exact C.ne.symm
  rw [C.closed_of_ne ha hb]
  exact D.edge_ne z

/-- Joining respects directions. -/
theorem isOutgoing_closed (z : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (C.closed z) = !D.isOutgoing z := by
  by_cases ha : z = C.a
  · rw [ha, closed_a, C.isOutgoing_b]
  by_cases hb : z = C.b
  · rw [hb, closed_b, C.isOutgoing_b, Bool.not_not]
  rw [C.closed_of_ne ha hb]
  exact isOutgoing_edge D z

/-- The crossings on the side. -/
abbrev Inner : Type := {c : Fin D.numCrossings // C.side c = true}

/-- The crossings on the side, numbered. -/
def numbering : Fin (Fintype.card C.Inner) ≃ C.Inner := (Fintype.equivFin C.Inner).symm

/-- A slot of the side in the whole diagram. -/
def slot (y : Fin (Fintype.card C.Inner) × Fin 4) : Fin D.numCrossings × Fin 4 :=
  ((C.numbering y.1).1, y.2)

/-- A slot of the side in the numbering of the side. -/
def back (z : Fin D.numCrossings × Fin 4) (h : C.side z.1 = true) :
    Fin (Fintype.card C.Inner) × Fin 4 :=
  (C.numbering.symm ⟨z.1, h⟩, z.2)

/-- The numbered slots are on the side. -/
theorem side_slot (y : Fin (Fintype.card C.Inner) × Fin 4) : C.side (C.slot y).1 = true :=
  (C.numbering y.1).2

/-- Numbering and back. -/
@[simp] theorem slot_back (z : Fin D.numCrossings × Fin 4) (h : C.side z.1 = true) :
    C.slot (C.back z h) = z := by
  simp [slot, back]

/-- Slots of the side are numbered once. -/
theorem slot_injective : Function.Injective C.slot := fun y y' h => by
  simp only [slot, Prod.mk.injEq] at h
  exact Prod.ext (C.numbering.injective (Subtype.ext h.1)) h.2

/-- The slot with a given number has that number. -/
@[simp] theorem back_slot (y : Fin (Fintype.card C.Inner) × Fin 4)
    (h : C.side (C.slot y).1 = true) :
    C.back (C.slot y) h = y :=
  C.slot_injective (slot_back C _ h)

/-- Joining is an involution of the numbered slots of the side. -/
theorem back_closed_involutive : Function.Involutive
    fun y => C.back (C.closed (C.slot y)) (C.side_closed (C.side_slot y)) := fun y => by
  refine C.slot_injective ?_
  simp [C.closed_closed (C.side_slot y)]

/-- The diagram of the side, its two cut ends joined. -/
@[reducible] def part : LinkDiagram where
  numCrossings := Fintype.card C.Inner
  numFreeCircles := 0
  edge := C.back_closed_involutive.toPerm _
  edge_edge := C.back_closed_involutive
  edge_ne y h := C.closed_ne (C.slot y) ((C.slot_back _ _).symm.trans (congrArg C.slot h))
  isPositive c := D.isPositive (C.numbering c).1
  edge_outgoing y := by
    show D.isOutgoing (C.slot (C.back (C.closed (C.slot y)) (C.side_closed (C.side_slot y)))) =
      !D.isOutgoing (C.slot y)
    rw [slot_back, isOutgoing_closed]

/-- The edges of the side. -/
theorem slot_edge (y : Fin C.part.numCrossings × Fin 4) :
    C.slot (C.part.edge y) = C.closed (C.slot y) :=
  C.slot_back _ _

/-- Turning on the side. -/
theorem slot_turn (y : Fin C.part.numCrossings × Fin 4) :
    C.slot (C.part.turn y) = D.turn (C.slot y) := rfl

/-- The side has a crossing. -/
theorem part_numCrossings_pos : 0 < C.part.numCrossings :=
  Fintype.card_pos_iff.2 (⟨⟨C.a.1, C.side_a⟩⟩ : Nonempty C.Inner)

/-- The part of a planar diagram on one side is planar. -/
theorem isPlanar_part (hD : D.IsPlanar) : C.part.IsPlanar := by
  refine UnorientedDiagram.isPlanar_of_exists_potential fun z hz hz' => ?_
  let ā : Fin C.part.numCrossings × Fin 4 := C.back C.a C.side_a
  let w : Fin D.numCrossings × Fin 4 → ℝ := fun x =>
    if h : C.side x.1 = true then z (C.back x h) else z ā * direction D C.a * direction D x
  have hin : ∀ y, w (C.slot y) = z y := fun y => by simp [w, C.side_slot]
  have hout : ∀ x : Fin D.numCrossings × Fin 4, C.side x.1 = false →
      w x = z ā * direction D C.a * direction D x := fun x hx => by simp [w, hx]
  have hwa : w C.a = z ā := by rw [← hin ā, slot_back]
  have hwb : w C.b = -z ā := by
    rw [← hz ā, ← hin, slot_edge, slot_back, closed_a]
  have hdir : direction D C.b = -direction D C.a := by
    linarith [C.balance (direction D) direction_edge sum_direction]
  have hsq : direction D C.a * direction D C.a = 1 := by
    unfold direction; split_ifs <;> norm_num
  have cutA : w (D.edge C.a) = -w C.a := by
    rw [hout _ C.side_edge_a, direction_edge, hwa]
    linear_combination -(z ā) * hsq
  have cutB : w (D.edge C.b) = -w C.b := by
    rw [hout _ C.side_edge_b, direction_edge, hdir, hwb]
    linear_combination (z ā) * hsq
  obtain ⟨ψ, hψ₁, hψ₂⟩ := UnorientedDiagram.IsPlanar.exists_potential hD (z := w)
    (fun x => by
      by_cases hx : C.side (D.edge x).1 = C.side x.1
      · cases hs : C.side x.1
        · rw [hout _ hs, hout _ (hx.trans hs), direction_edge]; ring
        · have hne : x ≠ C.a ∧ x ≠ C.b := by
            constructor <;> intro e <;> subst e <;>
              simp [C.side_edge_a, C.side_edge_b, hs] at hx
          have e : D.edge x = C.slot (C.part.edge (C.back x hs)) := by
            rw [slot_edge, slot_back, C.closed_of_ne hne.1 hne.2]
          rw [e, hin, hz, ← hin (C.back x hs), slot_back]
      · rcases (C.side_edge x).1 hx with rfl | rfl | rfl | rfl
        · exact cutA
        · rw [D.edge_edge, cutA, neg_neg]
        · exact cutB
        · rw [D.edge_edge, cutB, neg_neg])
    fun c => by
      cases hc : C.side c
      · simp only [hout (c, _) hc, ← Finset.mul_sum, sum_direction, mul_zero]
      · have : ∀ s, w (c, s) = z ((C.numbering.symm ⟨c, hc⟩), s) := fun s => by
          simp [w, hc, back]
        simp only [this, hz']
  have face : ∀ {u v}, D.faceSetoid u v → ψ u = ψ v := by
    intro u v huv
    exact (Setoid.eqvGen_le (s := Setoid.ker ψ) (by
      rintro x y (rfl | rfl)
      · exact (hψ₁ x).symm
      · rfl)) huv
  have next' : ∀ x, ψ (D.edge x) = ψ (D.turn x) := fun x => by
    simpa [D.edge_edge] using (hψ₁ (D.edge x)).symm
  refine ⟨fun y => ψ (C.slot y), fun y => ?_, fun y => ?_⟩
  · show ψ (C.slot (C.part.turn (C.part.edge y))) = ψ (C.slot y)
    rw [slot_turn, slot_edge]
    by_cases ha : C.slot y = C.a
    · rw [ha, closed_a, ← face C.face_a]
    by_cases hb : C.slot y = C.b
    · rw [hb, closed_b, ← face C.face_b]
    rw [C.closed_of_ne ha hb, hψ₁]
  · show ψ (C.slot (C.part.edge y)) - ψ (C.slot y) = z y
    rw [slot_edge, ← hin y]
    by_cases ha : C.slot y = C.a
    · rw [ha, closed_a, face C.face_b, ← next', hψ₂]
    by_cases hb : C.slot y = C.b
    · rw [hb, closed_b, face C.face_a, ← next', hψ₂]
    rw [C.closed_of_ne ha hb, hψ₂]

/-- The side of an alternating diagram is alternating. -/
theorem isAlternating_part (h : D.IsAlternating) : C.part.IsAlternating := by
  intro y
  have e : (C.part.edge y).2 = (C.closed (C.slot y)).2 := by rw [← slot_edge]; rfl
  rw [e, show y.2 = (C.slot y).2 from rfl]
  by_cases ha : C.slot y = C.a
  · rw [ha, closed_a]
    exact (C.parity_b h).symm
  by_cases hb : C.slot y = C.b
  · rw [hb, closed_b]
    exact C.parity_b h
  rw [C.closed_of_ne ha hb]
  exact h _

/-- Slots of the side joined in the whole by edges and by turns at some crossings are joined in
the side. -/
theorem rel_part {g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    {g' : Fin C.part.numCrossings × Fin 4 → Fin C.part.numCrossings × Fin 4}
    (hg : ∀ x, (g x).1 = x.1) (hgg : ∀ y, C.slot (g' y) = g (C.slot y))
    {y y' : Fin C.part.numCrossings × Fin 4}
    (h : generatedSetoid D.edge g (C.slot y) (C.slot y')) :
    generatedSetoid C.part.edge g' y y' := by
  set R := generatedSetoid C.part.edge g'
  let π : Fin D.numCrossings × Fin 4 → Fin C.part.numCrossings × Fin 4 := fun x =>
    if hx : C.side x.1 = true then C.back x hx else C.back C.a C.side_a
  have hπ : ∀ y, π (C.slot y) = y := fun y => by simp [π, C.side_slot]
  have key : generatedSetoid D.edge g ≤ Setoid.comap π R := by
    refine Setoid.eqvGen_le ?_
    rintro x x' (rfl | rfl)
    · show R (π x) (π (D.edge x))
      have join : R (C.back C.a C.side_a) (C.back C.b C.side_b) :=
        .rel _ _ (Or.inl (C.slot_injective (by rw [slot_edge, slot_back, slot_back, closed_a])))
      by_cases hx : C.side (D.edge x).1 = C.side x.1
      · cases hs : C.side x.1
        · simp [π, hs, hx.trans hs]
        · have hne : x ≠ C.a ∧ x ≠ C.b := by
            constructor <;> intro e <;> subst e <;>
              simp [C.side_edge_a, C.side_edge_b, hs] at hx
          refine .rel _ _ (Or.inl ?_)
          simp only [π, hs, hx.trans hs, dite_true]
          refine C.slot_injective ?_
          rw [slot_edge, slot_back, slot_back, C.closed_of_ne hne.1 hne.2]
      · rcases (C.side_edge x).1 hx with rfl | rfl | rfl | rfl <;>
          simp [π, C.side_a, C.side_b, C.side_edge_a, C.side_edge_b, D.edge_edge] <;>
          first
            | exact R.symm' join
            | exact join
    · show R (π x) (π (g x))
      cases hs : C.side x.1
      · simp [π, hg, hs]
      · refine .rel _ _ (Or.inr ?_)
        simp only [π, hg, hs, dite_true]
        refine C.slot_injective ?_
        rw [hgg, slot_back, slot_back]
  have := key h
  simp only [Setoid.comap_rel, hπ] at this
  exact this

/-- The sides of a reduced connected diagram are reduced. -/
theorem isReduced_part (hr : D.IsReduced) (hc : D.IsConnected) : C.part.IsReduced := by
  refine UnorientedDiagram.isReduced_of_rel fun c x y => ?_
  refine C.rel_part (g := D.turnExcept (C.numbering c).1) (fun z => ?_) (fun z => ?_)
    (hr.rel _ (hc.rel _ _))
  · unfold UnorientedDiagram.turnExcept
    split_ifs <;> rfl
  · by_cases hz : z.1 = c
    · simp [UnorientedDiagram.turnExcept, hz, slot]
    · simp only [UnorientedDiagram.turnExcept, hz, slot, UnorientedDiagram.turn, if_false]
      exact (if_neg fun e => hz (C.numbering.injective (Subtype.ext e))).symm

/-- The crossings of both sides are all crossings. -/
def crossingEquiv : Fin C.part.numCrossings ⊕ Fin C.other.part.numCrossings ≃
    Fin D.numCrossings :=
  (C.numbering.sumCongr (C.other.numbering.trans
    (Equiv.subtypeEquivRight fun c => by simp [other]))).trans
      (Equiv.sumCompl fun c => C.side c = true)

/-- The numbering of the first side in the whole. -/
theorem crossingEquiv_inl (c : Fin C.part.numCrossings) :
    C.crossingEquiv (.inl c) = (C.numbering c).1 := by
  rfl

/-- The numbering of the other side in the whole. -/
theorem crossingEquiv_inr (c : Fin C.other.part.numCrossings) :
    C.crossingEquiv (.inr c) = (C.other.numbering c).1 := by
  rfl

/-- A diagram is spliced from the two sides of a cut. -/
theorem isSpliceVia : D.IsSpliceVia C.part C.other.part C.crossingEquiv (C.back C.a C.side_a)
    (C.other.back C.other.b C.other.side_b) := by
  have e₁ : ∀ y, spliceSlot₁ C.crossingEquiv y = C.slot y := fun y =>
    Prod.ext (C.crossingEquiv_inl _) rfl
  have e₂ : ∀ y, spliceSlot₂ C.crossingEquiv y = C.other.slot y := fun y =>
    Prod.ext (C.crossingEquiv_inr _) rfl
  refine ⟨fun c => ?_, fun c => ?_, ?_, ?_, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · rw [crossingEquiv_inl]
  · rw [crossingEquiv_inr]
  · rw [e₁, e₂, slot_back, slot_edge, slot_back, closed_b]
    rfl
  · rw [e₁, e₂, slot_back, slot_edge, slot_back, closed_a]
    exact D.edge_edge C.b
  · rw [e₁, e₁, slot_edge, C.closed_of_ne]
    · exact fun e => hx (C.slot_injective (by rw [slot_back, e]))
    · refine fun e => hx' (C.slot_injective ?_)
      rw [slot_edge, slot_back, closed_a, e]
  · rw [e₂, e₂, slot_edge, C.other.closed_of_ne]
    · refine fun e => hx' (C.other.slot_injective ?_)
      rw [slot_edge, slot_back, closed_b, e]
    · exact fun e => hx (C.other.slot_injective (by rw [slot_back, e]))

end TwoEdgeCut

/-- Two edges between the same two faces of a planar connected diagram cut it. -/
theorem exists_twoEdgeCut (hp : D.IsPlanar) (hc : D.IsConnected)
    {a b : Fin D.numCrossings × Fin 4} (hba : b ≠ a) (hbe : b ≠ D.edge a)
    (hab : D.faceSetoid a b) (hab' : D.faceSetoid (D.turn a) (D.turn b)) :
    Nonempty D.TwoEdgeCut := by
  -- every circulation is the same on the two edges
  have flow : ∀ w : Fin D.numCrossings × Fin 4 → ℝ, (∀ z, w (D.edge z) = -w z) →
      (∀ c, ∑ s, w (c, s) = 0) → w a = w b := by
    intro w he hs
    obtain ⟨ψ, hψ₁, hψ₂⟩ := UnorientedDiagram.IsPlanar.exists_potential hp he hs
    have face : ∀ {u v}, D.faceSetoid u v → ψ u = ψ v := by
      intro u v huv
      exact (Setoid.eqvGen_le (s := Setoid.ker ψ) (by
        rintro x y (rfl | rfl)
        · exact (hψ₁ x).symm
        · rfl)) huv
    have next' : ∀ x, ψ (D.edge x) = ψ (D.turn x) := fun x => by
      simpa [D.edge_edge] using (hψ₁ (D.edge x)).symm
    rw [← hψ₂ a, ← hψ₂ b, next', next', face hab, face hab']
  -- so their difference is a sum of the laws of crossings
  let P (x : Fin D.numCrossings × Fin 4) : Module.Dual ℝ (Fin D.numCrossings × Fin 4 → ℝ) :=
    LinearMap.proj x
  let T : (Fin D.numCrossings × Fin 4 → ℝ) →ₗ[ℝ] (Fin D.numCrossings → ℝ) :=
    LinearMap.pi fun c => ∑ s, (P (c, s) - P (D.edge (c, s)))
  let φ : Module.Dual ℝ (Fin D.numCrossings × Fin 4 → ℝ) :=
    P a - P (D.edge a) - P b + P (D.edge b)
  have hφ : φ ∈ LinearMap.range T.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    have := flow (fun x => z x - z (D.edge x)) (fun x => by simp [D.edge_edge])
      fun c => by simpa [T, P] using congrFun (LinearMap.mem_ker.1 hz) c
    simp only [φ, P, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.proj_apply] at this ⊢
    linarith
  obtain ⟨g, hg⟩ := hφ
  let f : Fin D.numCrossings → ℝ := fun c => g (Pi.single c 1)
  have jump : ∀ y, f y.1 - f (D.edge y).1 =
      (if y = a then 1 else 0) - (if y = D.edge a then 1 else 0) - (if y = b then 1 else 0) +
        if y = D.edge b then 1 else 0 := by
    intro y
    have hT : T (Pi.single y 1) = Pi.single y.1 1 - Pi.single (D.edge y).1 1 := by
      ext c
      have hiff : ∀ s, D.edge (c, s) = y ↔ (c, s) = D.edge y := fun s =>
        ⟨fun e => by rw [← e, D.edge_edge], fun e => by rw [e, D.edge_edge]⟩
      simp only [T, P, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.sub_apply,
        LinearMap.proj_apply, Finset.sum_sub_distrib, Pi.sub_apply]
      simp only [Pi.single_apply, hiff, Prod.ext_iff, ite_and, Finset.sum_ite_irrel,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
    have := congrFun (congrArg DFunLike.coe hg) (Pi.single y 1)
    rw [LinearMap.dualMap_apply, hT, map_sub] at this
    simpa [f, φ, P, Pi.single_apply, eq_comm] using this
  have stay : ∀ y, y ≠ a → y ≠ D.edge a → y ≠ b → y ≠ D.edge b → f (D.edge y).1 = f y.1 := by
    intro y h₁ h₂ h₃ h₄
    have := jump y
    simp [h₁, h₂, h₃, h₄] at this
    linarith
  -- the values lie in one coset of the integers
  have integral : ∀ c, ∃ m : ℤ, f c = f a.1 + m := by
    have step : ∀ y, ∃ m : ℤ, f (D.edge y).1 = f y.1 + m := fun y => by
      refine ⟨-((if y = a then 1 else 0) - (if y = D.edge a then 1 else 0) -
        (if y = b then 1 else 0) + if y = D.edge b then 1 else 0), ?_⟩
      push_cast
      linarith [jump y]
    let S : Setoid (Fin D.numCrossings × Fin 4) :=
      { r := fun x y => ∃ m : ℤ, f y.1 = f x.1 + m
        iseqv := ⟨fun x => ⟨0, by simp⟩, fun ⟨m, hm⟩ => ⟨-m, by push_cast; linarith⟩,
          fun ⟨m, hm⟩ ⟨k, hk⟩ => ⟨m + k, by push_cast; linarith⟩⟩ }
    intro c
    have h : generatedSetoid D.edge D.turn a (c, 0) := hc.rel _ _
    exact (Setoid.eqvGen_le (s := S) (by
      rintro x y (rfl | rfl)
      · exact step x
      · exact ⟨0, by simp [UnorientedDiagram.turn]⟩)) h
  choose m hm using integral
  let side : Fin D.numCrossings → Bool := fun c => decide (Even (m c))
  have flips : ∀ y, side (D.edge y).1 ≠ side y.1 ↔
      y = a ∨ y = D.edge a ∨ y = b ∨ y = D.edge b := by
    intro y
    have hj : (m y.1 : ℝ) - m (D.edge y).1 =
        (if y = a then 1 else 0) - (if y = D.edge a then 1 else 0) - (if y = b then 1 else 0) +
          if y = D.edge b then 1 else 0 := by
      linarith [jump y, hm y.1, hm (D.edge y).1]
    have n₁ := D.edge_ne a
    have n₂ := D.edge_ne b
    have n₃ : D.edge b ≠ a := fun e => hbe (by rw [← e, D.edge_edge])
    by_cases hy : y = a ∨ y = D.edge a ∨ y = b ∨ y = D.edge b
    · simp only [hy, iff_true, side, ne_eq, decide_eq_decide]
      have : m (D.edge y).1 = m y.1 + 1 ∨ m (D.edge y).1 = m y.1 - 1 := by
        rcases hy with rfl | rfl | rfl | rfl
        all_goals
          first
            | left
              apply Int.cast_injective (α := ℝ)
              norm_num [n₁, n₂, n₃, hba, hba.symm, hbe, hbe.symm, n₁.symm, n₂.symm, n₃.symm] at hj ⊢
              linarith
            | right
              apply Int.cast_injective (α := ℝ)
              norm_num [n₁, n₂, n₃, hba, hba.symm, hbe, hbe.symm, n₁.symm, n₂.symm, n₃.symm] at hj ⊢
              linarith
      rcases this with e | e <;> rw [e] <;> by_cases he : Even (m y.1) <;>
        simp [he, parity_simps]
    · simp only [hy, iff_false, ne_eq, not_not, side]
      simp only [not_or] at hy
      have : (m (D.edge y).1 : ℝ) = m y.1 := by
        linarith [stay y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2, hm y.1, hm (D.edge y).1]
      rw [Int.cast_injective this]
  have ha : side a.1 = true := by
    have : (m a.1 : ℝ) = 0 := by linarith [hm a.1]
    simp [side, Int.cast_eq_zero.1 this]
  have hb : side (D.edge b).1 = true := by
    by_contra h
    have hb' : side b.1 = true := by
      have := (flips b).2 (Or.inr (Or.inr (Or.inl rfl)))
      revert h this
      cases side (D.edge b).1 <;> cases side b.1 <;> simp
    have h₀ := add_eq_zero_of_side_edge ha hb' hba flips (TwoEdgeCut.direction D)
      TwoEdgeCut.direction_edge TwoEdgeCut.sum_direction
    rw [← flow (TwoEdgeCut.direction D) TwoEdgeCut.direction_edge TwoEdgeCut.sum_direction] at h₀
    revert h₀
    unfold TwoEdgeCut.direction
    split_ifs <;> norm_num
  refine ⟨⟨side, a, D.edge b, ha, hb, fun e => hbe (by rw [← e, D.edge_edge]), fun z => ?_, ?_,
    ?_⟩⟩
  · rw [flips, D.edge_edge]
    tauto
  · exact D.faceSetoid.trans' hab (.rel _ _ (Or.inl rfl))
  · exact D.faceSetoid.trans' (.rel _ _ (Or.inl (by simp [D.edge_edge])))
      (D.faceSetoid.symm' hab')

end LinkDiagram

end Canon
