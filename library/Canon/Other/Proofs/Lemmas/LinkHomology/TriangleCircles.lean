import Canon.Other.Proofs.Lemmas.LinkHomology.PartTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.SmallCircleTriangle.Blocks
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleModel
import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterIII

/-!
# The circles at the triangle of a third Reidemeister move

The twelve slots at the corners of the triangle, counted anticlockwise if the sliding strand is
over and clockwise if it is under, form one local picture in both diagrams, that of the slid diagram
being read back along the slide. Matching local pictures give corresponding circles.
-/

namespace Canon.LinkHomology.ReidemeisterThreeData

open Equiv (swap)
open Triangle

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The corners of the triangle, in order. -/
def corner (k : Fin 3) : Fin D.numCrossings := lastThreeCrossing M.three_le k

/-- The rotation of the slots at each corner. -/
def base : Fin 3 → Fin 4 := ![M.s - cornerTurn M.s, M.t - cornerTurn M.s, M.u]

/-- The direction in which the local slots run round a corner. -/
def orient (r : Fin 4) : Fin 4 := if (M.s : ℕ) % 2 = 1 then r else -r

/-- The twelve slots at the corners. -/
def localSlot (l : Fin 3 × Fin 4) : Fin D.numCrossings × Fin 4 :=
  (M.corner l.1, M.orient l.2 + M.base l.1)

theorem corner_injective : Function.Injective M.corner := fun i j h => by
  simp only [corner, lastThreeCrossing, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
  exact Fin.ext h

theorem localSlot_injective : Function.Injective M.localSlot := by
  rintro ⟨i, r⟩ ⟨j, r'⟩ h
  simp only [localSlot, Prod.mk.injEq] at h
  obtain rfl := M.corner_injective h.1
  have h2 := add_right_cancel h.2
  unfold orient at h2
  split_ifs at h2
  · rw [h2]
  · rw [neg_injective h2]

theorem base_parity (k : Fin 3) : (M.base k : ℕ) % 2 ≠ (M.s : ℕ) % 2 := by
  have h : ∀ s v : Fin 4, (v : ℕ) % 2 = (s : ℕ) % 2 →
      ((v - cornerTurn s : Fin 4) : ℕ) % 2 ≠ (s : ℕ) % 2 := by decide
  match k with
  | 0 => exact h _ _ rfl
  | 1 => exact h _ _ M.t_parity
  | 2 => exact M.u_parity

theorem localSlot_eq :
    M.localSlot (0, 0) = (M.crossingA, M.s - cornerTurn M.s) ∧
    M.localSlot (0, 1) = (M.crossingA, M.s) ∧
    M.localSlot (0, 2) = (M.crossingA, M.s + cornerTurn M.s) ∧
    M.localSlot (0, 3) = (M.crossingA, M.s + 2) ∧
    M.localSlot (1, 0) = (M.crossingB, M.t - cornerTurn M.s) ∧
    M.localSlot (1, 1) = (M.crossingB, M.t) ∧
    M.localSlot (1, 2) = (M.crossingB, M.t + cornerTurn M.s) ∧
    M.localSlot (1, 3) = (M.crossingB, M.t + 2) ∧
    M.localSlot (2, 0) = (M.crossingC, M.u) ∧
    M.localSlot (2, 1) = (M.crossingC, M.u + cornerTurn M.s) ∧
    M.localSlot (2, 2) = (M.crossingC, M.u + 2) ∧
    M.localSlot (2, 3) = (M.crossingC, M.u - cornerTurn M.s) := by
  have h : ∀ s v : Fin 4, let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
      o 0 + (v - cornerTurn s) = v - cornerTurn s ∧ o 1 + (v - cornerTurn s) = v ∧
      o 2 + (v - cornerTurn s) = v + cornerTurn s ∧ o 3 + (v - cornerTurn s) = v + 2 ∧
      o 0 + v = v ∧ o 1 + v = v + cornerTurn s ∧ o 2 + v = v + 2 ∧
      o 3 + v = v - cornerTurn s := by decide
  obtain ⟨s0, s1, s2, s3, -, -, -, -⟩ := h M.s M.s
  obtain ⟨t0, t1, t2, t3, -, -, -, -⟩ := h M.s M.t
  obtain ⟨-, -, -, -, u0, u1, u2, u3⟩ := h M.s M.u
  exact ⟨Prod.ext rfl s0, Prod.ext rfl s1, Prod.ext rfl s2, Prod.ext rfl s3, Prod.ext rfl t0,
    Prod.ext rfl t1, Prod.ext rfl t2, Prod.ext rfl t3, Prod.ext rfl u0, Prod.ext rfl u1,
    Prod.ext rfl u2, Prod.ext rfl u3⟩

theorem corner_or_not (x : Fin D.numCrossings × Fin 4) :
    (∃ l, M.localSlot l = x) ↔ ∃ k, M.corner k = x.1 := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.1, rfl⟩
  · rintro ⟨k, hk⟩
    have h : ∀ s v b : Fin 4, ∃ r : Fin 4,
        (if (s : ℕ) % 2 = 1 then r else -r) + b = v := by decide
    obtain ⟨r, hr⟩ := h M.s x.2 (M.base k)
    exact ⟨(k, r), Prod.ext hk hr⟩

theorem side_localSlot (l : Fin 3 × Fin 4) (hl : Triangle.side l ≠ l) :
    D.edge (M.localSlot l) = M.localSlot (Triangle.side l) := by
  obtain ⟨e00, e01, -, -, -, e11, e12, -, e20, e21, -, -⟩ := M.localSlot_eq
  have back : ∀ x y, D.edge x = y → D.edge y = x := fun x y h => by rw [← h, D.edge_edge]
  have h1 : D.edge (M.localSlot (0, 1)) = M.localSlot (1, 1) := by rw [e01, e11]; exact M.edge_ab
  have h2 : D.edge (M.localSlot (1, 2)) = M.localSlot (2, 0) := by rw [e12, e20]; exact M.edge_bc
  have h3 : D.edge (M.localSlot (2, 1)) = M.localSlot (0, 0) := by rw [e21, e00]; exact M.edge_ca
  obtain ⟨k, r⟩ := l
  revert hl
  fin_cases k <;> fin_cases r <;> intro hl <;>
    first
    | exact absurd (by decide) hl
    | exact h1
    | exact h2
    | exact h3
    | exact back _ _ h1
    | exact back _ _ h2
    | exact back _ _ h3

/-- The slide of the ends at the corners, read from the corner that the sliding strand is over
at. -/
def slidePerm : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  if (M.s : ℕ) % 2 = 1 then D.triangleSlide M.crossingA M.crossingB M.crossingC M.s M.t M.u
  else D.triangleSlide M.crossingC M.crossingB M.crossingA M.u (M.t + 3) M.s

theorem slidePerm_localSlot (l : Fin 3 × Fin 4) :
    M.slidePerm (M.localSlot l) = M.localSlot (Triangle.slide l) := by
  obtain ⟨e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23⟩ := M.localSlot_eq
  by_cases hs : (M.s : ℕ) % 2 = 1
  · have ht : cornerTurn M.s = 1 := if_pos hs
    have h3 : ∀ v : Fin 4, v - 1 = v + 3 := by decide
    simp only [ht, h3] at e00 e02 e10 e12 e21 e23
    simp only [slidePerm, if_pos hs, UnorientedDiagram.triangleSlide, Triangle.slide,
      Equiv.Perm.mul_apply]
    rw [← e00, ← e01, ← e02, ← e03, ← e10, ← e11, ← e12, ← e13, ← e20, ← e21, ← e22, ← e23]
    simp only [M.localSlot_injective.swap_apply]
  · have ht : cornerTurn M.s = 3 := if_neg hs
    have h1 : ∀ v : Fin 4, v - 3 = v + 1 := by decide
    have h2 : ∀ v : Fin 4, v + 3 + 3 = v + 2 ∧ v + 3 + 2 = v + 1 ∧ v + 3 + 1 = v := by decide
    simp only [ht, h1] at e00 e02 e10 e12 e21 e23
    simp only [slidePerm, if_neg hs, UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply, h2]
    rw [← e00, ← e01, ← e02, ← e03, ← e10, ← e11, ← e12, ← e13, ← e20, ← e21, ← e22, ← e23]
    simp only [M.localSlot_injective.swap_apply]
    refine congrArg M.localSlot ?_
    revert l
    decide

theorem slidePerm_of_not {x : Fin D.numCrossings × Fin 4} (hx : ∀ k, M.corner k ≠ x.1) :
    M.slidePerm x = x := by
  have h : ∀ k r, x ≠ (M.corner k, r) := fun k r e => hx k (e ▸ rfl)
  have ha : ∀ r, x ≠ (M.crossingA, r) := h 0
  have hb : ∀ r, x ≠ (M.crossingB, r) := h 1
  have hc : ∀ r, x ≠ (M.crossingC, r) := h 2
  unfold slidePerm
  split_ifs <;>
    simp [UnorientedDiagram.triangleSlide, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

/-- The map of slots of the slide. -/
def slideEquiv : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
  M.slidePerm.trans
    (((swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)).prodCongr (Equiv.refl _))

theorem slidSlot_eq (x : Fin D.numCrossings × Fin 4) :
    slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x = M.slideEquiv x := by
  simp only [slidSlot, slideEquiv, slidePerm, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply', finCongr_apply, Equiv.refl_apply, crossingA, crossingB, crossingC]
  split_ifs <;> rfl

theorem slidPoint_inl (x : Fin D.numCrossings × Fin 4) :
    M.slidPoint (.inl x) = .inl (M.slideEquiv x) := by
  rw [← M.slidSlot_eq]
  simp only [slidPoint, Sum.elim_inl]

theorem edge_slideEquiv (x : Fin D.numCrossings × Fin 4) :
    D'.edge (M.slideEquiv x) = M.slideEquiv (D.edge x) := by
  rw [← M.slidSlot_eq, ← M.slidSlot_eq, M.edge_eq]

theorem slideEquiv_of_not {x : Fin D.numCrossings × Fin 4} (hx : ∀ k, M.corner k ≠ x.1) :
    M.slideEquiv x = (M.samePlace x.1, x.2) := by
  have h0 : x.1 ≠ M.crossingA := fun e => hx 0 e.symm
  have h1 : x.1 ≠ M.crossingB := fun e => hx 1 e.symm
  simp only [slideEquiv, Equiv.trans_apply, M.slidePerm_of_not hx, Equiv.prodCongr_apply,
    Prod.map_apply', Equiv.swap_apply_of_ne_of_ne h0 h1, finCongr_apply, Equiv.refl_apply,
    samePlace]

theorem slideEquiv_localSlot (l : Fin 3 × Fin 4) :
    M.slideEquiv (M.localSlot l) =
      (M.samePlace (M.corner (swap 0 1 (Triangle.slide l).1)),
        M.orient (Triangle.slide l).2 + M.base (Triangle.slide l).1) := by
  have h : ∀ k, swap M.crossingA M.crossingB (M.corner k) = M.corner (swap 0 1 k) :=
    M.corner_injective.swap_apply 0 1
  simp only [slideEquiv, Equiv.trans_apply, M.slidePerm_localSlot]
  simp only [Equiv.prodCongr_apply, Prod.map_apply', Equiv.trans_apply, Equiv.refl_apply, localSlot,
    finCongr_apply, samePlace, h]

/-- The arcs of a state of the slid diagram, read on the slots of the original one. -/
def pulledPartner (B' : Finset (Fin D'.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  M.slideEquiv.symm (D'.smoothPartner B' (M.slideEquiv x))

theorem pulledPartner_involutive (B' : Finset (Fin D'.numCrossings)) :
    Function.Involutive (M.pulledPartner B') := fun x => by
  simp [pulledPartner, D'.smoothPartner_involutive B' _]

/-- The smoothings at the corners in a state of `D`. -/
def cornerBits (B : Finset (Fin D.numCrossings)) (k : Fin 3) : Bool := decide (M.corner k ∈ B)

/-- The smoothings at the corners in a state of `D'`. -/
def cornerBits' (B' : Finset (Fin D'.numCrossings)) (k : Fin 3) : Bool :=
  decide (M.samePlace (M.corner k) ∈ B')

theorem isLocalPicture (B : Finset (Fin D.numCrossings)) :
    IsLocalPicture D.edge (D.smoothPartner B) M.localSlot Triangle.side
      (pairing (M.cornerBits B)) := by
  refine ⟨M.localSlot_injective, M.side_localSlot, ?_⟩
  rintro ⟨k, r⟩
  have hb : ∀ s r v : Fin 4, (v : ℕ) % 2 ≠ (s : ℕ) % 2 →
      let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
      (![3, 2, 1, 0] (o r + v) : Fin 4) = o (![3, 2, 1, 0] r) + v ∧
      (![1, 0, 3, 2] (o r + v) : Fin 4) = o (![1, 0, 3, 2] r) + v := by decide
  obtain ⟨h₁, h₂⟩ := hb M.s r _ (M.base_parity k)
  by_cases hk : M.corner k ∈ B <;>
    simp [UnorientedDiagram.smoothPartner, localSlot, pairing, cornerBits, hk, orient, h₁, h₂]

theorem isLocalPicture' (B' : Finset (Fin D'.numCrossings)) :
    IsLocalPicture D.edge (M.pulledPartner B') M.localSlot Triangle.side
      (slidPairing (M.cornerBits' B')) := by
  refine ⟨M.localSlot_injective, M.side_localSlot, fun l => ?_⟩
  rw [pulledPartner, Equiv.symm_apply_eq, M.slideEquiv_localSlot, slidPairing,
    M.slideEquiv_localSlot, slide_slide]
  generalize Triangle.slide l = m
  obtain ⟨k, r⟩ := m
  have hb : ∀ s r v : Fin 4, (v : ℕ) % 2 ≠ (s : ℕ) % 2 →
      let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
      (![3, 2, 1, 0] (o r + v) : Fin 4) = o (![3, 2, 1, 0] r) + v ∧
      (![1, 0, 3, 2] (o r + v) : Fin 4) = o (![1, 0, 3, 2] r) + v := by decide
  obtain ⟨h₁, h₂⟩ := hb M.s r _ (M.base_parity k)
  by_cases hk : M.samePlace (M.corner (swap 0 1 k)) ∈ B' <;>
    simp [UnorientedDiagram.smoothPartner, pairing, cornerBits', hk, orient, h₁, h₂]

theorem markedCircle_slide_iff (B' : Finset (Fin D'.numCrossings))
    (x y : Fin D.numCrossings × Fin 4) :
    markedCircle (M.slidPoint (.inl x)) B' = markedCircle (M.slidPoint (.inl y)) B' ↔
      generatedSetoid D.edge (M.pulledPartner B') x y := by
  rw [M.slidPoint_inl, M.slidPoint_inl, markedCircle_inl_eq_iff]
  constructor
  · intro h
    have := generatedSetoid_map (f' := D.edge) (g' := M.pulledPartner B') M.slideEquiv.symm
      (fun z => .rel _ _ (Or.inl (by
        rw [Equiv.eq_symm_apply, ← M.edge_slideEquiv, Equiv.apply_symm_apply])))
      (fun z => .rel _ _ (Or.inr (by simp [pulledPartner]))) h
    simpa using this
  · exact generatedSetoid_map (f' := D'.edge) (g' := D'.smoothPartner B') M.slideEquiv
      (fun z => .rel _ _ (Or.inl (M.edge_slideEquiv z)))
      (fun z => .rel _ _ (Or.inr (by simp [pulledPartner])))

/-- States of the two diagrams that agree away from the triangle. -/
def AgreeOutside (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) : Prop :=
  ∀ c, (∀ k, M.corner k ≠ c) → (M.samePlace c ∈ B' ↔ c ∈ B)

theorem pulledPartner_of_not {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (h : M.AgreeOutside B B')
    (x : Fin D.numCrossings × Fin 4) (hx : ∀ l, M.localSlot l ≠ x) :
    D.smoothPartner B x = M.pulledPartner B' x := by
  have hx' : ∀ k, M.corner k ≠ x.1 := not_exists.1 ((M.corner_or_not x).not.1 (not_exists.2 hx))
  rw [pulledPartner, Equiv.eq_symm_apply, M.slideEquiv_of_not hx',
    M.slideEquiv_of_not (x := D.smoothPartner B x) hx']
  by_cases hB : x.1 ∈ B
  · simp [UnorientedDiagram.smoothPartner, hB, (h _ hx').2 hB]
  · simp [UnorientedDiagram.smoothPartner, hB, mt (h _ hx').1 hB]

/-- A map of the local slots as a map of points. -/
noncomputable def localPoint (ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4) :
    MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram :=
  Sum.map (extendLocal M.localSlot ψ) id

theorem rel_of_match {g₁ g₂ ψ χ : Fin 3 × Fin 4 → Fin 3 × Fin 4}
    (hg₁ : Function.Involutive g₁) (hg₂ : Function.Involutive g₂) (h : Match g₁ g₂ ψ χ) :
    (∀ l m, generatedSetoid Triangle.side g₁ l m →
      generatedSetoid Triangle.side g₂ (ψ l) (ψ m)) ∧
    (∀ l m, generatedSetoid Triangle.side g₂ l m →
      generatedSetoid Triangle.side g₁ (χ l) (χ m)) ∧
    ∀ l, generatedSetoid Triangle.side g₁ (χ (ψ l)) l := by
  have m₁ := onCircle_iff hg₁
  have m₂ := onCircle_iff hg₂
  refine ⟨fun l m hlm => generatedSetoid_map ψ (fun x => (m₂ _ _).1 (h.2 x).1)
    (fun x => (m₂ _ _).1 (h.2 x).2.1) hlm,
    fun l m hlm => generatedSetoid_map χ (fun x => (m₁ _ _).1 (h.2 x).2.2.1)
      (fun x => (m₁ _ _).1 (h.2 x).2.2.2.1) hlm,
    fun l => (m₁ _ _).1 (h.2 l).2.2.2.2⟩

/-- Matching resolutions of the two triangles give corresponding circles. -/
theorem circlesAgree_slid {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    {ψ χ : Fin 3 × Fin 4 → Fin 3 × Fin 4} (ho : M.AgreeOutside B B')
    (h : Match (pairing (M.cornerBits B)) (slidPairing (M.cornerBits' B')) ψ χ) :
    CirclesAgree (M.slidPoint ∘ M.localPoint ψ) B B' := by
  obtain ⟨h₁, h₂, h₃⟩ := rel_of_match (pairing_involutive _) (slidPairing_involutive _) h
  rintro (x | i) (y | j)
  · simp only [Function.comp_apply, localPoint, Sum.map_inl, M.markedCircle_slide_iff,
      markedCircle_inl_eq_iff]
    exact (rel_iff_extendLocal (M.isLocalPicture B) (M.isLocalPicture' B') D.edge_edge
      (M.pulledPartner_of_not ho) (D.smoothPartner_involutive B) (M.pulledPartner_involutive B')
      Triangle.side_side (fun l hl => (h.1 l hl).1) (fun l hl => (h.1 l hl).2) h₁ h₂ h₃).symm
  · simp [localPoint, slidPoint, markedCircle, UnorientedDiagram.circleThrough]
  · simp [localPoint, slidPoint, markedCircle, UnorientedDiagram.circleThrough]
  · simp [localPoint, slidPoint, markedCircle]

/-- A point whose image is on the circle of a given point in every slid state in which the local
circles are covered by the local map. -/
theorem exists_point_of_cover (ψ χ : Fin 3 × Fin 4 → Fin 3 × Fin 4)
    (q : MarkedPoint D'.toUnorientedDiagram) :
    ∃ p, ∀ B' : Finset (Fin D'.numCrossings),
      (∀ l, OnCircle (slidPairing (M.cornerBits' B')) l (ψ (χ l))) →
      markedCircle q B' = markedCircle ((M.slidPoint ∘ M.localPoint ψ) p) B' := by
  rcases q with y | j
  · obtain ⟨x, rfl⟩ := M.slideEquiv.surjective y
    rw [← M.slidPoint_inl]
    by_cases hx : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := hx
      refine ⟨.inl (M.localSlot (χ l)), fun B' hc => ?_⟩
      simp only [Function.comp_apply, localPoint, Sum.map_inl, M.markedCircle_slide_iff,
        extendLocal_apply M.localSlot_injective]
      exact (M.isLocalPicture' B').rel
        ((onCircle_iff (slidPairing_involutive _) _ _).1 (hc l))
    · refine ⟨.inl x, fun B' _ => ?_⟩
      simp [localPoint, extendLocal_of_not ψ fun l hl => hx ⟨l, hl⟩]
  · refine ⟨.inr (Fin.cast M.numFreeCircles_eq.symm j), fun B' _ => ?_⟩
    simp [localPoint, slidPoint]

theorem slideEquiv_slide (k : Fin 3) (r : Fin 4) :
    M.slideEquiv (M.localSlot (Triangle.slide (k, r))) =
      (M.samePlace (M.corner (swap 0 1 k)), M.orient r + M.base k) := by
  rw [M.slideEquiv_localSlot, slide_slide]

theorem samePlace_injective : Function.Injective M.samePlace := Fin.cast_injective M.numCrossings_eq

theorem val_corner (k : Fin 3) : (M.corner k : ℕ) = D.numCrossings - 3 + k := rfl

theorem lt_corner {x : Fin D.numCrossings} (hx : ∀ k, M.corner k ≠ x) (k : Fin 3) :
    x < M.corner k := by
  have h : ∀ j, (M.corner j : ℕ) ≠ x := fun j e => hx j (Fin.ext e)
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [val_corner, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [Fin.lt_def, val_corner]
  have := x.isLt
  have := M.three_le
  omega

theorem corner_lt_corner {j k : Fin 3} (h : j < k) : M.corner j < M.corner k := by
  rw [Fin.lt_def, val_corner, val_corner]
  have : (j : ℕ) < k := h
  omega

/-- The slots `0` and `2` at a corner are opposite local slots. -/
theorem exists_even_slots (k : Fin 3) :
    ∃ r : Fin 4, (M.corner k, (0 : Fin 4)) = M.localSlot (k, r) ∧
      (M.corner k, (2 : Fin 4)) = M.localSlot (k, r + 2) := by
  have h : ∀ s v : Fin 4, ∃ r : Fin 4,
      let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
      0 = o r + v ∧ 2 = o (r + 2) + v := by decide
  obtain ⟨r, h0, h2⟩ := h M.s (M.base k)
  exact ⟨r, Prod.ext rfl h0, Prod.ext rfl h2⟩

theorem cornerBits_eq (B : Finset (Fin D.numCrossings)) : M.cornerBits B = bits
    (decide (M.crossingA ∈ B)) (decide (M.crossingB ∈ B)) (decide (M.crossingC ∈ B)) :=
  funext fun k => by fin_cases k <;> rfl

theorem cornerBits'_eq (B' : Finset (Fin D'.numCrossings)) : M.cornerBits' B' = bits
    (decide (M.samePlace M.crossingA ∈ B')) (decide (M.samePlace M.crossingB ∈ B'))
    (decide (M.samePlace M.crossingC ∈ B')) :=
  funext fun k => by fin_cases k <;> rfl

/-- A point on one of the sides of the triangle of `D`. -/
def IsSidePoint (u : MarkedPoint D.toUnorientedDiagram) : Prop :=
  ∃ l, Triangle.side l ≠ l ∧ u = .inl (M.localSlot l)

theorem isSidePoint_inl_iff (l : Fin 3 × Fin 4) :
    M.IsSidePoint (.inl (M.localSlot l)) ↔ Triangle.side l ≠ l :=
  ⟨fun ⟨_, hm, e⟩ => M.localSlot_injective (Sum.inl.inj e) ▸ hm, fun h => ⟨l, h, rfl⟩⟩

theorem markedCircle_sides {B : Finset (Fin D.numCrossings)}
    (hB : M.cornerBits B = bits false true false) (u : MarkedPoint D.toUnorientedDiagram) :
    markedCircle u B = markedCircle (.inl (M.localSlot (1, 1))) B ↔ M.IsSidePoint u := by
  have hP := M.isLocalPicture B
  rw [hB] at hP
  have hcl := onCircle_iff (pairing_involutive (bits false true false))
  constructor
  · intro h
    rcases u with x | i
    · rw [markedCircle_inl_eq_iff] at h
      have hiff := hP.mem_loop_iff D.edge_edge (D.smoothPartner_involutive B)
        (S := {l | Triangle.side l ≠ l})
        (fun l hl => ⟨hl, side_side l hl⟩)
        (fun l hl => (mem_small _).1 ((hcl _ _).2
          (.trans _ _ _ ((hcl _ _).1 ((mem_small l).2 hl)) (.rel _ _ (Or.inr rfl))))) h
      obtain ⟨l, hl, rfl⟩ := hiff.2 ⟨(1, 1), by decide, rfl⟩
      exact ⟨l, hl, rfl⟩
    · exact absurd h (markedCircle_inr_ne_inl _ _ _)
  · rintro ⟨l, hl, rfl⟩
    exact ((markedCircle_inl_eq_iff B).2 (hP.rel ((hcl _ _).1 ((mem_small l).2 hl)))).symm

/-- The small circle of `D` and the three crossings. -/
def smallCircle : SmallCircleTriangle D.toUnorientedDiagram where
  p := M.crossingB
  q := M.crossingA
  r := M.crossingC
  small := .inl (M.crossingB, M.t)
  inner := M.IsSidePoint
  p_ne_q := M.corner_injective.ne (a₁ := 1) (a₂ := 0) (by decide)
  p_lt_r := M.corner_lt_corner (j := 1) (k := 2) (by decide)
  q_lt_r := M.corner_lt_corner (j := 0) (k := 2) (by decide)
  old_lt x hb ha hc := by
    have hx : ∀ k, M.corner k ≠ x := fun k e => by
      fin_cases k
      exacts [ha e.symm, hb e.symm, hc e.symm]
    exact ⟨M.lt_corner hx 1, M.lt_corner hx 0⟩
  markedCircle_small B hb ha hc u := by
    rw [← M.localSlot_eq.2.2.2.2.2.1]
    exact M.markedCircle_sides (by simp [M.cornerBits_eq, ha, hb, hc]) u
  old_not_inner x i := by
    rintro ⟨⟨k, r⟩, -, e⟩
    obtain rfl : x = M.corner k := congrArg Prod.fst (Sum.inl.inj e)
    fin_cases k
    exacts [Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)]
  corner x hx := by
    obtain ⟨k, rfl⟩ : ∃ k, M.corner k = x := by
      rcases hx with rfl | rfl | rfl
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨r, h0, h2⟩ := M.exists_even_slots k
    rw [h0, h2, M.isSidePoint_inl_iff, M.isSidePoint_inl_iff, not_not]
    exact (inner_slots k r).1

/-- A point on one of the sides of the slid triangle. -/
def IsSlidSidePoint (u : MarkedPoint D'.toUnorientedDiagram) : Prop :=
  ∃ l, Triangle.side l ≠ l ∧ u = M.slidPoint (.inl (M.localSlot l))

theorem isSlidSidePoint_inl_iff (l : Fin 3 × Fin 4) :
    M.IsSlidSidePoint (M.slidPoint (.inl (M.localSlot l))) ↔ Triangle.side l ≠ l := by
  refine ⟨fun ⟨m, hm, e⟩ => ?_, fun h => ⟨l, h, rfl⟩⟩
  rw [M.slidPoint_inl, M.slidPoint_inl] at e
  exact M.localSlot_injective (M.slideEquiv.injective (Sum.inl.inj e)) ▸ hm

theorem markedCircle_slid_sides {B' : Finset (Fin D'.numCrossings)}
    (hB : M.cornerBits' B' = bits true false false) (u : MarkedPoint D'.toUnorientedDiagram) :
    markedCircle u B' = markedCircle (M.slidPoint (.inl (M.localSlot (1, 1)))) B' ↔
      M.IsSlidSidePoint u := by
  have hP := M.isLocalPicture' B'
  rw [hB] at hP
  have hcl := onCircle_iff (slidPairing_involutive (bits true false false))
  constructor
  · intro h
    rcases u with y | i
    · obtain ⟨x, rfl⟩ := M.slideEquiv.surjective y
      rw [← M.slidPoint_inl, M.markedCircle_slide_iff] at h
      have hiff := hP.mem_loop_iff D.edge_edge (M.pulledPartner_involutive B')
        (S := {l | Triangle.side l ≠ l})
        (fun l hl => ⟨hl, side_side l hl⟩)
        (fun l hl => (mem_small_slid _).1 ((hcl _ _).2
          (.trans _ _ _ ((hcl _ _).1 ((mem_small_slid l).2 hl)) (.rel _ _ (Or.inr rfl))))) h
      obtain ⟨l, hl, rfl⟩ := hiff.2 ⟨(1, 1), by decide, rfl⟩
      exact ⟨l, hl, (M.slidPoint_inl _).symm⟩
    · rw [M.slidPoint_inl] at h
      exact absurd h (markedCircle_inr_ne_inl _ _ _)
  · rintro ⟨l, hl, rfl⟩
    exact ((M.markedCircle_slide_iff B' _ _).2
      (hP.rel ((hcl _ _).1 ((mem_small_slid l).2 hl)))).symm

/-- The small circle of `D'` and the three crossings. -/
def slidSmallCircle : SmallCircleTriangle D'.toUnorientedDiagram where
  p := M.samePlace M.crossingA
  q := M.samePlace M.crossingB
  r := M.samePlace M.crossingC
  small := M.slidPoint (.inl (M.crossingB, M.t))
  inner := M.IsSlidSidePoint
  p_ne_q := M.samePlace_injective.ne (M.corner_injective.ne (a₁ := 0) (a₂ := 1) (by decide))
  p_lt_r := M.corner_lt_corner (j := 0) (k := 2) (by decide)
  q_lt_r := M.corner_lt_corner (j := 1) (k := 2) (by decide)
  old_lt y ha hb hc := by
    obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
    have hx : ∀ k, M.corner k ≠ x := fun k e => by
      fin_cases k
      exacts [ha (congrArg _ e.symm), hb (congrArg _ e.symm), hc (congrArg _ e.symm)]
    exact ⟨M.lt_corner hx 0, M.lt_corner hx 1⟩
  markedCircle_small B ha hb hc u := by
    rw [← M.localSlot_eq.2.2.2.2.2.1]
    exact M.markedCircle_slid_sides (by simp [M.cornerBits'_eq, ha, hb, hc]) u
  old_not_inner x i := by
    rintro ⟨l, -, e⟩
    rw [M.slidPoint_inl, M.slideEquiv_localSlot] at e
    obtain rfl := congrArg Prod.fst (Sum.inl.inj e)
    generalize swap 0 1 (Triangle.slide l).1 = k
    fin_cases k
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  corner x hx := by
    obtain ⟨k, rfl⟩ : ∃ k, M.samePlace (M.corner (swap 0 1 k)) = x := by
      rcases hx with rfl | rfl | rfl
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨r, h0, h2⟩ := M.exists_even_slots k
    have e : ∀ i r', (M.corner k, i) = M.localSlot (k, r') →
        (M.samePlace (M.corner (swap 0 1 k)), i) =
          M.slideEquiv (M.localSlot (Triangle.slide (k, r'))) := fun i r' h => by
      rw [M.slideEquiv_slide]
      exact Prod.ext rfl (Prod.mk.inj h).2
    rw [e _ _ h0, e _ _ h2, ← M.slidPoint_inl, ← M.slidPoint_inl, M.isSlidSidePoint_inl_iff,
      M.isSlidSidePoint_inl_iff, not_not]
    exact (inner_slots k r).2

theorem smallCircle_crossings :
    M.smallCircle.crossings = {M.crossingA, M.crossingB, M.crossingC} :=
  Finset.insert_comm _ _ _

theorem bigonPoint_eq : M.bigonPoint = M.slidPoint ∘ M.localPoint Triangle.bigon := by
  obtain ⟨e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23⟩ := M.localSlot_eq
  funext p
  rcases p with x | i
  · simp only [bigonPoint, Sum.elim_inl, Function.comp_apply, localPoint, Sum.map_inl]
    refine congrArg (fun z => M.slidPoint (.inl z)) ?_
    by_cases hx : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [extendLocal_apply M.localSlot_injective, ← e00, ← e01, ← e02, ← e03, ← e11, ← e12,
        ← e20, ← e21]
      simp only [List.mem_cons, List.not_mem_nil, or_false, M.localSlot_injective.eq_iff,
        ← apply_ite M.localSlot]
      revert l
      decide
    · rw [extendLocal_of_not _ fun l hl => hx ⟨l, hl⟩]
      have hne : ∀ l, x ≠ M.localSlot l := fun l hl => hx ⟨l, hl.symm⟩
      simp [← e01, ← e11, ← e12, ← e20, ← e21, ← e00, hne]
  · rfl

theorem isotopyPoint_eq : M.isotopyPoint = M.slidPoint ∘ M.localPoint Triangle.isotopy := by
  obtain ⟨e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23⟩ := M.localSlot_eq
  funext p
  rcases p with x | i
  · simp only [isotopyPoint, Sum.elim_inl, Function.comp_apply, localPoint, Sum.map_inl]
    refine congrArg (fun z => M.slidPoint (.inl z)) ?_
    by_cases hx : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [extendLocal_apply M.localSlot_injective, ← e00, ← e12, ← e20, ← e21, ← e22, ← e23]
      simp only [List.mem_cons, List.not_mem_nil, or_false, M.localSlot_injective.eq_iff,
        ← apply_ite M.localSlot]
      revert l
      decide
    · rw [extendLocal_of_not _ fun l hl => hx ⟨l, hl⟩]
      have hne : ∀ l, x ≠ M.localSlot l := fun l hl => hx ⟨l, hl.symm⟩
      simp [← e00, ← e12, ← e20, ← e21, hne]
  · rfl

/-- A slot `0` or `2` at a corner and its image, up to the circles of a slid state. -/
theorem exists_slots {k k' : Fin 3} {δ : Fin 4} (hδ : δ = 0 ∨ δ = 2)
    {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4} :
    ∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) ∧
      ∀ B' : Finset (Fin D'.numCrossings),
        (∀ r : Fin 4, OnCircle (slidPairing (M.cornerBits' B'))
          (Triangle.slide (k', r + δ)) (ψ (k, r))) →
        markedCircle ((M.slidPoint ∘ M.localPoint ψ) (.inl (M.corner k, 0))) B' =
            markedCircle (.inl (M.samePlace (M.corner (swap 0 1 k')), i)) B' ∧
          markedCircle ((M.slidPoint ∘ M.localPoint ψ) (.inl (M.corner k, 2))) B' =
            markedCircle (.inl (M.samePlace (M.corner (swap 0 1 k')), j)) B' := by
  obtain ⟨r₀, h0, h2⟩ := M.exists_even_slots k
  refine ⟨M.orient (r₀ + δ) + M.base k', M.orient (r₀ + 2 + δ) + M.base k', ?_, fun B' hB => ?_⟩
  · have h : ∀ s v v' r d : Fin 4, (v : ℕ) % 2 ≠ (s : ℕ) % 2 → (v' : ℕ) % 2 ≠ (s : ℕ) % 2 →
        (d = 0 ∨ d = 2) →
        let o := fun r : Fin 4 => if (s : ℕ) % 2 = 1 then r else -r
        0 = o r + v → (o (r + d) + v' = 0 ∧ o (r + 2 + d) + v' = 2 ∨
          o (r + d) + v' = 2 ∧ o (r + 2 + d) + v' = 0) := by decide
    exact h M.s _ _ r₀ δ (M.base_parity k) (M.base_parity k') hδ (Prod.mk.inj h0).2
  have key : ∀ r,
      markedCircle ((M.slidPoint ∘ M.localPoint ψ) (.inl (M.localSlot (k, r)))) B' =
        markedCircle (.inl (M.samePlace (M.corner (swap 0 1 k')), M.orient (r + δ) + M.base k'))
          B' := by
    intro r
    rw [← M.slideEquiv_slide k' (r + δ), ← M.slidPoint_inl]
    simp only [Function.comp_apply, localPoint, Sum.map_inl, M.markedCircle_slide_iff,
      extendLocal_apply M.localSlot_injective]
    exact .symm _ _ ((M.isLocalPicture' B').rel
      ((onCircle_iff (slidPairing_involutive _) _ _).1 (hB r)))
  rw [h0, h2]
  exact ⟨key _, key _⟩

/-- The corners read from the one that the sliding strand leaves over: `a`, `b`, `c` if it is over,
`c`, `b`, `a` if it is under. -/
theorem isTriangle_cases :
    ((M.s : ℕ) % 2 = 1 ∧ (M.u : ℕ) % 2 = 0 ∧
      D.IsTriangle M.crossingA M.crossingB M.crossingC M.s M.t M.u) ∨
    ((M.s : ℕ) % 2 = 0 ∧
      D.IsTriangle M.crossingC M.crossingB M.crossingA M.u (M.t + 3) M.s) := by
  have hne : ∀ i j, i ≠ j → M.corner i ≠ M.corner j := fun i j => M.corner_injective.ne
  have back : ∀ x y, D.edge x = y → D.edge y = x := fun x y h => by rw [← h, D.edge_edge]
  have hu := M.u_parity
  have htp := M.t_parity
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  · have ht : cornerTurn M.s = 3 := if_neg (by omega)
    have h2 : ∀ v : Fin 4, v + 3 + 1 = v ∧ v - 3 = v + 1 := by decide
    have hp : ((M.t + 3 : Fin 4) : ℕ) % 2 = 1 :=
      (by decide : ∀ t : Fin 4, (t : ℕ) % 2 = 0 → ((t + 3 : Fin 4) : ℕ) % 2 = 1) _ (htp.trans hs)
    have e1 := M.edge_bc
    have e3 := M.edge_ca
    rw [ht] at e1 e3
    rw [(h2 M.s).2] at e3
    refine Or.inr ⟨hs, hne 2 1 (by decide), hne 1 0 (by decide), hne 0 2 (by decide),
      back _ _ e1, ?_, back _ _ e3, by omega, hp⟩
    rw [(h2 M.t).1]
    exact back _ _ M.edge_ab
  · have ht : cornerTurn M.s = 1 := if_pos hs
    have e1 := M.edge_bc
    have e3 := M.edge_ca
    rw [ht] at e1 e3
    rw [(by decide : ∀ v : Fin 4, v - 1 = v + 3) M.s] at e3
    exact Or.inl ⟨hs, by omega, hne 0 1 (by decide), hne 1 2 (by decide), hne 2 0 (by decide),
      M.edge_ab, e1, e3, hs, htp.trans hs⟩

include M in
/-- The diagrams of a move in standard position differ by a third Reidemeister move. -/
theorem isReidemeisterThree : D.IsReidemeisterThree D' := by
  have hedge : ∀ x, Prod.map ((swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)) id
      (M.slidePerm (D.edge x)) = D'.edge (Prod.map
        ((swap M.crossingA M.crossingB).trans (finCongr M.numCrossings_eq)) id (M.slidePerm x)) :=
    fun x => (M.edge_slideEquiv x).symm
  refine ⟨M.numFreeCircles_eq.symm, ?_⟩
  rcases M.isTriangle_cases with ⟨hs, -, h⟩ | ⟨hs, h⟩
  · simp only [slidePerm, if_pos hs] at hedge
    exact ⟨_, _, _, _, _, _, _, h, M.isPositive_eq, hedge⟩
  · simp only [slidePerm, if_neg (show ¬ (M.s : ℕ) % 2 = 1 by omega)] at hedge
    exact ⟨_, _, _, _, _, _, _, h, M.isPositive_eq, hedge⟩

end Canon.LinkHomology.ReidemeisterThreeData
