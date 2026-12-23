import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveTwin

/-!
# Third moves of twins that turn the slots

A twin turns the slots if the slot of the twin at the place of a slot is turned by an amount that
depends on the crossing alone, and the edges correspond. If both sides of a third move turn the
slots, oddly at the corners `a` and `b` and evenly at `c`, the triangle becomes its reflection: the
sliding strand changes between over and under and runs from `b` to `a`, so with these two corners
in the other order there is a third move between the twins, with the same slide.

## Main definitions

* `LinkHomology.Twin.IsTurning`;
* `LinkHomology.Triangle.reflect`: the reflection of the slots at a triangle.

## Main results

* `LinkHomology.Twin.IsTurning.mirror`;
* `LinkHomology.Twin.IsTurning.exists_isThreeStep`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram

/-- The reflection of the slots at a triangle that exchanges the first two corners. -/
def Triangle.reflect (l : Fin 3 × Fin 4) : Fin 3 × Fin 4 :=
  (Equiv.swap 0 1 l.1, ![2, 2, 1] l.1 - l.2)

theorem Triangle.reflect_reflect : ∀ l, Triangle.reflect (Triangle.reflect l) = l := by decide

theorem Triangle.reflect_slide :
    ∀ l, Triangle.slide (Triangle.reflect l) = Triangle.reflect (Triangle.slide l) := by decide

theorem Triangle.reflect_side :
    ∀ l, Triangle.side (Triangle.reflect l) = Triangle.reflect (Triangle.side l) := by decide

/-- Reflected, the turned slots at a corner of the sliding strand are those at a corner whose
side starts at the turned slot. -/
theorem Triangle.turned_slot_strand : ∀ s v k r : Fin 4,
    (if (s : ℕ) % 2 = 1 then 2 - r else -(2 - r)) + (v - cornerTurn s) + k =
      ![v + k - -cornerTurn s, v + k, v + k + -cornerTurn s, v + k + 2] r := by decide

/-- Reflected, the turned slots at the third corner start at the next slot. -/
theorem Triangle.turned_slot_kept : ∀ s v k r : Fin 4,
    (if (s : ℕ) % 2 = 1 then 1 - r else -(1 - r)) + v + k =
      ![v + cornerTurn s + k, v + cornerTurn s + k + -cornerTurn s,
        v + cornerTurn s + k + 2, v + cornerTurn s + k - -cornerTurn s] r := by decide

/-- An odd turn exchanges over and under. -/
theorem cornerTurn_add_of_odd : ∀ s v k : Fin 4, (v : ℕ) % 2 = (s : ℕ) % 2 → (k : ℕ) % 2 = 1 →
    cornerTurn (v + k) = -cornerTurn s := by decide

namespace Twin

variable {D D' E E' : LinkDiagram}

/-- The slots of the twin are those of the diagram, turned crossing by crossing, and the edges
correspond. -/
structure IsTurning (τ : Twin D E) (k : Fin D.numCrossings → Fin 4) : Prop where
  /-- The free circles are as many. -/
  numFreeCircles_eq : D.numFreeCircles = E.numFreeCircles
  /-- A slot goes to the turned one. -/
  point_inl : ∀ x, τ.point (.inl x) = .inl (τ.crossing x.1, x.2 + k x.1)
  /-- A free circle goes to that of the same number. -/
  point_inr : ∀ i, τ.point (.inr i) = .inr (Fin.cast numFreeCircles_eq i)
  /-- The edges correspond. -/
  edge_eq : ∀ x : Fin D.numCrossings × Fin 4,
    E.edge (τ.crossing x.1, x.2 + k x.1) = (τ.crossing (D.edge x).1, (D.edge x).2 + k (D.edge x).1)

variable {τ : Twin D E} {k : Fin D.numCrossings → Fin 4}

/-- A mirror twin turns the slots by the two shifts and the turns of the twin. -/
theorem IsTurning.mirror (h : τ.IsTurning k) :
    τ.mirror.IsTurning fun c : Fin D.numCrossings =>
      mirrorShift D c + k c - mirrorShift E (τ.crossing c) where
  numFreeCircles_eq := h.numFreeCircles_eq
  point_inl := fun (x : Fin D.numCrossings × Fin 4) => by
    show Sum.map (E.rotateSlots (mirrorShift E)).symm id
      (τ.point (.inl (x.1, x.2 + mirrorShift D x.1))) = _
    rw [h.point_inl]
    refine congrArg Sum.inl (Prod.ext rfl ?_)
    show x.2 + mirrorShift D x.1 + k x.1 - mirrorShift E (τ.crossing x.1) = x.2 + _
    abel
  point_inr := fun (i : Fin D.numFreeCircles) => by
    show Sum.map (E.rotateSlots (mirrorShift E)).symm id (τ.point (.inr i)) = _
    rw [h.point_inr]
    rfl
  edge_eq := fun (x : Fin D.numCrossings × Fin 4) => by
    have e := h.edge_eq (x.1, x.2 + mirrorShift D x.1)
    show (E.rotateSlots (mirrorShift E)).symm (E.edge (τ.crossing x.1,
        x.2 + (mirrorShift D x.1 + k x.1 - mirrorShift E (τ.crossing x.1)) +
          mirrorShift E (τ.crossing x.1))) = _
    rw [show x.2 + (mirrorShift D x.1 + k x.1 - mirrorShift E (τ.crossing x.1)) +
      mirrorShift E (τ.crossing x.1) = x.2 + mirrorShift D x.1 + k x.1 by abel, e]
    set y := D.edge (x.1, x.2 + mirrorShift D x.1)
    refine Prod.ext rfl ?_
    show y.2 + k y.1 - mirrorShift E (τ.crossing y.1) =
      y.2 - mirrorShift D y.1 + (mirrorShift D y.1 + k y.1 - mirrorShift E (τ.crossing y.1))
    abel

/-- **Twins of a third move that turn the slots oddly at `a` and `b` and evenly at `c` have a
third move with `a` and `b` in the other order.** -/
theorem IsTurning.exists_isThreeStep {τ' : Twin D' E'} {k' : Fin D'.numCrossings → Fin 4}
    (h : τ.IsTurning k) (h' : τ'.IsTurning k') (M : ReidemeisterThreeData D D')
    (hk : ∀ x, k' (M.samePlace x) = k (Equiv.swap M.crossingA M.crossingB x))
    (hka : (k M.crossingA : ℕ) % 2 = 1) (hkb : (k M.crossingB : ℕ) % 2 = 1)
    (hkc : (k M.crossingC : ℕ) % 2 = 0) (h3 : 3 ≤ E.numCrossings)
    (hA : τ.crossing M.crossingA = lastThreeCrossing h3 1)
    (hB : τ.crossing M.crossingB = lastThreeCrossing h3 0)
    (hC : τ.crossing M.crossingC = lastThreeCrossing h3 2)
    (hplace : ∀ x, (τ'.crossing (M.samePlace x) : ℕ) = τ.crossing x)
    (ha : M.crossingA ∈ τ.arc) (hb : M.crossingB ∈ τ.arc) (hc : M.crossingC ∉ τ.arc)
    (harc : ∀ x, M.samePlace x ∈ τ'.arc ↔ x ∈ τ.arc)
    (hodd : ∀ x ∈ τ.arc, τ'.odd (M.samePlace x) = τ.odd x)
    (hne : τ.odd M.crossingA ≠ τ.odd M.crossingB) :
    ∃ M₂ : ReidemeisterThreeData E E', IsThreeStep τ τ' M M₂ := by
  have hn : E.numCrossings = E'.numCrossings :=
    Fin.equiv_iff_eq.1 ⟨τ.crossing.symm.trans ((finCongr M.numCrossings_eq).trans τ'.crossing)⟩
  have hf : E.numFreeCircles = E'.numFreeCircles :=
    h.numFreeCircles_eq.symm.trans (M.numFreeCircles_eq.trans h'.numFreeCircles_eq)
  have hcast : ∀ x, Fin.cast hn (τ.crossing x) = τ'.crossing (M.samePlace x) := fun x =>
    Fin.ext (hplace x).symm
  let σ : Fin D.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4 := fun x =>
    (τ.crossing x.1, x.2 + k x.1)
  let σ' : Fin D'.numCrossings × Fin 4 → Fin E'.numCrossings × Fin 4 := fun x =>
    (τ'.crossing x.1, x.2 + k' x.1)
  have hσ : Function.Injective σ := fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have e₃ : x.1 = y.1 := τ.crossing.injective e₁
    rw [e₃] at e₂
    exact Prod.ext e₃ (add_right_cancel e₂)
  have hσs : Function.Surjective σ := fun y =>
    ⟨(τ.crossing.symm y.1, y.2 - k (τ.crossing.symm y.1)), by simp [σ]⟩
  set ct := cornerTurn M.s with hct
  set s₂ := M.t + k M.crossingB with hs₂
  set t₂ := M.s + k M.crossingA with ht₂
  set u₂ := M.u + ct + k M.crossingC with hu₂
  have hct₂ : cornerTurn s₂ = -ct := cornerTurn_add_of_odd _ _ _ M.t_parity hkb
  let g : Fin 3 × Fin 4 → Fin E.numCrossings × Fin 4 := fun l =>
    σ (M.localSlot (Triangle.reflect l))
  have hg : Function.Injective g := hσ.comp (M.localSlot_injective.comp fun x y e => by
    rw [← Triangle.reflect_reflect x, e, Triangle.reflect_reflect])
  obtain ⟨g00, g01, g02, g03, g10, g11, g12, g13, g20, g21, g22, g23⟩ :
      g (0, 0) = (lastThreeCrossing h3 0, s₂ - -ct) ∧ g (0, 1) = (lastThreeCrossing h3 0, s₂) ∧
      g (0, 2) = (lastThreeCrossing h3 0, s₂ + -ct) ∧ g (0, 3) = (lastThreeCrossing h3 0, s₂ + 2) ∧
      g (1, 0) = (lastThreeCrossing h3 1, t₂ - -ct) ∧ g (1, 1) = (lastThreeCrossing h3 1, t₂) ∧
      g (1, 2) = (lastThreeCrossing h3 1, t₂ + -ct) ∧ g (1, 3) = (lastThreeCrossing h3 1, t₂ + 2) ∧
      g (2, 0) = (lastThreeCrossing h3 2, u₂) ∧ g (2, 1) = (lastThreeCrossing h3 2, u₂ + -ct) ∧
      g (2, 2) = (lastThreeCrossing h3 2, u₂ + 2) ∧
      g (2, 3) = (lastThreeCrossing h3 2, u₂ - -ct) := by
    have q := Triangle.turned_slot_strand M.s
    have q' := Triangle.turned_slot_kept M.s M.u (k M.crossingC)
    exact ⟨Prod.ext hB (q M.t (k M.crossingB) 0), Prod.ext hB (q M.t (k M.crossingB) 1),
      Prod.ext hB (q M.t (k M.crossingB) 2), Prod.ext hB (q M.t (k M.crossingB) 3),
      Prod.ext hA (q M.s (k M.crossingA) 0), Prod.ext hA (q M.s (k M.crossingA) 1),
      Prod.ext hA (q M.s (k M.crossingA) 2), Prod.ext hA (q M.s (k M.crossingA) 3),
      Prod.ext hC (q' 0), Prod.ext hC (q' 1), Prod.ext hC (q' 2), Prod.ext hC (q' 3)⟩
  have hside : ∀ l, Triangle.side l ≠ l → E.edge (g l) = g (Triangle.side l) := fun l hl => by
    have e := M.side_localSlot (Triangle.reflect l) (by
      rw [Triangle.reflect_side]
      exact fun e => hl (by rw [← Triangle.reflect_reflect (Triangle.side l), e,
        Triangle.reflect_reflect]))
    rw [Triangle.reflect_side] at e
    show E.edge (σ _) = σ _
    rw [← e]
    exact h.edge_eq _
  have hpar : (s₂ : ℕ) % 2 ≠ (M.s : ℕ) % 2 ∧ (t₂ : ℕ) % 2 = (s₂ : ℕ) % 2 ∧
      (u₂ : ℕ) % 2 ≠ (s₂ : ℕ) % 2 := by
    have key : ∀ s t u a b c : Fin 4, (t : ℕ) % 2 = (s : ℕ) % 2 → (u : ℕ) % 2 ≠ (s : ℕ) % 2 →
        (a : ℕ) % 2 = 1 → (b : ℕ) % 2 = 1 → (c : ℕ) % 2 = 0 →
        ((t + b : Fin 4) : ℕ) % 2 ≠ (s : ℕ) % 2 ∧
          ((s + a : Fin 4) : ℕ) % 2 = ((t + b : Fin 4) : ℕ) % 2 ∧
          ((u + cornerTurn s + c : Fin 4) : ℕ) % 2 ≠ ((t + b : Fin 4) : ℕ) % 2 := by decide
    exact key _ _ _ _ _ _ M.t_parity M.u_parity hka hkb hkc
  have hswap : ∀ x, Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (τ.crossing x) =
      τ.crossing (Equiv.swap M.crossingA M.crossingB x) := fun x => by
    rw [τ.crossing.injective.map_swap, hA, hB, Equiv.swap_comm]
  have hslide : ∀ x,
      slidSlot hn h3 s₂ t₂ u₂ (σ x) = σ' (M.slideEquiv x) := fun x => by
    let P := if (s₂ : ℕ) % 2 = 1 then E.triangleSlide (lastThreeCrossing h3 0)
        (lastThreeCrossing h3 1) (lastThreeCrossing h3 2) s₂ t₂ u₂
      else E.triangleSlide (lastThreeCrossing h3 2) (lastThreeCrossing h3 1)
        (lastThreeCrossing h3 0) u₂ (t₂ + 3) s₂
    have hval : slidSlot hn h3 s₂ t₂ u₂ (σ x) =
        (Fin.cast hn (Equiv.swap (lastThreeCrossing h3 0) (lastThreeCrossing h3 1) (P (σ x)).1),
          (P (σ x)).2) := by
      simp only [slidSlot, P]
      split_ifs <;> rfl
    suffices hP : P (σ x) = σ (M.slidePerm x) by
      rw [hval, hP, show (σ (M.slidePerm x)).1 = τ.crossing (M.slidePerm x).1 from rfl, hswap,
        hcast]
      refine Prod.ext rfl ?_
      show (M.slidePerm x).2 + k _ = (M.slidePerm x).2 + k' (M.samePlace _)
      rw [hk, Equiv.swap_apply_self]
      rfl
    by_cases hx : ∀ j, M.corner j ≠ x.1
    · rw [M.slidePerm_of_not hx]
      have hne' : ∀ j r, σ x ≠ (lastThreeCrossing h3 j, r) := fun j r e => by
        have e₁ : τ.crossing x.1 = lastThreeCrossing h3 j := congrArg Prod.fst e
        fin_cases j
        exacts [hx 1 (τ.crossing.injective (hB.trans e₁.symm)),
          hx 0 (τ.crossing.injective (hA.trans e₁.symm)),
          hx 2 (τ.crossing.injective (hC.trans e₁.symm))]
      simp only [P]
      split_ifs <;>
        simp [UnorientedDiagram.triangleSlide, Equiv.swap_apply_of_ne_of_ne, hne']
    push Not at hx
    obtain ⟨l, rfl⟩ := (M.corner_or_not x).2 hx
    rw [M.slidePerm_localSlot, show σ (M.localSlot l) = g (Triangle.reflect l) by
        simp only [g, Triangle.reflect_reflect],
      show σ (M.localSlot (Triangle.slide l)) = g (Triangle.slide (Triangle.reflect l)) by
        simp only [g, Triangle.reflect_slide, Triangle.reflect_reflect]]
    generalize Triangle.reflect l = m
    by_cases hs : (s₂ : ℕ) % 2 = 1
    · have ht : -ct = 1 := hct₂.symm.trans (if_pos hs)
      have h3' : ∀ v : Fin 4, v - 1 = v + 3 := by decide
      simp only [ht, h3'] at g00 g02 g10 g12 g21 g23
      simp only [P, if_pos hs, UnorientedDiagram.triangleSlide, Triangle.slide,
        Equiv.Perm.mul_apply]
      rw [← g00, ← g01, ← g02, ← g03, ← g10, ← g11, ← g12, ← g13, ← g20, ← g21, ← g22, ← g23]
      simp only [hg.swap_apply]
    · have ht : -ct = 3 := hct₂.symm.trans (if_neg hs)
      have h1 : ∀ v : Fin 4, v - 3 = v + 1 := by decide
      have h2 : ∀ v : Fin 4, v + 3 + 3 = v + 2 ∧ v + 3 + 2 = v + 1 ∧ v + 3 + 1 = v := by decide
      simp only [ht, h1] at g00 g02 g10 g12 g21 g23
      simp only [P, if_neg hs, UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply, h2]
      rw [← g00, ← g01, ← g02, ← g03, ← g10, ← g11, ← g12, ← g13, ← g20, ← g21, ← g22, ← g23]
      simp only [hg.swap_apply]
      refine congrArg g ?_
      revert m
      decide
  let M₂ : ReidemeisterThreeData E E' :=
    { numCrossings_eq := hn
      three_le := h3
      numFreeCircles_eq := hf
      s := s₂
      t := t₂
      u := u₂
      t_parity := hpar.2.1
      u_parity := hpar.2.2
      edge_ab := by
        have e := hside (0, 1) (by decide)
        rw [show Triangle.side (0, 1) = (1, 1) by decide, g01, g11] at e
        exact e
      edge_bc := by
        have e := hside (1, 2) (by decide)
        rw [show Triangle.side (1, 2) = (2, 0) by decide, g12, g20] at e
        rw [hct₂]
        exact e
      edge_ca := by
        have e := hside (2, 1) (by decide)
        rw [show Triangle.side (2, 1) = (0, 0) by decide, g21, g00] at e
        rw [hct₂]
        exact e
      edge_eq := fun y => by
        obtain ⟨x, rfl⟩ := hσs y
        rw [show E.edge (σ x) = σ (D.edge x) from h.edge_eq x, hslide, hslide,
          ← M.edge_slideEquiv]
        exact (h'.edge_eq _).symm
      isPositive_eq := fun y => by
        obtain ⟨x, rfl⟩ := τ.crossing.surjective y
        rw [hswap, hcast, τ'.isPositive_crossing, τ.isPositive_crossing]
        have hp : D'.isPositive (M.samePlace (Equiv.swap M.crossingA M.crossingB x)) =
            D.isPositive x := M.isPositive_eq x
        have hx : M.samePlace (Equiv.swap M.crossingA M.crossingB x) ∈ τ'.arc ↔ x ∈ τ.arc :=
          (harc _).trans <| by
            rw [Equiv.swap_apply_def]
            split_ifs with h₁ h₂ <;> simp [*]
        simp only [hx, hp] }
  have hloc : ∀ l, M₂.localSlot l = g l := by
    obtain ⟨e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23⟩ := M₂.localSlot_eq
    simp only [show cornerTurn M₂.s = -ct from hct₂] at e00 e02 e10 e12 e21 e23
    rintro ⟨i, r⟩
    fin_cases i <;> fin_cases r
    exacts [e00.trans g00.symm, e01.trans g01.symm, e02.trans g02.symm, e03.trans g03.symm,
      e10.trans g10.symm, e11.trans g11.symm, e12.trans g12.symm, e13.trans g13.symm,
      e20.trans g20.symm, e21.trans g21.symm, e22.trans g22.symm, e23.trans g23.symm]
  refine ⟨M₂, ⟨hA, hB, hC, fun x => (hcast x).symm, ha, hb, hc, harc, hodd, hne, ?_, ?_⟩⟩
  · rintro (x | i)
    · rw [M.slidPoint_inl, h'.point_inl, h.point_inl]
      exact congrArg Sum.inl (hslide x).symm
    · show τ'.point (.inr (Fin.cast M.numFreeCircles_eq i)) = M₂.slidPoint (τ.point (.inr i))
      rw [h'.point_inr, h.point_inr]
      exact congrArg Sum.inr (Fin.ext rfl)
  · intro p
    constructor
    · rintro ⟨l, hl, e⟩
      refine ⟨Triangle.reflect l, fun e' => hl ?_, τ.point.injective ?_⟩
      · rw [Triangle.reflect_side] at e'
        rw [← Triangle.reflect_reflect (Triangle.side l), e', Triangle.reflect_reflect]
      · rw [e, hloc, h.point_inl]
    · rintro ⟨l, hl, rfl⟩
      refine ⟨Triangle.reflect l, fun e' => hl ?_, ?_⟩
      · rw [Triangle.reflect_side] at e'
        rw [← Triangle.reflect_reflect (Triangle.side l), e', Triangle.reflect_reflect]
      · rw [hloc, h.point_inl]
        simp only [g, Triangle.reflect_reflect]
        rfl

end Twin

end Canon.LinkHomology
