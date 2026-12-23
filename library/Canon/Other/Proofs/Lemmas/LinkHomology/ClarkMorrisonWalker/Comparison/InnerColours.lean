import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.TriangleCover
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleRegions

/-!
# The colouring by the inside of a triangle

Give the slots inside a triangle one colour and all other points the other. If the strands of the
sides run round the triangle, the oriented resolution joins inside to inside at each corner, so
this colours the oriented resolution; it changes at the corners and at no other crossing. Across
a slide it is false at all joined points.

## Main definitions

* `ClarkMorrisonWalker.innerColour`.

## Main results

* `ClarkMorrisonWalker.IsFramedEnd.isColoured_innerColour`,
  `ClarkMorrisonWalker.innerColour_ne`;
* `ClarkMorrisonWalker.IsFramedEnd.eq_of_stateColour_innerColour`: it meets one circle;
* `ClarkMorrisonWalker.IsFramedPair.innerColour_map`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair} {h : Bool}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}

/-- True at the slots inside the triangle, false at all other points. -/
def innerColour (F : Frame) (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4) :
    PointColouring D :=
  fun P => decide (∃ x, ¬IsOut x ∧ P = inl (cornerSlot F.clockwise v base x))

/-- At a slot of a corner the colour says whether it is inside. -/
theorem innerColour_cornerSlot (x : Slot) :
    innerColour F v base (inl (cornerSlot F.clockwise v base x)) = !decide (IsOut x) := by
  by_cases hx : IsOut x
  · rw [decide_eq_true hx]
    exact decide_eq_false fun ⟨y, hy, e⟩ => hy (cornerSlot_injective (Sum.inl.inj e) ▸ hx)
  · rw [decide_eq_false hx]
    exact decide_eq_true ⟨x, hx, rfl⟩

/-- Off the corners the colour is false. -/
theorem innerColour_of_forall_ne {z : Fin D.numCrossings × Fin 4} (hz : ∀ j, v j ≠ z.1) :
    innerColour F v base (inl z) = false :=
  decide_eq_false fun ⟨x, _, e⟩ => hz x.1 (congrArg Prod.fst (Sum.inl.inj e)).symm

/-- At a joined point the colour is false. -/
theorem innerColour_of_isJoinedPoint {P : MarkedPoint D.toUnorientedDiagram}
    (hP : IsJoinedPoint false F v base P) : innerColour F v base P = false :=
  decide_eq_false fun ⟨x, hx, e⟩ => hP.elim Bool.false_ne_true fun hP => hP x hx e

/-- A point of colour false is joined. -/
theorem isJoinedPoint_of_innerColour {P : MarkedPoint D.toUnorientedDiagram}
    (hP : innerColour F v base P = false) : IsJoinedPoint false F v base P :=
  .inr fun x hx e => of_decide_eq_false hP ⟨x, hx, e⟩

/-- At each corner the colour changes. -/
theorem innerColour_ne (j : Fin 3) :
    innerColour F v base (inl (v j, 0)) ≠ innerColour F v base (inl (v j, 2)) := by
  have hval : ∀ s, innerColour F v base (inl (v j, s)) =
      !decide (IsOut (j, orientSlot F.clockwise (s - base j))) := fun s => by
    refine Eq.trans (congrArg (innerColour F v base) (congrArg inl ?_)) (innerColour_cornerSlot _)
    exact Prod.ext rfl (by simp [cornerSlot, orientSlot_orientSlot])
  rw [hval, hval]
  exact (by decide : ∀ (ε : Bool) (j : Fin 3) (b : Fin 4),
    (!decide (IsOut (j, orientSlot ε (0 - b)))) ≠ !decide (IsOut (j, orientSlot ε (2 - b)))) _ _ _

/-- If the strands of the sides run round the triangle, the inside colours the oriented
resolution. -/
theorem IsFramedEnd.isColoured_innerColour (hE : IsFramedEnd D B F π h v base)
    (hF : ∀ k, F.forward k = F.forward 0) :
    IsColoured D (Finset.univ.filter fun c => D.isPositive c = false) (innerColour F v base) where
  edge z := by
    have key : ∀ z, innerColour F v base (inl z) = true →
        innerColour F v base (inl (D.edge z)) = true := fun z hz => by
      obtain ⟨x, hx, e⟩ := of_decide_eq_true hz
      rw [Sum.inl.inj e, hE.edge_eq x hx, innerColour_cornerSlot,
        decide_eq_false (isOut_side.not.2 hx)]
      rfl
    exact Bool.eq_iff_iff.2 ⟨fun hz => D.edge_edge z ▸ key _ hz, key z⟩
  smoothPartner := by
    rintro ⟨c, s⟩
    by_cases hc : ∃ j, v j = c
    · obtain ⟨j, rfl⟩ := hc
      obtain ⟨x, hx⟩ := exists_cornerSlot_eq F.clockwise v base (z := (v j, s)) (k := j) rfl
      obtain ⟨k, r⟩ := x
      obtain rfl : k = j := v.injective (congrArg Prod.fst hx)
      rw [← hx]
      have key : ∀ (ε p u : Bool) (b r : Fin 4),
          (∀ s, (![false, p, true, !p] (b + orientSlot ε s) : Bool) =
            (![!u, u, u, !u] s : Bool)) →
          decide (2 ≤ (orientSlot ε ((if (!p) = true then ![3, 2, 1, 0] else ![1, 0, 3, 2])
            (b + orientSlot ε r) - b) : ℕ)) = decide (2 ≤ (r : ℕ)) := by
        decide +kernel
      have hout : ∀ s, (![false, D.isPositive (v k), true, !D.isPositive (v k)]
          (base k + orientSlot F.clockwise s) : Bool) =
          (![!(xor (h && π.slid) (F.forward 0)), xor (h && π.slid) (F.forward 0),
            xor (h && π.slid) (F.forward 0), !(xor (h && π.slid) (F.forward 0))] s : Bool) :=
        fun s => by
          refine Eq.trans (hE.isOutgoing_eq (k, s) :) ?_
          rw [Frame.outgoingAt, Frame.outgoing, hF k, hF (k - 1)]
          fin_cases s <;> cases (h && π.slid) <;> cases F.forward 0 <;> rfl
      have hpartner : D.smoothPartner (Finset.univ.filter fun c => D.isPositive c = false)
          (cornerSlot F.clockwise v base (k, r)) =
          cornerSlot F.clockwise v base (k, orientSlot F.clockwise
            ((if (!D.isPositive (v k)) = true then ![3, 2, 1, 0] else ![1, 0, 3, 2])
              (base k + orientSlot F.clockwise r) - base k)) := by
        refine Prod.ext rfl ?_
        cases hp : D.isPositive (v k) <;>
          simp [UnorientedDiagram.smoothPartner, cornerSlot, hp, orientSlot_orientSlot]
      rw [hpartner, innerColour_cornerSlot, innerColour_cornerSlot]
      exact congrArg (!·) (key _ _ _ _ r hout)
    · rw [not_exists] at hc
      refine (innerColour_of_forall_ne (z := D.smoothPartner _ (c, s)) hc).trans ?_
      exact (innerColour_of_forall_ne (z := (c, s)) hc).symm

/-- At an oriented state of a triangle with the strands running round it, the inside is on one
circle. -/
theorem IsFramedEnd.eq_of_stateColour_innerColour (hE : IsFramedEnd D B F π h v base)
    (hF : ∀ k, F.forward k = F.forward 0) (hor : ∀ j, ¬IsDisorientedAt D B (v j))
    {s t : (disorientedSmoothing D B).Circle}
    (hs : stateColour (innerColour F v base) B (inl s) = true)
    (ht : stateColour (innerColour F v base) B (inl t) = true) : s = t := by
  have hstate : ∀ j, π.state h j = false := fun j => by
    have := (hE.isDisorientedAt_iff j).not.1 (hor j)
    simpa [Frame.IsDisoriented, hF j, hF (j - 1)] using this
  have step : ∀ j r, Relation.EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u)
      (cornerSlot F.clockwise v base (j, r))
      (cornerSlot F.clockwise v base (j, ![1, 0, 3, 2] r)) := fun j r => by
    refine .rel _ _ (.inr ?_)
    rw [hE.smoothPartner_eq, partner, if_neg (by simp [hstate])]
  have hside : ∀ j, Relation.EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u)
      (cornerSlot F.clockwise v base (j, 1)) (cornerSlot F.clockwise v base (j + 1, 0)) :=
    fun j => .rel _ _ (.inl (hE.edge_eq (j, 1) (by simp [IsOut])).symm)
  have hnext : ∀ j, Relation.EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u)
      (cornerSlot F.clockwise v base (j, 0)) (cornerSlot F.clockwise v base (j + 1, 0)) :=
    fun j => .trans _ _ _ (step j 0) (hside j)
  have hall : ∀ x : Slot, ¬IsOut x → Relation.EqvGen
      (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u)
      (cornerSlot F.clockwise v base (0, 0)) (cornerSlot F.clockwise v base x) := by
    intro x hx
    have h0 : ∀ j : Fin 3, Relation.EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u)
        (cornerSlot F.clockwise v base (0, 0)) (cornerSlot F.clockwise v base (j, 0)) := fun j => by
      fin_cases j
      exacts [.refl _, hnext 0, .trans _ _ _ (hnext 0) (hnext 1)]
    obtain ⟨j, r⟩ := x
    rcases eq_zero_or_one_of_not_isOut hx with rfl | rfl
    exacts [h0 j, .trans _ _ _ (h0 j) (step j 0)]
  have hk := hE.isColoured_innerColour hF
  have main : ∀ s : (disorientedSmoothing D B).Circle,
      stateColour (innerColour F v base) B (inl s) = true →
        ∃ S, s = inl S ∧ cornerSlot F.clockwise v base (0, 0) ∈ S.1 := by
    intro s hs
    obtain ⟨P, hP⟩ := exists_point (inl s : _ ⊕ StateMark D B × Bool)
    obtain ⟨x, hx, rfl⟩ := of_decide_eq_true ((stateColour_eq hk hP).symm.trans hs)
    rcases s with S | i
    · obtain ⟨z, hz, e⟩ := hP
      obtain rfl := Sum.inl.inj e
      exact ⟨S, rfl, (mem_unmarkedCircle_of_eqvGen S.2 (hall x hx)).2 hz⟩
    · exact absurd hP Sum.inl_ne_inr
  obtain ⟨S, rfl, hS⟩ := main s hs
  obtain ⟨T, rfl, hT⟩ := main t ht
  exact congrArg inl (Subtype.ext ((eq_closure_of_mem_unmarkedCircle S.2 hS).1.trans
    (eq_closure_of_mem_unmarkedCircle T.2 hT).1.symm))

variable {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

/-- The colour of the second triangle is false at the points joined across. -/
theorem IsFramedPair.innerColour_map (hP : IsFramedPair D D' B B' F π v base v' base' e G)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) {P : MarkedPoint D.toUnorientedDiagram}
    (hj : IsJoinedPoint false F v base P) :
    innerColour F v' base' (Sum.map G φ P) = false := by
  refine decide_eq_false ?_
  rintro ⟨x, hx, e'⟩
  rcases P with z | i
  · have hz := Sum.inl.inj e'
    have hy : G z = G (cornerSlot F.clockwise v base (π.acrossAt true x)) := by
      rw [hz, hP.map_corner]
      exact congrArg _ (π.acrossAt_acrossAt true x).symm
    refine hj.elim Bool.false_ne_true fun hj => hj _ ?_ (congrArg inl (G.injective hy))
    revert hx
    exact (by decide : ∀ (sl : Bool) (x : Slot), ¬IsOut x →
      ¬IsOut (Pair.acrossAt ⟨sl, fun _ => false, fun _ => false⟩ true x)) π.slid x
  · exact Sum.inr_ne_inl e'

/-- The two colours agree across the slide. -/
theorem IsFramedPair.innerColour_map_eq (hP : IsFramedPair D D' B B' F π v base v' base' e G)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (P : MarkedPoint D.toUnorientedDiagram) :
    innerColour F v' base' (Sum.map G φ P) = innerColour F v base P := by
  cases hc : innerColour F v base P
  · exact hP.innerColour_map φ (isJoinedPoint_of_innerColour hc)
  · obtain ⟨x, hx, rfl⟩ := of_decide_eq_true hc
    rw [Sum.map_inl, hP.map_corner, innerColour_cornerSlot, decide_eq_false]
    · rfl
    · revert hx
      exact (by decide : ∀ (sl : Bool) (x : Slot), ¬IsOut x →
        ¬IsOut (Pair.across ⟨sl, fun _ => false, fun _ => false⟩ x)) π.slid x

end Canon.ClarkMorrisonWalker

end
