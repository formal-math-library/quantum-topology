import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Cable

/-!
# The code of a doubled knot diagram

In the twofold cable of a cut knot diagram the box is filled with a clasp: two crossings side by
side, the lower ends of the box going on to a cup and the upper ends to a cap, so that the two
parallels turn back and hook into one another. This is a diagram of a Whitehead double of the
closure, untwisted if the closure has writhe zero.

The slots of the crossing on the left are, anticlockwise from the bottom left, `r`, `r + 1`,
`r + 2`, `r + 3`, and likewise on the right, where `r` is `0` or `1` with the sign of the clasp.

## Main definitions

* `Canon.CutDiagram.whiteheadDouble`: the diagram.
* `Canon.CutDiagram.doubleSlot`: where a point of the twofold cable lies in it.

## Main results

* `Canon.CutDiagram.edge_doubleSlot`, `Canon.CutDiagram.edge_cup`, `Canon.CutDiagram.edge_cap`
-/

namespace Canon.CutDiagram

/-- The slots of the clasp, as the four ends of the box and the ends of cup and cap. -/
def claspSlot (σ : Bool) : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 × Fin 2) ≃ Fin 2 × Fin 4 where
  toFun :=
    let r : Fin 4 := if σ then 0 else 1
    Sum.elim (Sum.elim ![(0, r), (1, r + 1)] ![(0, r + 3), (1, r + 2)])
      fun x => ![![(0, r + 1), (1, r)], ![(0, r + 2), (1, r + 3)]] x.1 x.2
  invFun x :=
    ![![.inl (.inl 0), .inr (0, 0), .inr (1, 0), .inl (.inr 0)],
      ![.inr (0, 1), .inl (.inl 1), .inl (.inr 1), .inr (1, 1)]] x.1
        (x.2 - if σ then 0 else 1)
  left_inv := by cases σ <;> decide
  right_inv := by cases σ <;> decide

variable (K : CutDiagram)

/-- The slots of the doubled diagram, as the points of the twofold cable and the ends of cup and
cap. -/
def doublePoint (σ : Bool) :
    ((Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2) × Fin 4 ≃
      K.CablePoint 2 ⊕ (Fin 2 × Fin 2) :=
  (Equiv.sumProdDistrib _ _ _).trans
    ((Equiv.sumCongr (Equiv.sumEmpty _ Empty).symm (claspSlot σ).symm).trans
      (Equiv.sumAssoc _ _ _).symm)

/-- The numbering of the crossings of the doubled diagram: four for each crossing, two at the
clasp. -/
def doubleIndex :
    (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2 ≃ Fin (K.numCrossings * (2 * 2) + 2) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

/-- The numbered slots of the doubled diagram. -/
def numberedPoint (σ : Bool) :
    Fin (K.numCrossings * (2 * 2) + 2) × Fin 4 ≃ K.CablePoint 2 ⊕ (Fin 2 × Fin 2) :=
  (Equiv.prodCongr K.doubleIndex.symm (Equiv.refl _)).trans (K.doublePoint σ)

/-- The double of a cut knot diagram, with a clasp at the cut. -/
def whiteheadDouble (σ : Bool) : UnorientedDiagram where
  numCrossings := K.numCrossings * (2 * 2) + 2
  numFreeCircles := 0
  edge := (K.numberedPoint σ).symm.permCongr
    (Equiv.sumCongr (K.cableEdge 2) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm))
  edge_edge x := by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    refine (K.numberedPoint σ).symm_apply_eq.2 ?_
    rcases K.numberedPoint σ x with z | i
    · simp [K.cableStep_involutive z]
    · exact congrArg Sum.inr (Prod.ext rfl (Fin.rev_rev i.2))
  edge_ne x h := by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_eq] at h
    rcases hx : K.numberedPoint σ x with z | i <;> rw [hx] at h
    · exact K.cableStep_ne z (Sum.inl_injective h)
    · obtain ⟨i, k⟩ := i
      simp at h
      revert h; clear * -; revert k; decide

/-- The slot of the doubled diagram at a point of the twofold cable. -/
def doubleSlot (σ : Bool) (z : K.CablePoint 2) :
    Fin (K.whiteheadDouble σ).numCrossings × Fin 4 :=
  (K.numberedPoint σ).symm (.inl z)

@[simp]
theorem numFreeCircles_whiteheadDouble (σ : Bool) :
    (K.whiteheadDouble σ).numFreeCircles = 0 := rfl

/-- A crossing of a grid keeps its slots. -/
theorem doubleSlot_grid (σ : Bool) (g : Fin K.numCrossings × Fin 2 × Fin 2) (s : Fin 4) :
    K.doubleSlot σ (.inl (.inl (g, s))) = (K.doubleIndex (.inl g), s) := rfl

/-- An end of the box is an outer slot of the clasp. -/
theorem doubleSlot_box (σ : Bool) (v : Fin 2 ⊕ Fin 2) :
    K.doubleSlot σ (.inr v) =
      (K.doubleIndex (.inr (claspSlot σ (.inl v)).1), (claspSlot σ (.inl v)).2) := rfl

/-- An edge, in the numbered points. -/
theorem edge_numberedPoint_symm (σ : Bool) (w : K.CablePoint 2 ⊕ (Fin 2 × Fin 2)) :
    (K.whiteheadDouble σ).edge ((K.numberedPoint σ).symm w) =
      (K.numberedPoint σ).symm (Sum.map (K.cableEdge 2) (Prod.map id Fin.rev) w) := by
  refine congrArg (K.numberedPoint σ).symm ?_
  rw [Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  cases w <;> rfl

/-- Between points of the cable the edges are those of the cable. -/
@[simp]
theorem edge_doubleSlot (σ : Bool) (z : K.CablePoint 2) :
    (K.whiteheadDouble σ).edge (K.doubleSlot σ z) = K.doubleSlot σ (K.cableEdge 2 z) :=
  K.edge_numberedPoint_symm σ (.inl z)

/-- The cup below joins the two crossings of the clasp. -/
theorem edge_cup (σ : Bool) :
    (K.whiteheadDouble σ).edge (K.doubleIndex (.inr 0), (if σ then 0 else 1) + 1) =
      (K.doubleIndex (.inr 1), if σ then 0 else 1) :=
  K.edge_numberedPoint_symm σ (.inr (0, 0))

/-- The cap above joins the two crossings of the clasp. -/
theorem edge_cap (σ : Bool) :
    (K.whiteheadDouble σ).edge (K.doubleIndex (.inr 0), (if σ then 0 else 1) + 2) =
      (K.doubleIndex (.inr 1), (if σ then 0 else 1) + 3) :=
  K.edge_numberedPoint_symm σ (.inr (1, 0))

end Canon.CutDiagram
