import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Local changes of link diagrams

The two smoothings of one crossing, the smoothing that respects the orientation, crossing changes,
skein triples, and disjoint unions of diagrams.

A smoothing removes the crossing. An edge that led into it is followed along the smoothed arcs
until it reaches another crossing, and a loop that closes up inside it becomes a free circle.
-/

namespace Canon

/-- The indices other than `c`, in increasing order, as `Fin (n - 1)`. -/
def skipEquiv {n : ℕ} (c : Fin n) : {i : Fin n // i ≠ c} ≃ Fin (n - 1) where
  toFun i := ⟨if (i : ℕ) < c then i else i - 1, by
    have := i.1.isLt; have : (i : ℕ) ≠ c := fun h => i.2 (Fin.ext h)
    split <;> omega⟩
  invFun j := ⟨⟨if (j : ℕ) < c then j else j + 1, by have := j.isLt; split <;> omega⟩, by
    intro h
    have := congrArg Fin.val h
    simp only at this
    split at this <;> omega⟩
  left_inv i := by
    have : (i : ℕ) ≠ c := fun h => i.2 (Fin.ext h)
    apply Subtype.ext; apply Fin.ext
    dsimp only
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The pairing of the slots in the `B`-smoothing when `b` holds, in the `A`-smoothing otherwise. -/
def arcPartner (b : Bool) (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  D.smoothPartner (if b then Finset.univ else ∅) x

theorem arcPartner_fst (b : Bool) (x : Fin D.numCrossings × Fin 4) :
    (D.arcPartner b x).1 = x.1 := rfl

theorem arcPartner_arcPartner (b : Bool) (x : Fin D.numCrossings × Fin 4) :
    D.arcPartner b (D.arcPartner b x) = x := by
  obtain ⟨c, s⟩ := x
  cases b <;> fin_cases s <;> simp [arcPartner, smoothPartner]

theorem arcPartner_ne (b : Bool) (x : Fin D.numCrossings × Fin 4) : D.arcPartner b x ≠ x := by
  obtain ⟨c, s⟩ := x
  cases b <;> fin_cases s <;> simp [arcPartner, smoothPartner]

/-- Two slots at one crossing that are neither equal nor joined by a smoothed arc exhaust, with
their partners, all four slots. -/
theorem eq_of_fst_eq (b : Bool) {u v w : Fin D.numCrossings × Fin 4} (hv : v.1 = u.1)
    (hw : w.1 = u.1) (h : v ≠ u) (h' : v ≠ D.arcPartner b u) :
    w = u ∨ w = D.arcPartner b u ∨ w = v ∨ w = D.arcPartner b v := by
  obtain ⟨c, i⟩ := u
  obtain ⟨c', j⟩ := v
  obtain ⟨c'', k⟩ := w
  obtain rfl : c' = c := hv
  obtain rfl : c'' = c' := hw
  cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [arcPartner, smoothPartner]

/-- Follows the edge at `x`, and goes on along smoothed arcs and edges while it is at `c`. -/
def bypass (c : Fin D.numCrossings) (b : Bool) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if (D.edge x).1 ≠ c then D.edge x
  else if (D.edge (D.arcPartner b (D.edge x))).1 ≠ c then D.edge (D.arcPartner b (D.edge x))
  else D.edge (D.arcPartner b (D.edge (D.arcPartner b (D.edge x))))

variable {D}

theorem bypass_spec (c : Fin D.numCrossings) (b : Bool) {x : Fin D.numCrossings × Fin 4}
    (hx : x.1 ≠ c) :
    (D.bypass c b x).1 ≠ c ∧ D.bypass c b (D.bypass c b x) = x ∧ D.bypass c b x ≠ x := by
  by_cases h₁ : (D.edge x).1 = c
  swap
  · have : D.bypass c b x = D.edge x := if_pos h₁
    refine ⟨this ▸ h₁, ?_, this ▸ D.edge_ne x⟩
    rw [this]
    simp [bypass, D.edge_edge, hx]
  set u := D.edge x with hu
  have eu : D.edge u = x := D.edge_edge x
  have epu : D.edge (D.edge (D.arcPartner b u)) = D.arcPartner b u := D.edge_edge _
  have hpu : (D.arcPartner b u).1 = c := h₁
  by_cases h₂ : (D.edge (D.arcPartner b u)).1 = c
  swap
  · have : D.bypass c b x = D.edge (D.arcPartner b u) := by simp [bypass, ← hu, h₁, h₂]
    rw [this]
    refine ⟨h₂, ?_, fun h => ?_⟩
    · simp [bypass, epu, hpu, D.arcPartner_arcPartner, eu, hx]
    · exact D.arcPartner_ne b u (D.edge.injective (h.trans eu.symm))
  set v := D.edge (D.arcPartner b u) with hv
  have hpv : (D.arcPartner b v).1 = c := h₂
  have hvu : v ≠ u := fun h => hx (by rw [← D.edge.injective h, hpu])
  have hvpu : v ≠ D.arcPartner b u := D.edge_ne _
  set w := D.edge (D.arcPartner b v) with hw
  have ew : D.edge w = D.arcPartner b v := D.edge_edge _
  have hwc : w.1 ≠ c := by
    intro hc
    rcases D.eq_of_fst_eq b (h₂.trans h₁.symm) (hc.trans h₁.symm) hvu hvpu with h | h | h | h
    · exact hx (by rw [← eu, ← h, ew, hpv])
    · have h' : D.arcPartner b v = v := by rw [← ew, h]
      exact D.arcPartner_ne b v h'
    · have h' : D.arcPartner b v = D.arcPartner b u := by rw [← ew, h, epu]
      exact hvu (by simpa [D.arcPartner_arcPartner] using congrArg (D.arcPartner b) h')
    · exact D.edge_ne _ h
  have : D.bypass c b x = w := by simp [bypass, ← hu, ← hv, ← hw, h₁, h₂]
  rw [this]
  refine ⟨hwc, ?_, fun h => ?_⟩
  · simp [bypass, ew, hpv, D.arcPartner_arcPartner, epu, hpu, eu]
  · have h' : D.arcPartner b v = u := D.edge.injective (h.trans eu.symm)
    exact hvpu (by rw [← h', D.arcPartner_arcPartner])

variable (D)

/-- The slots away from `c`, renumbered. -/
def slotsAway (c : Fin D.numCrossings) :
    {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c} ≃ Fin (D.numCrossings - 1) × Fin 4 :=
  (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ≠ c))).trans
    ((skipEquiv c).prodCongr (Equiv.refl (Fin 4)))

/-- The edges of the smoothed diagram, as an involution of the slots away from `c`. -/
def bypassPerm (c : Fin D.numCrossings) (b : Bool) :
    Equiv.Perm {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c} where
  toFun x := ⟨D.bypass c b x, (bypass_spec c b x.2).1⟩
  invFun x := ⟨D.bypass c b x, (bypass_spec c b x.2).1⟩
  left_inv x := Subtype.ext (bypass_spec c b x.2).2.1
  right_inv x := Subtype.ext (bypass_spec c b x.2).2.1

/-- The number of closed loops that smoothed arcs and edges form at `c` alone. -/
def loopsAt (c : Fin D.numCrossings) (b : Bool) : ℕ :=
  ((Finset.univ.image (closureUnder D.edge (D.arcPartner b))).filter
    fun S => ∀ x ∈ S, x.1 = c).card

/-- The diagram with the crossing `c` smoothed: by the `B`-smoothing when `b` holds and by the
`A`-smoothing otherwise. A loop that closes up at `c` becomes a free circle.

-/
def smooth (c : Fin D.numCrossings) (b : Bool) : UnorientedDiagram where
  numCrossings := D.numCrossings - 1
  numFreeCircles := D.numFreeCircles + D.loopsAt c b
  edge := (D.slotsAway c).permCongr (D.bypassPerm c b)
  edge_edge x := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [← (D.slotsAway c).eq_symm_apply]
    exact Subtype.ext (bypass_spec c b ((D.slotsAway c).symm x).2).2.1
  edge_ne x h := by
    simp only [Equiv.permCongr_apply] at h
    rw [← (D.slotsAway c).eq_symm_apply] at h
    exact (bypass_spec c b ((D.slotsAway c).symm x).2).2.2 (congrArg Subtype.val h)

/-- The diagram with the crossing `c` switched: its lower strand becomes the upper one.
-/
def switchCrossing (c : Fin D.numCrossings) : UnorientedDiagram :=
  D.rotate fun d => if d = c then 1 else 0

/-- The diagram with one more circle, which meets nothing.
-/
def addCircle : UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles + 1
  edge := D.edge
  edge_edge := D.edge_edge
  edge_ne := D.edge_ne

/-- The slots of two diagrams side by side, those of the first one first. -/
def sumSlots (D' : UnorientedDiagram) :
    (Fin D.numCrossings × Fin 4) ⊕ (Fin D'.numCrossings × Fin 4) ≃
      Fin (D.numCrossings + D'.numCrossings) × Fin 4 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl (Fin 4)))

/-- The split union of two diagrams, drawn apart from each other.
-/
def disjointUnion (D' : UnorientedDiagram) : UnorientedDiagram where
  numCrossings := D.numCrossings + D'.numCrossings
  numFreeCircles := D.numFreeCircles + D'.numFreeCircles
  edge := (D.sumSlots D').permCongr (D.edge.sumCongr D'.edge)
  edge_edge x := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [← (D.sumSlots D').eq_symm_apply]
    cases (D.sumSlots D').symm x <;> simp [D.edge_edge, D'.edge_edge]
  edge_ne x h := by
    simp only [Equiv.permCongr_apply] at h
    rw [← (D.sumSlots D').eq_symm_apply] at h
    revert h
    cases (D.sumSlots D').symm x <;> simp [D.edge_ne, D'.edge_ne]

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

theorem isOutgoing_arcPartner {c : Fin D.numCrossings} {x : Fin D.numCrossings × Fin 4}
    (hx : x.1 = c) :
    D.isOutgoing (D.arcPartner (!D.isPositive c) x) = !D.isOutgoing x := by
  obtain ⟨c', s⟩ := x
  obtain rfl : c' = c := hx
  rcases hp : D.isPositive c' <;> fin_cases s <;>
    simp [isOutgoing, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner, hp]

theorem isOutgoing_bypass (c : Fin D.numCrossings) (x : Fin D.numCrossings × Fin 4) :
    D.isOutgoing (D.bypass c (!D.isPositive c) x) = !D.isOutgoing x := by
  have he : ∀ y, D.isOutgoing (D.edge y) = !D.isOutgoing y := D.edge_outgoing
  simp only [UnorientedDiagram.bypass]
  split_ifs with h₁ h₂
  · exact he x
  · rw [not_not] at h₁
    rw [he, D.isOutgoing_arcPartner h₁, he]
    simp
  · rw [not_not] at h₁ h₂
    rw [he, D.isOutgoing_arcPartner h₂, he, D.isOutgoing_arcPartner h₁, he]
    simp

/-- The diagram with the crossing `c` smoothed as the orientation allows: by `A` if it is
positive and by `B` if it is negative.

-/
def smooth (c : Fin D.numCrossings) : LinkDiagram where
  toUnorientedDiagram := D.toUnorientedDiagram.smooth c (!D.isPositive c)
  isPositive i := D.isPositive ((skipEquiv c).symm i : Fin D.numCrossings)
  edge_outgoing x := by
    obtain ⟨y, rfl⟩ := (D.slotsAway c).surjective x
    have key : ∀ z : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c},
        (![false, D.isPositive ((skipEquiv c).symm (D.slotsAway c z).1 : Fin D.numCrossings), true,
          !D.isPositive ((skipEquiv c).symm (D.slotsAway c z).1 : Fin D.numCrossings)]
            (D.slotsAway c z).2) = D.isOutgoing z.1 := by
      intro z
      simp [UnorientedDiagram.slotsAway, isOutgoing, Equiv.prodSubtypeFstEquivSubtypeProd]
    have e : (D.toUnorientedDiagram.smooth c (!D.isPositive c)).edge (D.slotsAway c y) =
        D.slotsAway c (D.bypassPerm c (!D.isPositive c) y) :=
      congrArg (fun z => D.slotsAway c (D.bypassPerm c (!D.isPositive c) z))
        ((D.slotsAway c).symm_apply_apply y)
    erw [e]
    exact ((key _).trans (D.isOutgoing_bypass c y.1)).trans (congrArg not (key y).symm)

/-- The diagram with the crossing `c` switched, so that its sign changes.
-/
def switchCrossing (c : Fin D.numCrossings) : LinkDiagram where
  toUnorientedDiagram :=
    D.rotate fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
  isPositive := fun (d : Fin D.numCrossings) => if d = c then !D.isPositive d else D.isPositive d
  edge_outgoing x := by
    let k : Fin D.numCrossings → Fin 4 :=
      fun d => if d = c then (if D.isPositive c then 3 else 1) else 0
    have key : ∀ z : Fin D.numCrossings × Fin 4,
        (![false, (if z.1 = c then !D.isPositive z.1 else D.isPositive z.1), true,
          !(if z.1 = c then !D.isPositive z.1 else D.isPositive z.1)] z.2)
          = D.isOutgoing (D.rotateSlots k z) := by
      rintro ⟨d, s⟩
      simp only [UnorientedDiagram.rotateSlots, k, isOutgoing, Equiv.coe_fn_mk]
      by_cases h : d = c
      · subst h
        rcases hp : D.isPositive d <;> fin_cases s <;> simp
      · rw [if_neg h, if_neg h]
        simp
    simp only [UnorientedDiagram.rotate]
    erw [key, key, Equiv.apply_symm_apply]
    exact D.edge_outgoing _

/-- The diagram with one more circle, which meets nothing.

-/
def addCircle : LinkDiagram where
  toUnorientedDiagram := D.toUnorientedDiagram.addCircle
  isPositive := D.isPositive
  edge_outgoing := D.edge_outgoing

/-- The split union of two oriented diagrams, drawn apart from each other.
-/
def disjointUnion (D' : LinkDiagram) : LinkDiagram where
  toUnorientedDiagram := D.toUnorientedDiagram.disjointUnion D'.toUnorientedDiagram
  isPositive i := Sum.elim D.isPositive D'.isPositive (finSumFinEquiv.symm i)
  edge_outgoing x := by
    let σ := D.sumSlots D'.toUnorientedDiagram
    obtain ⟨y, rfl⟩ := σ.surjective x
    have key : ∀ z, (![false, Sum.elim D.isPositive D'.isPositive (finSumFinEquiv.symm (σ z).1),
        true, !Sum.elim D.isPositive D'.isPositive (finSumFinEquiv.symm (σ z).1)] (σ z).2)
          = Sum.elim D.isOutgoing D'.isOutgoing z := by
      rintro (⟨d, s⟩ | ⟨d, s⟩) <;> simp [σ, UnorientedDiagram.sumSlots, isOutgoing]
    have e : (D.toUnorientedDiagram.disjointUnion D'.toUnorientedDiagram).edge (σ y) =
        σ (D.edge.sumCongr D'.edge y) :=
      congrArg (fun z => σ (D.edge.sumCongr D'.edge z)) (σ.symm_apply_apply y)
    erw [e]
    refine ((key _).trans ?_).trans (congrArg not (key y).symm)
    rcases y with y | y <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
      Sum.elim_inr] <;> [exact D.edge_outgoing y; exact D'.edge_outgoing y]

/-- A skein triple: three oriented diagrams that agree away from one crossing, which is positive
in the first, negative in the second and smoothed as the orientation allows in the third.

-/
def IsSkeinTriple (Dp Dm D₀ : LinkDiagram) : Prop :=
  ∃ c, Dp.isPositive c = true ∧ Dm.IsIso (Dp.switchCrossing c) ∧ D₀.IsIso (Dp.smooth c)

end LinkDiagram

end Canon
