/-
Colours of the cells on one side of the switched surface.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Switched

/-!
# Colours on one side

A colour of the cells changes at every region by a parity `U`.  Read it on the chosen side of the
surface of `x`: it is one on a patch.  The two middle cells of a crossing lie on one side.  If
that is the chosen side, the colour read there changes straight ahead by the two parities beside
the trace and passes unchanged to the twin on the same geometric side; otherwise it is unchanged
straight ahead and changes to that twin by the two parities.  So a band that ends at a trace and
at its twin lies on the same geometric side of both.

## Main definitions

* `NormalSurfaces.Haken.Naming.plusColour`: the colour read on the chosen side.

## Main results

* `NormalSurfaces.Haken.Naming.plusColour_cross`, `plusColour_twin`: how it changes at a trace.
* `NormalSurfaces.Haken.Naming.band_side`: a band has one geometric side at twins.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)
  (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
  (col : Quotient N.cellSetoid → ZMod 2)

/-- The colour of the cell on the chosen side of a region. -/
noncomputable def plusColour (r : CellFlag x × ℕ) : ZMod 2 :=
  col (N.regionCell hexact r true)

/-- The middle of a trace is on the chosen side. -/
noncomputable def middleSign (p : CellFlag x × ℕ) : Bool :=
  N.sideColour hexact (Quotient.mk _ (middleNode p false))

/-- The colour on the chosen side is one on a patch. -/
theorem plusColour_congr {r s : CellFlag x × ℕ} (h : N.patchSetoid r s) :
    N.plusColour hexact col r = N.plusColour hexact col s :=
  congrArg col (N.regionCell_congr hexact h true)

/-- Beside a trace the outer cell is one. -/
theorem sideNode_outer (p : CellFlag x × ℕ) (i j : Bool) :
    sideNode (traceSide p i) (!decide (p.2 % 2 = 0)) =
      sideNode (traceSide p j) (!decide (p.2 % 2 = 0)) := by
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> cases i <;> cases j <;>
    simp [sideNode, traceSide, h] <;> omega

variable {p : CellFlag x × ℕ}

/-- The two middle cells are on one side. -/
theorem sideColour_middleNode (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.sideColour hexact (Quotient.mk _ (middleNode p j)) = N.middleSign hexact p := by
  have h : ∀ i, N.sideColour hexact
      (Quotient.mk _ (sideNode (traceSide p i) (!decide (p.2 % 2 = 0)))) =
        !N.sideColour hexact (Quotient.mk _ (middleNode p i)) := fun i =>
    N.sideColour_ne hexact (N.isRegion_traceSide hp i) _
  have h' := h j
  rw [sideNode_outer p j false, h false] at h'
  exact (Bool.not_inj h').symm

/-- The middle of the twin is on the same side. -/
theorem middleSign_twin (hp : N.IsTrace p.1 p.2) :
    N.middleSign hexact (N.twin p) = N.middleSign hexact p := by
  rw [← N.sideColour_middleNode hexact (N.isTrace_twin hp) true,
    ← N.sideColour_middleNode hexact hp false]
  exact congrArg (N.sideColour hexact) (Quotient.sound (N.middleNode_twin hp false))

variable {U : CellFlag x × ℕ → ZMod 2} (hcol : ∀ φ h, N.IsRegion φ h →
  col (Quotient.mk _ (sideNode (φ, h) true)) + col (Quotient.mk _ (sideNode (φ, h) false)) =
    U (φ, h))
include hcol

/-- The colour on the chosen side beside a trace, from that of the middle. -/
theorem plusColour_traceSide (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.plusColour hexact col (traceSide p j) = col (Quotient.mk _ (middleNode p j)) +
      if N.middleSign hexact p then 0 else U (traceSide p j) := by
  have hr := N.isRegion_traceSide hp j
  have hs := N.sideColour_middleNode hexact hp j
  have hU := hcol _ _ hr
  unfold middleNode at hs ⊢
  generalize decide (p.2 % 2 = 0) = up at hs
  have hmid := N.regionCell_sideColour hexact hr up
  have hout := N.regionCell_sideColour hexact hr (!up)
  rw [N.sideColour_ne hexact hr] at hout
  rw [hs] at hmid hout
  unfold plusColour
  cases hm : N.middleSign hexact p <;> rw [hm] at hmid hout
  · rw [Bool.not_false] at hout
    rw [hout, if_neg Bool.false_ne_true]
    revert hU
    cases up <;> simp only [Bool.not_true, Bool.not_false] <;>
      generalize col (Quotient.mk _ (sideNode (traceSide p j) true)) = a <;>
      generalize col (Quotient.mk _ (sideNode (traceSide p j) false)) = b <;>
      generalize U (traceSide p j) = u <;> revert a b u <;> decide
  · rw [hmid, if_pos rfl, add_zero]

/-- **Straight ahead** the colour changes when the middle is on the chosen side. -/
theorem plusColour_cross (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.plusColour hexact col (traceSide p j) + N.plusColour hexact col (traceSide p (!j)) =
      if N.middleSign hexact p then U (traceSide p j) + U (traceSide p (!j)) else 0 := by
  have hout : ∀ i, col (Quotient.mk _ (middleNode p i)) + U (traceSide p i) =
      col (Quotient.mk _ (sideNode (traceSide p i) (!decide (p.2 % 2 = 0)))) := fun i => by
    have hU := hcol _ _ (N.isRegion_traceSide hp i)
    unfold middleNode
    revert hU
    cases decide (p.2 % 2 = 0) <;> simp only [Bool.not_true, Bool.not_false] <;>
      generalize col (Quotient.mk _ (sideNode (traceSide p i) true)) = a <;>
      generalize col (Quotient.mk _ (sideNode (traceSide p i) false)) = b <;>
      generalize U (traceSide p i) = u <;> revert a b u <;> decide
  have h := (hout j).trans ((congrArg (fun q => col (Quotient.mk _ q))
    (sideNode_outer p j (!j))).trans (hout (!j)).symm)
  rw [N.plusColour_traceSide hexact col hcol hp j, N.plusColour_traceSide hexact col hcol hp (!j)]
  revert h
  generalize col (Quotient.mk _ (middleNode p j)) = a
  generalize col (Quotient.mk _ (middleNode p (!j))) = b
  generalize U (traceSide p j) = u
  generalize U (traceSide p (!j)) = v
  cases N.middleSign hexact p <;> revert a b u v <;> decide

/-- **Over to the twin** on the same geometric side it changes otherwise. -/
theorem plusColour_twin (hp : N.IsTrace p.1 p.2) (j : Bool) :
    N.plusColour hexact col (traceSide p j) +
        N.plusColour hexact col (traceSide (N.twin p) (!j)) =
      if N.middleSign hexact p then 0
      else U (traceSide p j) + U (traceSide (N.twin p) (!j)) := by
  rw [N.plusColour_traceSide hexact col hcol hp j,
    N.plusColour_traceSide hexact col hcol (N.isTrace_twin hp) (!j),
    Quotient.sound (N.middleNode_twin hp j), N.middleSign_twin hexact hp]
  generalize col (Quotient.mk _ (middleNode p j)) = a
  generalize U (traceSide p j) = u
  generalize U (traceSide (N.twin p) (!j)) = v
  cases N.middleSign hexact p <;> revert a u v <;> decide

/-- **A band that ends at twins has one geometric side there.** -/
theorem band_side (hp : N.IsTrace p.1 p.2) {i j : Bool}
    (hj : U (traceSide p j) = 1) (hj' : U (traceSide p (!j)) = 0)
    (hi : U (traceSide (N.twin p) i) = 1) (hi' : U (traceSide (N.twin p) (!i)) = 0)
    (heq : N.plusColour hexact col (traceSide p j) =
      N.plusColour hexact col (traceSide (N.twin p) i)) : i = !j := by
  by_contra hne
  obtain rfl : i = j := by
    revert hne
    cases i <;> cases j <;> decide
  have h₁ := N.plusColour_twin hexact col hcol hp i
  have h₂ := N.plusColour_cross hexact col hcol (N.isTrace_twin hp) i
  rw [hj, hi'] at h₁
  rw [hi, hi', N.middleSign_twin hexact hp] at h₂
  revert h₁ h₂
  rw [heq]
  generalize N.plusColour hexact col (traceSide (N.twin p) i) = a
  generalize N.plusColour hexact col (traceSide (N.twin p) (!i)) = b
  cases N.middleSign hexact p <;> revert a b <;> decide

end NormalSurfaces.Haken.Naming
