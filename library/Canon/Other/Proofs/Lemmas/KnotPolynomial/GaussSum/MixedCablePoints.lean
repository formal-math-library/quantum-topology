import Canon.Other.Proofs.Lemmas.Knot.Cable.Potentials
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.ShadedFaceFunctions

/-!
# The shaded regions of a cable with one or two parallels of each component

In the cable with one parallel of the components in a set and two of the others a shading marks
the faces of the diagram as the faces of its sublink are shaded. A potential is given by its
values on these faces, on the segments between two parallels and in the squares between two
doubled strands.

## Main results

* `Canon.LinkDiagram.sum_potentials_eq_sum_mixedPoint`
-/

noncomputable section

open Finset

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The extreme point of the grid of a crossing in the corner before a slot. -/
def gridCorner (j : D.Component → ℕ) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × ℕ × ℕ :=
  (x.1, if x.2 = 1 ∨ x.2 = 2 then D.strandCopies j (x.1, false) else 0,
    if x.2 = 2 ∨ x.2 = 3 then D.strandCopies j (x.1, true) else 0)

/-- The extreme corners at the two ends of a visit are those at its two slots. -/
theorem gridCorner_visit (j : D.Component → ℕ) (v : Fin D.numCrossings × Bool) :
    D.gridCorner j (v.1, D.inSlot v.1 v.2) = D.framePoint j v 0 0 ∧
      D.gridCorner j (D.turn (v.1, D.inSlot v.1 v.2)) = D.framePoint j v (D.strandCopies j v) 0 ∧
      D.gridCorner j (v.1, D.outSlot v.1 v.2) =
        D.framePoint j v (D.strandCopies j v) (D.crossedCopies j v) ∧
      D.gridCorner j (D.turn (v.1, D.outSlot v.1 v.2)) =
        D.framePoint j v 0 (D.crossedCopies j v) := by
  obtain ⟨c, b⟩ := v
  cases b <;> cases hp : D.isPositive c <;>
    simp [gridCorner, framePoint, crossedCopies, inSlot, outSlot, UnorientedDiagram.turn, hp]

/-- A glued function of the points gives one of the faces of the diagram. -/
theorem gridCorner_turn_edge {j : D.Component → ℕ} {α : Type*}
    {G : Fin D.numCrossings × ℕ × ℕ → α} (hG : D.IsGlued j G) (x : Fin D.numCrossings × Fin 4) :
    G (D.gridCorner j (D.turn (D.edge x))) = G (D.gridCorner j x) := by
  cases hx : D.isOutgoing x
  · have hy : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, hx]; rfl
    set v := D.visitOfSlot (D.edge x)
    have he : D.edge x = (v.1, D.outSlot v.1 v.2) := (D.outSlot_visitOfSlot hy).symm
    have hn : x = ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) := by
      rw [← D.edge_edge x, he]; exact D.edge_outSlot v.1 v.2
    rw [he, (D.gridCorner_visit j v).2.2.2]
    conv_rhs => rw [hn, (D.gridCorner_visit j (D.nextVisit v)).1]
    exact hG v 0 (Nat.zero_le _)
  · set v := D.visitOfSlot x
    have hv : x = (v.1, D.outSlot v.1 v.2) := (D.outSlot_visitOfSlot hx).symm
    rw [hv, D.edge_outSlot v.1 v.2]
    change G (D.gridCorner j (D.turn ((D.nextVisit v).1,
      D.inSlot (D.nextVisit v).1 (D.nextVisit v).2))) = G (D.gridCorner j (v.1, D.outSlot v.1 v.2))
    rw [(D.gridCorner_visit j (D.nextVisit v)).2.1, (D.gridCorner_visit j v).2.2.1,
      strandCopies_nextVisit]
    exact (hG v _ le_rfl).symm

/-- One parallel of the components in a set and two of the others. -/
abbrev mixedCopies (S : Finset D.Component) : D.Component → ℕ := fun i => if i ∈ S then 1 else 2

variable {D} {S : Finset D.Component}

theorem mixedCopies_pos (i : D.Component) : 0 < D.mixedCopies S i := by
  unfold mixedCopies; split_ifs <;> simp

theorem strandCopies_mixedCopies (v : Fin D.numCrossings × Bool) :
    D.strandCopies (D.mixedCopies S) v = if D.componentAt v ∈ S then 1 else 2 := rfl

/-- The value on the segment of a doubled strand at a slot. -/
def midValue (Z : Fin D.numCrossings × Bool → ZMod 2) (x : Fin D.numCrossings × Fin 4) : ZMod 2 :=
  Z (if D.isOutgoing x then D.visitOfSlot x else D.nextVisit.symm (D.visitOfSlot x))

variable (S) in
/-- The function of the points with given values on the faces, segments and squares. -/
def mixedPoint (F : Fin D.numCrossings × Fin 4 → ZMod 2) (Z : Fin D.numCrossings × Bool → ZMod 2)
    (O : Fin D.numCrossings → ZMod 2) (P : Fin D.numCrossings × ℕ × ℕ) : ZMod 2 :=
  if P.2.1 = 0 ∨ P.2.1 = D.strandCopies (D.mixedCopies S) (P.1, false) then
    if P.2.2 = 0 ∨ P.2.2 = D.strandCopies (D.mixedCopies S) (P.1, true) then F (extremeSlot D P)
    else midValue Z (P.1, if P.2.1 = 0 then 3 else 1)
  else if P.2.2 = 0 ∨ P.2.2 = D.strandCopies (D.mixedCopies S) (P.1, true) then
    midValue Z (P.1, if P.2.2 = 0 then 0 else 2)
  else O P.1

theorem midValue_slots (Z : Fin D.numCrossings × Bool → ZMod 2) (v : Fin D.numCrossings × Bool) :
    midValue Z (v.1, D.inSlot v.1 v.2) = Z (D.nextVisit.symm v) ∧
      midValue Z (v.1, D.outSlot v.1 v.2) = Z v := by
  simp [midValue, isOutgoing_inSlot, isOutgoing_outSlot, visitOfSlot_inSlot, visitOfSlot_outSlot]

/-- At the two ends of a visit. -/
theorem mixedPoint_framePoint (F : Fin D.numCrossings × Fin 4 → ZMod 2)
    (Z : Fin D.numCrossings × Bool → ZMod 2) (O : Fin D.numCrossings → ZMod 2)
    (v : Fin D.numCrossings × Bool) {g : ℕ} (hg : g ≤ D.strandCopies (D.mixedCopies S) v) :
    mixedPoint S F Z O (D.framePoint (D.mixedCopies S) v g 0) =
        (if g = 0 then F (v.1, D.inSlot v.1 v.2)
          else if g = D.strandCopies (D.mixedCopies S) v then
            F (D.turn (v.1, D.inSlot v.1 v.2))
          else Z (D.nextVisit.symm v)) ∧
      mixedPoint S F Z O
          (D.framePoint (D.mixedCopies S) v g (D.crossedCopies (D.mixedCopies S) v)) =
        (if g = 0 then F (D.turn (v.1, D.outSlot v.1 v.2))
          else if g = D.strandCopies (D.mixedCopies S) v then F (v.1, D.outSlot v.1 v.2)
          else Z v) := by
  obtain ⟨h1, h2⟩ := midValue_slots Z v
  rw [← h1, ← h2]
  obtain ⟨c, b⟩ := v
  rw [strandCopies_mixedCopies] at hg
  cases b <;> cases hp : D.isPositive c <;>
    by_cases hl : D.componentAt (c, false) ∈ S <;> by_cases hu : D.componentAt (c, true) ∈ S <;>
    simp [hl, hu] at hg <;> interval_cases g <;>
    simp [mixedPoint, framePoint, crossedCopies, extremeSlot, inSlot, outSlot,
      UnorientedDiagram.turn, strandCopies_mixedCopies, hp, hl, hu]

theorem isGlued_mixedPoint {F : Fin D.numCrossings × Fin 4 → ZMod 2}
    (hF : ∀ x, F (D.turn (D.edge x)) = F x) (Z : Fin D.numCrossings × Bool → ZMod 2)
    (O : Fin D.numCrossings → ZMod 2) : D.IsGlued (D.mixedCopies S) (mixedPoint S F Z O) := by
  intro v g hg
  rw [(mixedPoint_framePoint F Z O v hg).2,
    (mixedPoint_framePoint F Z O (D.nextVisit v)
      (hg.trans_eq (strandCopies_nextVisit v).symm)).1, strandCopies_nextVisit,
    Equiv.symm_apply_apply]
  have he := D.edge_outSlot v.1 v.2
  have h1 := hF (v.1, D.outSlot v.1 v.2)
  have h2 := hF ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2)
  rw [he] at h1
  rw [show D.edge ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
    (v.1, D.outSlot v.1 v.2) by
      rw [show ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
        D.edge (v.1, D.outSlot v.1 v.2) from he.symm, D.edge_edge]] at h2
  split_ifs
  · exact h2
  · exact h1.symm
  · rfl

/-- The values on faces, segments and squares of a potential: supported on the shaded ones. -/
structure IsMixedValues (σ : D.SublinkShading S) (F : Fin D.numCrossings × Fin 4 → ZMod 2)
    (Z : Fin D.numCrossings × Bool → ZMod 2) (O : Fin D.numCrossings → ZMod 2) : Prop where
  face : ∀ x, F (D.turn (D.edge x)) = F x
  face_supp : ∀ x, σ.shaded x = false → F x = 0
  segment_supp : ∀ v, D.componentAt v ∈ S ∨ σ.shaded (v.1, D.outSlot v.1 v.2) = true → Z v = 0
  square_supp : ∀ c, (D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S) ∨
    σ.shaded (c, 0) = false → O c = 0

variable (hj : ∀ i, 0 < D.mixedCopies S i) (s : (D.cable (D.mixedCopies S)).Shading)

theorem odd_mixedCopies_iff (i : D.Component) : Odd (D.mixedCopies S i) ↔ i ∈ S := by
  unfold mixedCopies; split_ifs with h <;> simp [h, Nat.odd_iff]

theorem gridCorner_le (j : D.Component → ℕ) (x : Fin D.numCrossings × Fin 4) :
    (D.gridCorner j x).2.1 ≤ D.strandCopies j (x.1, false) ∧
      (D.gridCorner j x).2.2 ≤ D.strandCopies j (x.1, true) := by
  unfold gridCorner; constructor <;> dsimp only <;> split_ifs <;> simp

theorem pointShaded_gridCorner_turn (hD : D.IsPlanar) (x : Fin D.numCrossings × Fin 4) :
    pointShaded hj s (D.gridCorner (D.mixedCopies S) (D.turn x)) =
      xor (pointShaded hj s (D.gridCorner (D.mixedCopies S) x))
        (decide (D.componentOf x ∈ S)) := by
  obtain ⟨c, i⟩ := x
  have h := fun y : Fin D.numCrossings × Fin 4 =>
    pointShaded_eq_xor (hj := hj) (s := s) hD y.1 (gridCorner_le (D.mixedCopies S) y).1
      (gridCorner_le (D.mixedCopies S) y).2
  refine (h (D.turn (c, i))).trans ?_
  rw [show pointShaded hj s (D.gridCorner (D.mixedCopies S) (c, i)) = _ from h (c, i),
    ← D.componentAt_visitOfSlot]
  fin_cases i <;>
    by_cases hl : D.componentAt (c, false) ∈ S <;> by_cases hu : D.componentAt (c, true) ∈ S <;>
    simp [gridCorner, UnorientedDiagram.turn, visitOfSlot, strandCopies_mixedCopies, hl, hu,
      Nat.odd_iff]

/-- The shading of the faces of the diagram by that of the cable. -/
def faceShading (hD : D.IsPlanar) : D.SublinkShading S where
  shaded x := pointShaded hj s (D.gridCorner (D.mixedCopies S) x)
  shaded_face := D.gridCorner_turn_edge (isGlued_pointShaded hD)
  shaded_turn := pointShaded_gridCorner_turn hj s hD

theorem pointShaded_eq_faceShading (hD : D.IsPlanar) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies (D.mixedCopies S) (c, false))
    (hY : Y ≤ D.strandCopies (D.mixedCopies S) (c, true)) :
    pointShaded hj s (c, X, Y) =
      xor ((faceShading hj s hD).shaded (c, 0)) (decide (Odd (X + Y))) := by
  rw [pointShaded_eq_xor hD c hX hY]
  simp [faceShading, gridCorner]

theorem mixedPoint_eq_zero (hD : D.IsPlanar) {F : Fin D.numCrossings × Fin 4 → ZMod 2}
    {Z : Fin D.numCrossings × Bool → ZMod 2} {O : Fin D.numCrossings → ZMod 2}
    (h : IsMixedValues (faceShading hj s hD) F Z O) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies (D.mixedCopies S) (c, false))
    (hY : Y ≤ D.strandCopies (D.mixedCopies S) (c, true))
    (hs : pointShaded hj s (c, X, Y) = false) : mixedPoint S F Z O (c, X, Y) = 0 := by
  rw [pointShaded_eq_faceShading hj s hD c hX hY] at hs
  set σ := faceShading hj s hD
  have hσ : ∀ i : Fin 4, σ.shaded (D.turn (c, i)) =
      xor (σ.shaded (c, i)) (decide (D.componentOf (c, i) ∈ S)) := fun i => σ.shaded_turn _
  have hcomp : ∀ i : Fin 4,
      D.componentOf (c, i) = D.componentAt (c, ![false, true, false, true] i) :=
    fun i => (D.componentAt_visitOfSlot (c, i)).symm
  have h0 := hσ 0
  have h1 := hσ 1
  have h2 := hσ 2
  simp only [hcomp, UnorientedDiagram.turn, show (0 : Fin 4) + 1 = 1 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl] at h0 h1 h2
  have hZ : ∀ i : Fin 4, D.componentAt (c, ![false, true, false, true] i) ∉ S →
      σ.shaded (c, i) = true → midValue Z (c, i) = 0 := fun i hi hsh => by
    have hi' : D.componentOf (c, i) ∉ S := by rwa [hcomp]
    unfold midValue
    cases hx : D.isOutgoing (c, i)
    · have hy : D.isOutgoing (D.edge (c, i)) = true := by rw [isOutgoing_edge, hx]; rfl
      set v := D.visitOfSlot (D.edge (c, i)) with hv
      have hn : D.nextVisit v = D.visitOfSlot (c, i) := by
        conv_rhs => rw [← D.edge_edge (c, i), ← D.outSlot_visitOfSlot hy]
        rfl
      simp only [Bool.false_eq_true, if_false]
      rw [← hn, Equiv.symm_apply_apply]
      refine h.segment_supp v (Or.inr ?_)
      rw [hv, D.outSlot_visitOfSlot hy]
      have h1 := σ.shaded_face (c, i)
      have h2 := σ.shaded_turn (D.edge (c, i))
      rw [h1, hsh, D.componentOf_edge, decide_eq_false hi', Bool.xor_false] at h2
      exact h2.symm
    · simp only [if_true]
      exact h.segment_supp _ (Or.inr (by rw [D.outSlot_visitOfSlot hx]; exact hsh))
  have hFz := fun i => h.face_supp (c, i)
  have hO := h.square_supp c
  by_cases hl : D.componentAt (c, false) ∈ S <;> by_cases hu : D.componentAt (c, true) ∈ S <;>
    simp [strandCopies_mixedCopies, hl, hu] at hX hY <;> simp [hl, hu] at h0 h1 h2 hO hZ <;>
    interval_cases X <;> interval_cases Y <;> cases hb : σ.shaded (c, 0) <;>
    simp [hb, Nat.odd_iff] at hs h0 h1 h2 hO <;>
    simp [h0] at h1 <;> simp [h1] at h2 <;>
    simp [mixedPoint, extremeSlot, strandCopies_mixedCopies, hl, hu] <;>
    first | exact hO | (apply hFz; assumption) | (apply hZ <;> assumption)

open Classical in
/-- A sum over the potentials of a function of their values at the points is the sum over the
values on the shaded faces, segments and squares. -/
theorem sum_potentials_eq_sum_mixedPoint (hD : D.IsPlanar) [Fintype (s.potentials (ZMod 2))]
    {M : Type*} [AddCommMonoid M] (w : (Fin D.numCrossings × ℕ × ℕ → ZMod 2) → M)
    (hw : ∀ G G' : Fin D.numCrossings × ℕ × ℕ → ZMod 2, (∀ c X Y,
      X ≤ D.strandCopies (D.mixedCopies S) (c, false) →
      Y ≤ D.strandCopies (D.mixedCopies S) (c, true) → G (c, X, Y) = G' (c, X, Y)) → w G = w G') :
    ∑ u : s.potentials (ZMod 2), w (pointValue hj s u.1) =
      ∑ p ∈ univ.filter (fun p : (Fin D.numCrossings × Fin 4 → ZMod 2) ×
          (Fin D.numCrossings × Bool → ZMod 2) × (Fin D.numCrossings → ZMod 2) =>
        IsMixedValues (faceShading hj s hD) p.1 p.2.1 p.2.2),
        w (mixedPoint S p.1 p.2.1 p.2.2) := by
  let j := D.mixedCopies S
  let face : (Fin D.numCrossings × ℕ × ℕ → ZMod 2) → Fin D.numCrossings × Fin 4 → ZMod 2 :=
    fun G x => G (D.gridCorner j x)
  let seg : (Fin D.numCrossings × ℕ × ℕ → ZMod 2) → Fin D.numCrossings × Bool → ZMod 2 :=
    fun G v => if D.componentAt v ∈ S then 0 else G (D.framePoint j v 1 (D.crossedCopies j v))
  let sq : (Fin D.numCrossings × ℕ × ℕ → ZMod 2) → Fin D.numCrossings → ZMod 2 :=
    fun G c => if D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S then 0
      else G (c, 1, 1)
  have hzero : ∀ (u : s.potentials (ZMod 2)) P, pointShaded hj s P = false →
      pointValue hj s u.1 P = 0 := fun u P hP => pointValue_eq_zero u.1 hP
  have hvalid : ∀ u : s.potentials (ZMod 2),
      IsMixedValues (faceShading hj s hD) (face (pointValue hj s u.1))
      (seg (pointValue hj s u.1)) (sq (pointValue hj s u.1)) := fun u =>
    ⟨D.gridCorner_turn_edge (isGlued_pointValue hD u.2), fun x hx => hzero u _ hx, fun v hv => by
      by_cases hm : D.componentAt v ∈ S
      · exact if_pos hm
      · simp only [seg, if_neg hm]
        refine hzero u _ ?_
        have hsh := hv.resolve_left hm
        have h2 : D.strandCopies j v = 2 := by simp [j, strandCopies_mixedCopies, hm]
        have e : D.gridCorner j (v.1, D.outSlot v.1 v.2) =
            D.framePoint j v 2 (D.crossedCopies j v) := by
          rw [(D.gridCorner_visit j v).2.2.1, h2]
        change pointShaded hj s (D.gridCorner j _) = true at hsh
        rw [e] at hsh
        have hP := fun g (hg : g ≤ D.strandCopies j v) =>
          pointShaded_eq_xor (hj := hj) (s := s) hD _
            (framePoint_le (j := j) v hg (le_refl (D.crossedCopies j v))).1
            (framePoint_le (j := j) v hg (le_refl (D.crossedCopies j v))).2
        obtain ⟨c, b⟩ := v
        have h3 := hP 1 (by omega)
        have h4 := hP 2 h2.ge
        cases b <;> cases hp : D.isPositive c <;>
          simp [framePoint, crossedCopies, hp, h2] at hsh h3 h4 ⊢ <;>
          rw [h4] at hsh <;> rw [h3] <;> revert hsh <;>
          cases pointShaded hj s (c, 0, 0) <;> simp [Nat.odd_iff] <;> omega,
    fun c hc => by
      by_cases hm : D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S
      · exact if_pos hm
      · simp only [sq, if_neg hm]
        refine hzero u _ ?_
        rw [not_or] at hm
        rw [pointShaded_eq_faceShading hj s hD c (by simp [strandCopies_mixedCopies, hm])
          (by simp [strandCopies_mixedCopies, hm]), hc.resolve_left (by tauto)]
        rfl⟩
  have hback : ∀ (u : s.potentials (ZMod 2)) c X Y, X ≤ D.strandCopies j (c, false) →
      Y ≤ D.strandCopies j (c, true) →
      mixedPoint S (face (pointValue hj s u.1)) (seg (pointValue hj s u.1))
        (sq (pointValue hj s u.1)) (c, X, Y) = pointValue hj s u.1 (c, X, Y) := by
    intro u c X Y hX hY
    set G := pointValue hj s u.1
    have hmid : ∀ v, D.componentAt v ∉ S → seg G v = G (D.framePoint j v 1 (D.crossedCopies j v)) ∧
        seg G (D.nextVisit.symm v) = G (D.framePoint j v 1 0) := fun v hv => by
      have hv' : D.componentAt (D.nextVisit.symm v) ∉ S := by
        rwa [← D.componentAt_nextVisit (D.nextVisit.symm v), Equiv.apply_symm_apply]
      refine ⟨if_neg hv, (if_neg hv').trans ?_⟩
      have := isGlued_pointValue (hj := hj) hD u.2 (D.nextVisit.symm v) 1
        (by simp [strandCopies_mixedCopies, hv'])
      rwa [Equiv.apply_symm_apply] at this
    by_cases hl : D.componentAt (c, false) ∈ S <;> by_cases hu : D.componentAt (c, true) ∈ S <;>
      simp [j, strandCopies_mixedCopies, hl, hu] at hX hY <;> interval_cases X <;>
      interval_cases Y <;>
      simp [mixedPoint, extremeSlot, strandCopies_mixedCopies, j, hl, hu, face, sq, gridCorner] <;>
      cases hp : D.isPositive c <;>
      simp [midValue, isOutgoing, visitOfSlot, hp] <;>
      first
        | (obtain ⟨h1, h2⟩ := hmid (c, false) hl
           simp [framePoint, crossedCopies, j, strandCopies_mixedCopies, hp, hu] at h1 h2
           first | exact h1 | exact h2)
        | (obtain ⟨h1, h2⟩ := hmid (c, true) hu
           simp [framePoint, crossedCopies, j, strandCopies_mixedCopies, hp, hl, hu] at h1 h2
           first | exact h1 | exact h2)
  refine sum_bij' (fun u _ => (face (pointValue hj s u.1), seg (pointValue hj s u.1),
      sq (pointValue hj s u.1)))
    (fun p hp => ⟨fun x => mixedPoint S p.1 p.2.1 p.2.2 (D.cornerPoint j x) +
        mixedPoint S p.1 p.2.1 p.2.2 (D.cornerPoint j ((D.cable j).turn x)), ?_⟩)
    (fun u _ => mem_filter.2 ⟨mem_univ _, hvalid u⟩) (fun _ _ => mem_univ _) (fun u _ => ?_)
    (fun p hp => ?_) (fun u _ => (hw _ _ (hback u)).symm)
  · have h := (mem_filter.1 hp).2
    refine add_turn_mem_potentials hj (isGlued_mixedPoint h.face _ _) fun x hx => ?_
    rw [shaded_eq_pointShaded (hj := hj) hD x] at hx
    have hle := cornerPoint_le (j := j) x
    exact mixedPoint_eq_zero hj s hD h _ hle.1 hle.2 hx
  · refine Subtype.ext (funext fun x => ?_)
    conv_rhs => rw [eq_pointValue_add (hj := hj) hD u.2 x]
    exact congrArg₂ (· + ·) (hback u _ _ _ (cornerPoint_le x).1 (cornerPoint_le x).2)
      (hback u _ _ _ (cornerPoint_le _).1 (cornerPoint_le _).2)
  · have h := (mem_filter.1 hp).2
    have h0 : ∀ x, s.shaded x = false →
        mixedPoint S p.1 p.2.1 p.2.2 (D.cornerPoint j x) = 0 := fun x hx => by
      rw [shaded_eq_pointShaded (hj := hj) hD x] at hx
      exact mixedPoint_eq_zero hj s hD h _ (cornerPoint_le x).1 (cornerPoint_le x).2 hx
    have hG := fun c X Y hX hY => pointValue_add_turn (hj := hj) (s := s) hD h0 c (X := X) (Y := Y)
      hX hY
    refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun v => ?_) (funext fun c => ?_))
    · show pointValue hj s _ (D.gridCorner j x) = p.1 x
      refine (hG x.1 _ _ (gridCorner_le j x).1 (gridCorner_le j x).2).trans ?_
      obtain ⟨c, i⟩ := x
      fin_cases i <;>
        by_cases hl : D.componentAt (c, false) ∈ S <;>
        by_cases hu : D.componentAt (c, true) ∈ S <;>
        simp [mixedPoint, extremeSlot, gridCorner, j, strandCopies_mixedCopies, hl, hu]
    · show seg _ v = p.2.1 v
      by_cases hm : D.componentAt v ∈ S
      · rw [show seg _ v = 0 from if_pos hm, h.segment_supp v (Or.inl hm)]
      · have h1 : 1 ≤ D.strandCopies j v := hj _
        refine (if_neg hm).trans ?_
        have hle := framePoint_le (j := j) v h1 (le_refl (D.crossedCopies j v))
        refine (hG _ _ _ hle.1 hle.2).trans ?_
        refine ((mixedPoint_framePoint p.1 p.2.1 p.2.2 v h1).2).trans ?_
        simp [strandCopies_mixedCopies, hm]
    · show sq _ c = p.2.2 c
      by_cases hm : D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S
      · rw [show sq _ c = 0 from if_pos hm, h.square_supp c (Or.inl hm)]
      · refine (if_neg hm).trans ?_
        rw [not_or] at hm
        refine (hG c 1 1 (hj _) (hj _)).trans ?_
        simp [mixedPoint, strandCopies_mixedCopies, hm]

end Canon.LinkDiagram
