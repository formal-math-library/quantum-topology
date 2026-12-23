import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.Cable.Grid
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketDivisibility
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Kink

/-!
# The order along the twofold cable of a cut diagram

A knot diagram is cut at a parameter of its knot that lies over no crossing. Along each of the two
parallels of the cut diagram the edges of the twofold cable lead from one visit of a crossing to
the next, and from the ends of the box to the first and the last visit.

## Main definitions

* `Canon.LinkDiagram.IsCutOrder`: a cut of the diagram at a place in the order of its visits.

## Main results

* `Canon.LinkDiagram.exists_isCutOrder`
* `Canon.LinkDiagram.IsCutOrder.cableStep_out` and its companions at the ends of the box.
-/

noncomputable section

open Set Function
open scoped Topology

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

/-- `K` is the diagram cut open at a place such that the visits come in the order of `x` from the
second end to the first, its crossings being those of the diagram by `ψ`. -/
structure IsCutOrder (D : LinkDiagram) (K : CutDiagram)
    (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (x : Fin D.numCrossings × Bool → ℝ) : Prop where
  injective : Injective x
  closeEdge : ∀ y, D.edge (Prod.map ψ id y) = Prod.map ψ id (K.closeEdge y)
  first : ∀ v, (∀ w, x v ≤ x w) → K.edge (.inr 1) = .inl (ψ.symm v.1, D.inSlot v.1 v.2)
  last : ∀ v, (∀ w, x w ≤ x v) → K.edge (.inr 0) = .inl (ψ.symm v.1, D.outSlot v.1 v.2)
  step : ∀ v w, x v < x w → (∀ u, x u ∉ Ioo (x v) (x w)) →
    K.edge (.inl (ψ.symm v.1, D.outSlot v.1 v.2)) = .inl (ψ.symm w.1, D.inSlot w.1 w.2)
  none : IsEmpty (Fin D.numCrossings × Bool) → K.edge (.inr 0) = .inr 1

lemma inSlot_ne_outSlot (v w : Fin D.numCrossings × Bool) :
    ((v.1, D.outSlot v.1 v.2) : Fin D.numCrossings × Fin 4) ≠ (w.1, D.inSlot w.1 w.2) := by
  intro h
  obtain ⟨c, b⟩ := v
  obtain ⟨c', b'⟩ := w
  simp only [Prod.ext_iff] at h
  obtain ⟨rfl, h⟩ := h
  revert h
  simp only [outSlot, inSlot]
  cases D.isPositive c <;> cases b <;> cases b' <;> decide

lemma visit_eq_of_outSlot {v w : Fin D.numCrossings × Bool}
    (h : ((v.1, D.outSlot v.1 v.2) : Fin D.numCrossings × Fin 4) = (w.1, D.outSlot w.1 w.2)) :
    v = w := by
  obtain ⟨c, b⟩ := v
  obtain ⟨c', b'⟩ := w
  simp only [Prod.ext_iff] at h
  obtain ⟨rfl, h⟩ := h
  revert h
  simp only [outSlot]
  cases D.isPositive c <;> cases b <;> cases b' <;> simp

variable {L : Link} (W : D.Drawing L)

/-- The parameter of a visit in the period that starts at `c`. -/
def Drawing.cutParam (c : ℝ) (v : Fin D.numCrossings × Bool) : ℝ :=
  c + Int.fract ((W.strand v).2 - c)

lemma Drawing.exists_cutParam_eq (c : ℝ) (v : Fin D.numCrossings × Bool) :
    ∃ k : ℤ, W.cutParam c v = (W.strand v).2 + k :=
  ⟨-⌊(W.strand v).2 - c⌋, by simp only [cutParam, Int.fract]; push_cast; ring⟩

lemma Drawing.cutParam_mem {c : ℝ} (hc : ∀ v (k : ℤ), (W.strand v).2 ≠ c + k)
    (v : Fin D.numCrossings × Bool) : W.cutParam c v ∈ Ioo c (c + 1) := by
  refine ⟨?_, by simp [cutParam, Int.fract_lt_one]⟩
  rcases (Int.fract_nonneg ((W.strand v).2 - c)).eq_or_lt with h | h
  · exact absurd (show (W.strand v).2 = c + ⌊(W.strand v).2 - c⌋ by
      simp only [Int.fract] at h; linarith) (hc v _)
  · simp only [cutParam]; linarith

/-- A drawn knot diagram cut at a parameter that is not that of a visit. -/
theorem exists_isCutOrder (hK : L.IsKnot) (hD : D.IsKnotDiagram) {c : ℝ}
    (hc : ∀ v (k : ℤ), (W.strand v).2 ≠ c + k) :
    ∃ (K : CutDiagram) (ψ : Fin K.numCrossings ≃ Fin D.numCrossings),
      IsCutOrder D K ψ (W.cutParam c) := by
  have : Subsingleton (Fin L.numComponents) := by
    rw [show L.numComponents = 1 from hK]; infer_instance
  set x := W.cutParam c
  have hx : Injective x := fun v w h => W.injective (Prod.ext (Subsingleton.elim _ _) (by
    have hv := ((W.mem_range _).1 ⟨v, rfl⟩).1
    have hw := ((W.mem_range _).1 ⟨w, rfl⟩).1
    obtain ⟨k, hk⟩ := W.exists_cutParam_eq c v
    obtain ⟨l, hl⟩ := W.exists_cutParam_eq c w
    rw [← Int.fract_eq_self.2 hv, ← Int.fract_eq_self.2 hw]
    exact Int.fract_eq_fract.2 ⟨l - k, by push_cast; linarith [h]⟩))
  by_cases hn : D.numCrossings = 0
  · have hempty : IsEmpty (Fin D.numCrossings × Bool) := by rw [hn]; infer_instance
    exact ⟨CutDiagram.strand, finCongr hn.symm, hx, fun y => y.1.elim0,
      fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v, fun _ => Equiv.swap_apply_left _ _⟩
  have : Nonempty (Fin D.numCrossings × Bool) := ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, false)⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min x
  obtain ⟨v₁, hv₁⟩ := Finite.exists_max x
  -- the edge out of a visit leads to the visit with the smallest gap
  have hnext : ∀ v w, (∀ u, circleGap (x v) (x w) ≤ circleGap (x v) (x u)) →
      D.edge (v.1, D.outSlot v.1 v.2) = (w.1, D.inSlot w.1 w.2) := by
    intro v w hmin
    obtain ⟨c', b', he, -, δ, hδ, hδ1, ⟨k, hk⟩, hgap⟩ := W.next v.1 v.2
    refine he.trans ?_
    have hgx : ∀ u, circleGap (x v) (x u) = circleGap (W.strand v).2 (W.strand u).2 := fun u => by
      obtain ⟨i, hi⟩ := W.exists_cutParam_eq c v
      obtain ⟨j, hj⟩ := W.exists_cutParam_eq c u
      rw [show x v = _ from hi, show x u = _ from hj, circleGap_add_int_left,
        circleGap_add_int_right]
    have hd : circleGap (x v) (x (c', b')) = δ := by
      rw [hgx]; exact circleGap_eq hδ hδ1 ⟨k, hk⟩
    have hw : δ ≤ circleGap (x v) (x w) := by
      by_contra hlt
      rw [not_le, hgx] at hlt
      obtain ⟨l, hl⟩ := exists_add_circleGap (W.strand v).2 (W.strand w).2
      refine hgap _ ⟨lt_add_of_pos_right _ (circleGap_pos _ _), by linarith⟩ ?_
      have hdw := ((W.mem_range _).1 ⟨w, rfl⟩).2
      rw [show (W.strand (v.1, v.2)).1 = (W.strand w).1 from Subsingleton.elim _ _]
      show L.IsDoublePoint ((W.strand w).1, (W.strand v).2 + circleGap _ _)
      rw [hl]
      exact (L.isDoublePoint_iff_of_eq_add_int _ _ l).2 hdw
    have heq : circleGap (x v) (x w) = circleGap (x v) (x (c', b')) :=
      le_antisymm (hmin _) (hd.trans_le hw)
    obtain ⟨i, hi⟩ := exists_add_circleGap (x v) (x w)
    obtain ⟨j, hj⟩ := exists_add_circleGap (x v) (x (c', b'))
    have hdiff : x w + i = x (c', b') + j := by rw [← hi, ← hj, heq]
    have hij : i = j := by
      have h1 := W.cutParam_mem hc w
      have h2 := W.cutParam_mem hc (c', b')
      have : |((i - j : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hdiff]
      have := Int.abs_lt_one_iff.1 (by exact_mod_cast this : |i - j| < 1)
      omega
    have hwv : w = (c', b') := hx (by rw [hij] at hdiff; linarith)
    rw [hwv]
  have hmem := fun v => W.cutParam_mem hc v
  have hgap : ∀ v u, circleGap (x v) (x u) = if x v < x u then x u - x v else x u - x v + 1 :=
    fun v u => by
      have h1 := hmem v
      have h2 := hmem u
      split_ifs with h
      · exact circleGap_eq (by linarith) (by linarith [h1.1, h2.2]) ⟨0, by push_cast; ring⟩
      · exact circleGap_eq (by linarith [h1.2, h2.1]) (by linarith [not_lt.1 h])
          ⟨1, by push_cast; ring⟩
  have hwrap : D.edge (v₁.1, D.outSlot v₁.1 v₁.2) = (v₀.1, D.inSlot v₀.1 v₀.2) := by
    refine hnext _ _ fun u => ?_
    rw [hgap, hgap, if_neg (hv₁ v₀).not_gt, if_neg (hv₁ u).not_gt]
    linarith [hv₀ u]
  have hx₀ : D.edge (v₀.1, D.inSlot v₀.1 v₀.2) = (v₁.1, D.outSlot v₁.1 v₁.2) := by
    rw [← hwrap, D.edge_edge]
  refine ⟨UnorientedDiagram.cutAt hD (v₀.1, D.inSlot v₀.1 v₀.2), Equiv.refl _, hx, fun y => ?_,
    fun v hv => ?_, fun v hv => ?_, fun v w hvw hno => ?_, fun h => isEmptyElim v₀⟩
  · exact (UnorientedDiagram.closeEdge_cutAt hD y).symm
  · obtain rfl : v = v₀ := hx (le_antisymm (hv v₀) (hv₀ v))
    rfl
  · obtain rfl : v = v₁ := hx (le_antisymm (hv₁ v) (hv v₁))
    exact congrArg Sum.inl hx₀
  · have he : D.edge (v.1, D.outSlot v.1 v.2) = (w.1, D.inSlot w.1 w.2) := by
      refine hnext _ _ fun u => ?_
      rw [hgap, hgap, if_pos hvw]
      split_ifs with h
      · exact le_of_not_gt fun hlt => hno u ⟨h, by linarith⟩
      · linarith [hv₀ u, (hmem w).2, (hmem u).1]
    refine (UnorientedDiagram.cutStep_inl_of_ne (D := D.toUnorientedDiagram)
      (inSlot_ne_outSlot v v₀) ?_).trans (congrArg Sum.inl he)
    rw [hx₀]
    intro e
    exact absurd (hv₁ w) (not_le.2 (visit_eq_of_outSlot e ▸ hvw))

/-- A point of the cable at a visit of the diagram on the parallel `k`, at place `p`, is that of
its way in. -/
theorem visitPoint_eq_gridPos (v : Fin D.numCrossings × Bool) (k p : Fin 2) :
    D.visitPoint 2 v k p = (v.1, CutDiagram.gridPos (D.inSlot v.1 v.2) (k, p)) := by
  obtain ⟨c, b⟩ := v
  simp only [CutDiagram.gridPos_eq]
  cases b <;> cases h : D.isPositive c <;> simp [visitPoint, inSlot, h]

lemma outSlot_eq_inSlot_add_two (v : Fin D.numCrossings × Bool) :
    D.outSlot v.1 v.2 = D.inSlot v.1 v.2 + 2 := by
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;> simp [outSlot, inSlot, h]

variable {K : CutDiagram} {ψ : Fin K.numCrossings ≃ Fin D.numCrossings}
  {x : Fin D.numCrossings × Bool → ℝ}

/-- The grid point of a visit of the cable, in the cut diagram. -/
def cablePoint (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (v : Fin D.numCrossings × Bool)
    (k p : Fin 2) : Fin K.numCrossings × Fin 2 × Fin 2 :=
  (ψ.symm v.1, (D.visitPoint 2 v k p).2)

/-- The slot by which a visit of the cable is entered. -/
def cableIn (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (v : Fin D.numCrossings × Bool)
    (k p : Fin 2) : K.CablePoint 2 :=
  .inl (.inl (cablePoint ψ v k p, D.inSlot v.1 v.2))

/-- The slot by which a visit of the cable is left. -/
def cableOut (ψ : Fin K.numCrossings ≃ Fin D.numCrossings) (v : Fin D.numCrossings × Bool)
    (k p : Fin 2) : K.CablePoint 2 :=
  .inl (.inl (cablePoint ψ v k p, D.outSlot v.1 v.2))

lemma cableIn_zero (v : Fin D.numCrossings × Bool) (k : Fin 2) :
    cableIn ψ v k 0 = K.port (.inl (ψ.symm v.1, D.inSlot v.1 v.2)) k := by
  simp [cableIn, cablePoint, visitPoint_eq_gridPos, CutDiagram.port]

lemma cableOut_one (v : Fin D.numCrossings × Bool) (k : Fin 2) :
    cableOut ψ v k 1 = K.port (.inl (ψ.symm v.1, D.outSlot v.1 v.2)) k.rev := by
  simp [cableOut, cablePoint, visitPoint_eq_gridPos, CutDiagram.port,
    outSlot_eq_inSlot_add_two, CutDiagram.gridPos_add_two]

/-- The visit `(v, p)` comes before `(w, q)` on a parallel. -/
def IsBefore (x : Fin D.numCrossings × Bool → ℝ) (a b : (Fin D.numCrossings × Bool) × Fin 2) :
    Prop :=
  x a.1 < x b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

variable (h : IsCutOrder D K ψ x)
include h

/-- On a parallel the edge out of a visit leads into the next. -/
theorem IsCutOrder.cableStep_out (k : Fin 2) {v w : Fin D.numCrossings × Bool} {p q : Fin 2}
    (hlt : IsBefore x (v, p) (w, q))
    (hno : ∀ u r, ¬ (IsBefore x (v, p) (u, r) ∧ IsBefore x (u, r) (w, q))) :
    K.cableStep 2 (cableOut ψ v k p) = cableIn ψ w k q := by
  match p with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : w = v ∧ q = 1 := by
      rcases hlt with hlt | ⟨hvw, hpq⟩
      · exact absurd ⟨.inr ⟨rfl, by simp⟩, .inl hlt⟩ (hno v 1)
      · exact ⟨hvw.symm, by change (0 : Fin 2) < q at hpq; omega⟩
    simp only [cableOut, cableIn, cablePoint, visitPoint_eq_gridPos, outSlot_eq_inSlot_add_two]
    exact K.cableStep_inner' _ _ _ 0 1 rfl
  | 1 =>
    have hxw : x v < x w := by
      rcases hlt with hlt | ⟨-, hpq⟩
      · exact hlt
      · exact absurd hpq (by simp only; omega)
    obtain rfl : q = 0 := by
      by_contra hq
      exact hno w 0 ⟨.inl hxw, .inr ⟨rfl, by simp only; omega⟩⟩
    rw [cableOut_one, K.cableStep_port, Fin.rev_rev,
      h.step v w hxw fun u hu => hno u 0 ⟨.inl hu.1, .inl hu.2⟩, ← cableIn_zero]

/-- The top of the box leads into the first visit. -/
theorem IsCutOrder.cableStep_top (k : Fin 2) {v : Fin D.numCrossings × Bool} {p : Fin 2}
    (hno : ∀ u r, ¬ IsBefore x (u, r) (v, p)) :
    K.cableStep 2 (.inr (.inr k)) = cableIn ψ v k p := by
  obtain rfl : p = 0 := by
    by_contra hp
    exact hno v 0 (.inr ⟨rfl, by simp only; omega⟩)
  show K.port (K.edge (.inr 1)) k = _
  rw [h.first v fun w => not_lt.1 fun hlt => hno w 0 (.inl hlt), cableIn_zero]

/-- The bottom of the box leads out of the last visit. -/
theorem IsCutOrder.cableStep_bottom (k : Fin 2) {v : Fin D.numCrossings × Bool} {p : Fin 2}
    (hno : ∀ u r, ¬ IsBefore x (v, p) (u, r)) :
    K.cableStep 2 (.inr (.inl k)) = cableOut ψ v k p := by
  obtain rfl : p = 1 := by
    by_contra hp
    exact hno v 1 (.inr ⟨rfl, by simp only; omega⟩)
  show K.port (K.edge (.inr 0)) k.rev = _
  rw [h.last v fun w => not_lt.1 fun hlt => hno w 0 (.inl hlt), cableOut_one]

/-- Without crossings the bottom of the box leads straight to its top. -/
theorem IsCutOrder.cableStep_none (k : Fin 2) (he : IsEmpty (Fin D.numCrossings × Bool)) :
    K.cableStep 2 (.inr (.inl k)) = .inr (.inr k) := by
  show K.port (K.edge (.inr 0)) k.rev = _
  rw [h.none he]
  simp [CutDiagram.port]

end Canon.LinkDiagram
