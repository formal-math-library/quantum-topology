import Canon.Other.Proofs.Lemmas.Knot.Cable.Faces
import Canon.Other.Proofs.Lemmas.Knot.Crossing.Differences

/-!
# The shaded faces of a cable with evenly many parallels

When every component has an even positive number of parallels, the corners of odd coordinate sum
in the grids can be shaded. The shaded faces are then one for each visit of the cable with half as
many parallels: a pair of neighbouring parallels between two of the pairs crossing it.
-/

noncomputable section

open Finset

namespace Canon

namespace LinkDiagram

open QHolonomicity (slotPoint slotPoint_edge_symm)

variable {D : LinkDiagram}

section Parity

variable {j : D.Component → ℕ}

/-- In the frame of a visit the coordinate sum has the parity of gap plus place, all numbers of
parallels being even. -/
theorem odd_framePoint (heven : ∀ i, Even (j i)) (v : Fin D.numCrossings × Bool) {g q : ℕ}
    (hg : g ≤ D.strandCopies j v) (hq : q ≤ D.crossedCopies j v) :
    Odd ((D.framePoint j v g q).2.1 + (D.framePoint j v g q).2.2) ↔ Odd (g + q) := by
  have hS : Even (D.strandCopies j v) := heven _
  have hC : Even (D.crossedCopies j v) := heven _
  rw [Nat.even_iff] at hS hC
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;> simp [framePoint, h] <;>
    simp only [Nat.odd_iff] <;> omega

variable (D j) in
/-- The shading of the corners of odd coordinate sum of a cable with evenly many parallels. A
parallel keeps its number between two grids, also past crossings with deleted components. -/
def parityShading (heven : ∀ i, Even (j i)) : (D.cable j).Shading :=
  have hturn : ∀ x, decide (Odd ((D.cornerPoint j ((D.cable j).turn x)).2.1 +
      (D.cornerPoint j ((D.cable j).turn x)).2.2)) =
      !decide (Odd ((D.cornerPoint j x).2.1 + (D.cornerPoint j x).2.2)) := by
    intro x
    obtain ⟨⟨c, k, p⟩, hx⟩ := (D.cableNumbering j).surjective x.1
    obtain ⟨y, i⟩ := x
    obtain rfl : _ = y := hx
    rw [UnorientedDiagram.turn]
    erw [cornerPoint_numbering, cornerPoint_numbering]
    rw [← decide_not, decide_eq_decide]
    fin_cases i <;> simp [Nat.odd_iff] <;> omega
  have hface : ∀ x, decide (Odd ((D.cornerPoint j ((D.cable j).turn ((D.cable j).edge x))).2.1 +
      (D.cornerPoint j ((D.cable j).turn ((D.cable j).edge x))).2.2)) =
      decide (Odd ((D.cornerPoint j x).2.1 + (D.cornerPoint j x).2.2)) := by
    intro x
    have key : ∀ (a : D.CableVisit j) (e : ℕ), e ≤ 1 →
        (Odd ((D.framePoint j a.1 (a.2.1 + e) (a.2.2 + 1)).2.1 +
            (D.framePoint j a.1 (a.2.1 + e) (a.2.2 + 1)).2.2) ↔
          Odd ((D.framePoint j (D.cableSuccessor j a).1 ((D.cableSuccessor j a).2.1 + e)
              (D.cableSuccessor j a).2.2).2.1 +
            (D.framePoint j (D.cableSuccessor j a).1 ((D.cableSuccessor j a).2.1 + e)
              (D.cableSuccessor j a).2.2).2.2)) := by
      intro a e he
      have h1 := a.2.1.isLt
      have h2 := a.2.2.isLt
      have h3 := (D.cableSuccessor j a).2.1.isLt
      have h4 := (D.cableSuccessor j a).2.2.isLt
      rw [odd_framePoint heven _ (by omega) (by omega),
        odd_framePoint heven _ (by omega) (by omega)]
      by_cases h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
      · rw [show D.cableSuccessor j a = ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩ from dif_pos h]
      · rw [show D.cableSuccessor j a = _ from dif_neg h]
        have : Even (D.crossedCopies j a.1) := heven _
        rw [Nat.even_iff] at this
        simp only [Nat.odd_iff, Fin.val_cast]
        omega
    obtain ⟨⟨a, o⟩, rfl⟩ := (slotPoint D j).symm.surjective x
    rw [decide_eq_decide]
    cases o
    · obtain ⟨b, rfl⟩ := (D.cableSuccessor j).surjective a
      rw [← slotPoint_edge_symm D j b, UnorientedDiagram.edge_edge, slotPoint_edge_symm D j b,
        (cornerPoint_slotPoint _ _).1, (cornerPoint_slotPoint _ _).2]
      simpa using key b 0 zero_le_one
    · rw [slotPoint_edge_symm D j a, (cornerPoint_slotPoint _ _).1, (cornerPoint_slotPoint _ _).2]
      simpa using (key a 1 le_rfl).symm
  { shaded := fun x => decide (Odd ((D.cornerPoint j x).2.1 + (D.cornerPoint j x).2.2))
    shaded_edge := fun x => by
      have h := hface x
      rw [hturn] at h
      rw [← h, Bool.not_not]
    shaded_turn := hturn }

theorem shaded_parityShading (heven : ∀ i, Even (j i))
    (x : Fin (D.cable j).numCrossings × Fin 4) :
    (D.parityShading j heven).shaded x =
      decide (Odd ((D.cornerPoint j x).2.1 + (D.cornerPoint j x).2.2)) := rfl

/-- A point of odd coordinate sum is the middle of a pair of parallels, with an even place. -/
theorem exists_framePoint_eq (heven : ∀ i, Even (j i)) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true))
    (hodd : Odd (X + Y)) : ∃ v g q, Odd g ∧ Even q ∧ g ≤ D.strandCopies j v ∧
      q ≤ D.crossedCopies j v ∧ D.framePoint j v g q = (c, X, Y) := by
  have hA : Even (D.strandCopies j (c, false)) := heven _
  have hB : Even (D.strandCopies j (c, true)) := heven _
  rw [Nat.even_iff] at hA hB
  rw [Nat.odd_iff] at hodd
  by_cases hXo : Odd X
  · exact ⟨(c, false), X, Y, hXo, by rw [Nat.odd_iff] at hXo; rw [Nat.even_iff]; omega, hX,
      hY, rfl⟩
  rw [Nat.odd_iff] at hXo
  cases h : D.isPositive c
  · refine ⟨(c, true), Y, D.strandCopies j (c, false) - X, ?_, ?_, hY, Nat.sub_le _ _, ?_⟩
    · rw [Nat.odd_iff]; omega
    · rw [Nat.even_iff]; omega
    · simp [framePoint, h, crossedCopies, Nat.sub_sub_self hX]
  · refine ⟨(c, true), D.strandCopies j (c, true) - Y, X, ?_, ?_, Nat.sub_le _ _, hX, ?_⟩
    · rw [Nat.odd_iff]; omega
    · rw [Nat.even_iff]; omega
    · simp [framePoint, h, Nat.sub_sub_self hY]

end Parity

section Band

/-- The numbers of parallels that are twice the given ones. -/
abbrev evenCopies (h : D.Component → ℕ) (i : D.Component) : ℕ := 2 * h i

variable (h : D.Component → ℕ) {R : Type*} [Zero R]

/-- The value at the place `n` along the pair of parallels `m` of a visit, for values given where
the visits of the cable with half as many parallels are left. -/
def endValue (z : D.CableVisit h → R) (v : Fin D.numCrossings × Bool) (m n : ℕ) : R :=
  if hm : m < D.strandCopies h v then
    if hn : 0 < n ∧ n ≤ D.crossedCopies h v then z ⟨v, ⟨m, hm⟩, ⟨n - 1, by omega⟩⟩
    else if hn0 : n = 0 ∧ 0 < D.crossedCopies h v then
      z ((D.cableSuccessor h).symm ⟨v, ⟨m, hm⟩, ⟨0, hn0.2⟩⟩)
    else 0
  else 0

/-- The function of the points of the grids with the given values at the ends of the pairs of
parallels, zero at the points of even coordinate sum. -/
def bandValue (z : D.CableVisit h → R) (P : Fin D.numCrossings × ℕ × ℕ) : R :=
  if Odd P.2.1 ∧ Even P.2.2 then endValue h z (P.1, false) (P.2.1 / 2) (P.2.2 / 2)
  else if Even P.2.1 ∧ Odd P.2.2 then
    if D.isPositive P.1 then
      endValue h z (P.1, true) ((2 * D.strandCopies h (P.1, true) - P.2.2) / 2) (P.2.1 / 2)
    else endValue h z (P.1, true) (P.2.2 / 2) ((2 * D.strandCopies h (P.1, false) - P.2.1) / 2)
  else 0

theorem endValue_zero (z : D.CableVisit h → R) (hh : ∀ i, 0 < h i)
    (v : Fin D.numCrossings × Bool) {m : ℕ} (hm : m < D.strandCopies h v) :
    endValue h z v m 0 =
      z ((D.cableSuccessor h).symm ⟨v, ⟨m, hm⟩, ⟨0, crossedCopies_pos hh v⟩⟩) := by
  rw [endValue, dif_pos hm, dif_neg (fun hn => lt_irrefl _ hn.1),
    dif_pos ⟨rfl, crossedCopies_pos hh v⟩]

theorem endValue_succ (z : D.CableVisit h → R) (a : D.CableVisit h) :
    endValue h z a.1 a.2.1 ((a.2.2 : ℕ) + 1) = z a := by
  rw [endValue, dif_pos a.2.1.isLt, dif_pos ⟨Nat.succ_pos _, a.2.2.isLt⟩]
  exact congrArg z (D.cableVisit_ext h rfl rfl (by simp))

/-- Before a visit the value is the one where its predecessor is left. -/
theorem endValue_self (z : D.CableVisit h → R) (a : D.CableVisit h) :
    endValue h z a.1 a.2.1 a.2.2 = z ((D.cableSuccessor h).symm a) := by
  by_cases hp : (a.2.2 : ℕ) = 0
  · rw [endValue, dif_pos a.2.1.isLt, dif_neg (by omega), dif_pos ⟨hp, a.2.2.pos⟩]
    exact congrArg _ (congrArg _ (D.cableVisit_ext h rfl rfl hp.symm))
  · rw [endValue, dif_pos a.2.1.isLt, dif_pos ⟨Nat.pos_of_ne_zero hp, a.2.2.isLt.le⟩]
    refine congrArg z ((Equiv.eq_symm_apply _).2 ?_)
    have := a.2.2.isLt
    rw [show D.cableSuccessor h ⟨a.1, ⟨a.2.1, a.2.1.isLt⟩, ⟨(a.2.2 : ℕ) - 1, by omega⟩⟩ = _
      from
      dif_pos (show (a.2.2 : ℕ) - 1 + 1 < D.crossedCopies h a.1 by omega)]
    exact D.cableVisit_ext h rfl rfl (by simp; omega)

theorem strandCopies_two_mul (v : Fin D.numCrossings × Bool) :
    D.strandCopies (evenCopies h) v = 2 * D.strandCopies h v := rfl

theorem crossedCopies_two_mul (v : Fin D.numCrossings × Bool) :
    D.crossedCopies (evenCopies h) v = 2 * D.crossedCopies h v := rfl

theorem even_two_mul_apply (i : D.Component) : Even (2 * h i) := even_two_mul _

theorem two_mul_apply_pos (hh : ∀ i, 0 < h i) (i : D.Component) : 0 < 2 * h i :=
  Nat.mul_pos two_pos (hh i)

/-- The shading of the corners of odd coordinate sum, for twice the given numbers of parallels. -/
abbrev evenShading : (D.cable (evenCopies h)).Shading :=
  D.parityShading _ (even_two_mul_apply h)

theorem bandValue_eq_zero (z : D.CableVisit h → R) {P : Fin D.numCrossings × ℕ × ℕ}
    (hP : ¬ Odd (P.2.1 + P.2.2)) : bandValue h z P = 0 := by
  simp only [Nat.odd_iff] at hP
  rw [bandValue, if_neg fun he => ?_, if_neg fun he => ?_] <;>
    (simp only [Nat.odd_iff, Nat.even_iff] at he; omega)

/-- The value in the middle of a pair of parallels at an even place. -/
theorem bandValue_framePoint (z : D.CableVisit h → R) (v : Fin D.numCrossings × Bool) {g q : ℕ}
    (hg : g ≤ D.strandCopies (evenCopies h) v) (hq : q ≤ D.crossedCopies (evenCopies h) v)
    (hgo : Odd g) (hqe : Even q) :
    bandValue h z (D.framePoint (evenCopies h) v g q) = endValue h z v (g / 2) (q / 2) := by
  have hS := strandCopies_two_mul h v
  have hC := crossedCopies_two_mul h v
  obtain ⟨c, b⟩ := v
  cases b
  · simp [framePoint, bandValue, hgo, hqe]
  rw [Nat.odd_iff] at hgo
  rw [Nat.even_iff] at hqe
  cases hp : D.isPositive c
  · simp only [framePoint, hp, bandValue, if_true, Bool.false_eq_true, if_false]
    rw [if_neg (fun he => by simp only [Nat.odd_iff, Nat.even_iff] at he; omega),
      if_pos (by simp only [Nat.odd_iff, Nat.even_iff]; omega)]
    congr 1
    change (2 * D.crossedCopies h (c, true) - _) / 2 = _
    omega
  · simp only [framePoint, hp, bandValue, if_true]
    rw [if_neg (fun he => by simp only [Nat.odd_iff, Nat.even_iff] at he; omega),
      if_pos (by simp only [Nat.odd_iff, Nat.even_iff]; omega)]
    congr 1
    omega

theorem isGlued_bandValue (z : D.CableVisit h → R) (hh : ∀ i, 0 < h i) :
    D.IsGlued (evenCopies h) (bandValue h z) := by
  intro v g hg
  have hg' := hg.trans_eq (strandCopies_nextVisit (j := (evenCopies h)) v).symm
  rcases Nat.even_or_odd g with he | ho
  · rw [bandValue_eq_zero, bandValue_eq_zero]
    · rw [odd_framePoint (even_two_mul_apply h) _ hg' (Nat.zero_le _)]
      simpa using he
    · rw [odd_framePoint (even_two_mul_apply h) _ hg le_rfl, crossedCopies_two_mul,
        Nat.not_odd_iff_even]
      exact he.add (even_two_mul _)
  · rw [bandValue_framePoint h z v hg le_rfl ho (even_two_mul _),
      bandValue_framePoint h z _ hg' (Nat.zero_le _) ho Even.zero, Nat.zero_div]
    have hS := strandCopies_two_mul h v
    have hS' := strandCopies_nextVisit (j := h) v
    have hm : g / 2 < D.strandCopies h v := by rw [Nat.odd_iff] at ho; omega
    have hC := crossedCopies_pos hh v
    rw [endValue_zero h z hh _ (hm.trans_eq hS'.symm), crossedCopies_two_mul,
      Nat.mul_div_cancel_left _ two_pos]
    let a : D.CableVisit h := ⟨v, ⟨g / 2, hm⟩, ⟨D.crossedCopies h v - 1, by omega⟩⟩
    obtain ⟨h1, h2, h3⟩ := cableSuccessor_last hh (a := a) (by simp only [a]; omega)
    rw [← D.cableVisit_ext h (a := D.cableSuccessor h a)
      (b := ⟨D.nextVisit v, ⟨g / 2, hm.trans_eq hS'.symm⟩, ⟨0, crossedCopies_pos hh _⟩⟩)
      h1 h2 h3, Equiv.symm_apply_apply, ← endValue_succ h z a]
    simp only [a, Nat.sub_add_cancel hC]

/-- The slot where a pair of parallels is left, on its left parallel. -/
def endSlot (a : D.CableVisit h) : Fin (D.cable (evenCopies h)).numCrossings × Fin 4 :=
  (slotPoint D (evenCopies h)).symm
    (⟨a.1, ⟨2 * a.2.1, Nat.mul_lt_mul_of_pos_left a.2.1.isLt two_pos⟩,
      ⟨2 * a.2.2 + 1, show 2 * (a.2.2 : ℕ) + 1 < 2 * D.crossedCopies h a.1 by
        have := a.2.2.isLt; omega⟩⟩, true)

theorem cornerPoint_endSlot (a : D.CableVisit h) :
    D.cornerPoint (evenCopies h) (endSlot h a) =
        D.framePoint (evenCopies h) a.1 (2 * a.2.1 + 1) (2 * a.2.2 + 2) ∧
      D.cornerPoint (evenCopies h) ((D.cable (evenCopies h)).turn (endSlot h a)) =
        D.framePoint (evenCopies h) a.1 (2 * a.2.1) (2 * a.2.2 + 2) := by
  constructor <;> unfold endSlot
  · rw [(cornerPoint_slotPoint _ _).1]; simp [add_assoc]
  · rw [(cornerPoint_slotPoint _ _).2]; simp [add_assoc]

/-- Every shaded corner lies in the region of the end of a pair of parallels. -/
theorem exists_endSlot_regionLabel_eq (hh : ∀ i, 0 < h i)
    (x : Fin (D.cable (evenCopies h)).numCrossings × Fin 4)
    (hx : (evenShading h).shaded x = true) :
    ∃ a, D.regionLabel (evenCopies h) (D.cornerPoint (evenCopies h) x) =
        D.regionLabel (evenCopies h) (D.cornerPoint (evenCopies h) (endSlot h a)) ∧
      ∀ z : D.CableVisit h → R, bandValue h z (D.cornerPoint (evenCopies h) x) = z a := by
  rw [shaded_parityShading, decide_eq_true_iff] at hx
  obtain ⟨y, s⟩ := x
  obtain ⟨⟨c, k, p⟩, rfl⟩ := (D.cableNumbering (evenCopies h)).surjective y
  erw [cornerPoint_numbering] at hx ⊢
  have hk := k.isLt
  have hp := (D.crossingOrder c false p).isLt
  obtain ⟨v, g, q, hgo, hqe, hg, hq, hP⟩ :=
    exists_framePoint_eq (j := evenCopies h) (even_two_mul_apply h) c
      (X := (k : ℕ) + ![0, 1, 1, 0] s)
      (Y := (D.crossingOrder c false p : ℕ) + ![0, 0, 1, 1] s)
      (by fin_cases s <;> simp) (by fin_cases s <;> simp) hx
  rw [← hP]
  have hC := crossedCopies_pos hh v
  have hg2 : 2 * (g / 2) + 1 = g := by rw [Nat.odd_iff] at hgo; omega
  have hq2 : 2 * (q / 2) = q := by rw [Nat.even_iff] at hqe; omega
  have hS : g ≤ 2 * D.strandCopies h v := hg
  have hC2 : q ≤ 2 * D.crossedCopies h v := hq
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · let b : D.CableVisit h := ⟨v, ⟨g / 2, by omega⟩, ⟨0, hC⟩⟩
    set a := (D.cableSuccessor h).symm b with ha
    have hb : D.cableSuccessor h a = b := Equiv.apply_symm_apply _ _
    have hlast : ¬ (a.2.2 : ℕ) + 1 < D.crossedCopies h a.1 := fun hlt => by
      rw [show D.cableSuccessor h a = ⟨a.1, a.2.1, ⟨a.2.2 + 1, hlt⟩⟩ from dif_pos hlt] at hb
      exact absurd (congrArg (fun e : D.CableVisit h => (e.2.2 : ℕ)) hb) (Nat.succ_ne_zero _)
    obtain ⟨h1, h2, -⟩ := cableSuccessor_last hh hlast
    rw [hb] at h1 h2
    refine ⟨a, ?_, fun z => ?_⟩
    · rw [(cornerPoint_endSlot h a).1, show 2 * (a.2.1 : ℕ) + 1 = g from
          (congrArg (2 * · + 1) h2.symm).trans hg2,
        show 2 * (a.2.2 : ℕ) + 2 = D.crossedCopies (evenCopies h) a.1 by
          have := a.2.2.isLt; rw [crossedCopies_two_mul]; omega,
        show v = D.nextVisit a.1 from h1]
      exact (isGlued_regionLabel (two_mul_apply_pos h hh) a.1 g
        (hg.trans_eq (by
          rw [show v = D.nextVisit a.1 from h1]; exact strandCopies_nextVisit _))).symm
    · rw [bandValue_framePoint h z v hg hq hgo hqe, Nat.zero_div,
        endValue_zero h z hh v (show g / 2 < D.strandCopies h v by omega)]
  · let a : D.CableVisit h := ⟨v, ⟨g / 2, by omega⟩, ⟨q / 2 - 1, by omega⟩⟩
    refine ⟨a, ?_, fun z => ?_⟩
    · rw [(cornerPoint_endSlot h a).1]
      simp only [a, hg2]
      rw [show 2 * (q / 2 - 1) + 2 = q by omega]
    · rw [bandValue_framePoint h z v hg hq hgo hqe, ← endValue_succ h z a]
      simp only [a]
      rw [Nat.sub_add_cancel (show 1 ≤ q / 2 by omega)]

variable {F : Type*} [Field F]

/-- The potentials on the shaded faces are the values at the ends of the pairs of parallels. -/
def bandPotentialEquiv (hD : D.IsPlanar) (hh : ∀ i, 0 < h i) :
    (D.CableVisit h → F) ≃
      (evenShading h).potentials F where
  toFun z := ⟨fun x => bandValue h z (D.cornerPoint (evenCopies h) x) +
      bandValue h z (D.cornerPoint (evenCopies h) ((D.cable (evenCopies h)).turn x)), by
    set s := evenShading h
    have hglue := (isGlued_bandValue h z hh).cornerPoint_turn_edge (two_mul_apply_pos h hh)
    refine UnorientedDiagram.Shading.mem_potentials_of_corners (fun x => ?_) fun c => ?_
    · have h1 := hglue x
      have h2 := hglue ((D.cable (evenCopies h)).edge x)
      rw [UnorientedDiagram.edge_edge] at h2
      rw [h1, ← h2, add_comm]
    · have hz : ∀ x, s.shaded x = false → bandValue h z (D.cornerPoint (evenCopies h) x) = 0 :=
        fun x hx =>
        bandValue_eq_zero h z (by simpa [s, shaded_parityShading] using hx)
      have hs := fun i => s.shaded_eq_xor c i
      cases hc : s.shaded (c, 0) <;> simp only [UnorientedDiagram.turn] <;>
        simp [hz (c, 0), hz (c, 1), hz (c, 2), hz (c, 3), hs 1, hs 2, hs 3, hc, add_comm]⟩
  invFun u a := u.1 (endSlot h a)
  left_inv z := funext fun a => by
    obtain ⟨h1, h2⟩ := cornerPoint_endSlot h a
    have := a.2.1.isLt
    have := a.2.2.isLt
    change bandValue h z _ + bandValue h z _ = z a
    rw [h1, h2, bandValue_framePoint h z a.1
        (by rw [strandCopies_two_mul]; omega) (by rw [crossedCopies_two_mul]; omega) ⟨_, rfl⟩
        ⟨(a.2.2 : ℕ) + 1, by omega⟩,
      bandValue_eq_zero h z (by
        rw [odd_framePoint (even_two_mul_apply h) _ (by rw [strandCopies_two_mul]; omega)
          (by rw [crossedCopies_two_mul]; omega), Nat.odd_iff]
        omega), add_zero, show (2 * (a.2.1 : ℕ) + 1) / 2 = a.2.1 by omega,
      show (2 * (a.2.2 : ℕ) + 2) / 2 = a.2.2 + 1 by omega, endValue_succ]
  right_inv u := Subtype.ext <| funext fun x => by
    let s := evenShading h
    set z : D.CableVisit h → F := fun a => u.1 (endSlot h a)
    have key : ∀ y, s.shaded y = true →
        bandValue h z (D.cornerPoint (evenCopies h) y) = u.1 y := by
      intro y hy
      obtain ⟨a, hl, hv⟩ := exists_endSlot_regionLabel_eq (R := F) h hh y hy
      rw [hv, UnorientedDiagram.Shading.potentials.eq_of_faceSetoid u.2
        (faceSetoid_of_regionLabel_eq hD (two_mul_apply_pos h hh) hl) hy]
    change bandValue h z (D.cornerPoint (evenCopies h) x) +
      bandValue h z (D.cornerPoint (evenCopies h) ((D.cable (evenCopies h)).turn x)) = u.1 x
    cases hx : s.shaded x
    · have ht : s.shaded ((D.cable (evenCopies h)).turn x) = true := by rw [s.shaded_turn, hx]; rfl
      rw [key _ ht, UnorientedDiagram.Shading.potentials.apply_turn u.2 ht,
        bandValue_eq_zero h z (by simpa [s, shaded_parityShading] using hx), zero_add]
    · have ht : s.shaded ((D.cable (evenCopies h)).turn x) = false := by
        rw [s.shaded_turn, hx]; rfl
      rw [key _ hx, bandValue_eq_zero h z (by simpa [s, shaded_parityShading] using ht), add_zero]

end Band

end LinkDiagram

end Canon

end
