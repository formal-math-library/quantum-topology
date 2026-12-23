import Canon.Other.Proofs.Lemmas.Knot.Cable.Potentials
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.StateSum

/-!
# The quadratic form of the straight resolution of a cable

The exponent of the straight Gauss sum at three of a cable is the sum over the cells of the grids
of the sign of the shading times the square of the alternating sum round the cell. The matching
bilinear form pairs a function with the indicator of a point through the four cells at the point.
A sum of a character of a quadratic function only sees what is orthogonal to an isotropic space.
-/

noncomputable section

open Finset Module

namespace Canon

/-- Only the vectors orthogonal to an isotropic space count in a Gauss sum at three. -/
theorem sum_stdAddChar_eq_sum_orthogonal {V W : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [AddCommGroup W] [Module (ZMod 3) W] [Fintype W] (Q : V → ZMod 3)
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] ZMod 3) (ι : W →ₗ[ZMod 3] V)
    (hQ : ∀ v w, Q (v + ι w) = Q v + 2 * B v (ι w)) [DecidablePred fun v => ∀ w, B v (ι w) = 0] :
    ∑ v, ZMod.stdAddChar (Q v) =
      ∑ v ∈ univ.filter fun v => ∀ w, B v (ι w) = 0, ZMod.stdAddChar (Q v) := by
  classical
  have hW : (Fintype.card W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mul_left_cancel₀ hW ?_
  have hc : ∀ v, ∑ w, ZMod.stdAddChar (2 * B v (ι w)) =
      if ∀ w, B v (ι w) = 0 then (Fintype.card W : ℂ) else 0 := fun v => by
    let L : W →+ ZMod 3 := ((2 : ZMod 3) • (B v).comp ι).toAddMonoidHom
    have h := AddChar.sum_eq_ite ((ZMod.stdAddChar (N := 3)).compAddMonoidHom L)
    have hiff : ((ZMod.stdAddChar (N := 3)).compAddMonoidHom L = 0) ↔ ∀ w, B v (ι w) = 0 := by
      refine ⟨fun h0 w => ?_, fun h0 => ?_⟩
      · have h1 : ZMod.stdAddChar (2 * B v (ι w)) = 1 := DFunLike.congr_fun h0 w
        have h2 : (2 : ZMod 3) * B v (ι w) = 0 :=
          ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
        have h3 : (3 : ZMod 3) = 0 := rfl
        linear_combination 2 * h2 - B v (ι w) * h3
      · ext w
        simp [L, h0 w, AddChar.compAddMonoidHom]
    rw [if_congr hiff rfl rfl] at h
    simpa [L, AddChar.compAddMonoidHom] using h
  calc (Fintype.card W : ℂ) * ∑ v, ZMod.stdAddChar (Q v)
      = ∑ w : W, ∑ v, ZMod.stdAddChar (Q (v + ι w)) := by
        rw [sum_congr rfl fun w _ => show ∑ v, ZMod.stdAddChar (Q (v + ι w)) =
            ∑ v, ZMod.stdAddChar (Q v) from
              Fintype.sum_equiv (Equiv.addRight (ι w)) _ _ fun _ => rfl,
          sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ v, ZMod.stdAddChar (Q v) * if ∀ w, B v (ι w) = 0 then (Fintype.card W : ℂ) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← hc, mul_sum]
        exact sum_congr rfl fun w _ => by rw [hQ, AddChar.map_add_eq_mul]
    _ = _ := by simp [mul_ite, sum_filter, mul_sum, mul_comm]

namespace LinkDiagram

variable {D : LinkDiagram} {j : D.Component → ℕ} (hj : ∀ i, 0 < j i) (s : (D.cable j).Shading)

/-- The sign of a cell: `1` when its first corner is shaded and `-1` otherwise. -/
def cellSign (P : Fin D.numCrossings × ℕ × ℕ) : ZMod 3 := if pointShaded hj s P then 1 else -1

/-- The bilinear form of the cells on functions of the points. -/
def cellForm : (Fin D.numCrossings × ℕ × ℕ → ZMod 3) →ₗ[ZMod 3]
    (Fin D.numCrossings × ℕ × ℕ → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  LinearMap.mk₂ _
    (fun G H => ∑ c, ∑ X ∈ range (D.strandCopies j (c, false)),
      ∑ Y ∈ range (D.strandCopies j (c, true)),
        cellSign hj s (c, X, Y) * cellDiff G (c, X, Y) * cellDiff H (c, X, Y))
    (fun G G' H => by
      simp only [← sum_add_distrib]
      congr! 3
      simp only [cellDiff, Pi.add_apply]; ring)
    (fun r G H => by
      simp only [smul_eq_mul, mul_sum]
      congr! 3
      simp only [cellDiff, Pi.smul_apply, smul_eq_mul]; ring)
    (fun G H H' => by
      simp only [← sum_add_distrib]
      congr! 3
      simp only [cellDiff, Pi.add_apply]; ring)
    fun r G H => by
      simp only [smul_eq_mul, mul_sum]
      congr! 3
      simp only [cellDiff, Pi.smul_apply, smul_eq_mul]; ring

theorem cellForm_apply (G H : Fin D.numCrossings × ℕ × ℕ → ZMod 3) :
    cellForm hj s G H = ∑ c, ∑ X ∈ range (D.strandCopies j (c, false)),
      ∑ Y ∈ range (D.strandCopies j (c, true)),
        cellSign hj s (c, X, Y) * cellDiff G (c, X, Y) * cellDiff H (c, X, Y) := rfl

theorem cellForm_comm (G H : Fin D.numCrossings × ℕ × ℕ → ZMod 3) :
    cellForm hj s G H = cellForm hj s H G := by
  simp only [cellForm_apply]
  congr! 3
  ring

variable {hj s}

/-- Functions that agree in the grids pair alike. -/
theorem cellForm_congr {G H H' : Fin D.numCrossings × ℕ × ℕ → ZMod 3}
    (h : ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
      H (c, X, Y) = H' (c, X, Y)) : cellForm hj s G H = cellForm hj s G H' := by
  simp only [cellForm_apply]
  refine sum_congr rfl fun c _ => sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
  rw [mem_range] at hX hY
  simp only [cellDiff]
  rw [h c X Y hX.le hY.le, h c (X + 1) Y hX hY.le, h c (X + 1) (Y + 1) hX hY,
    h c X (Y + 1) hX.le hY]

/-- The pairing with the indicator of a point, through the four cells at the point. -/
theorem cellForm_single (G : Fin D.numCrossings × ℕ × ℕ → ZMod 3) (c : Fin D.numCrossings)
    (X Y : ℕ) :
    cellForm hj s G (Pi.single (c, X, Y) 1) =
      (if X < D.strandCopies j (c, false) ∧ Y < D.strandCopies j (c, true) then
          cellSign hj s (c, X, Y) * cellDiff G (c, X, Y) else 0) +
        (if (0 < X ∧ X ≤ D.strandCopies j (c, false)) ∧ Y < D.strandCopies j (c, true) then
          cellSign hj s (c, X - 1, Y) * cellDiff G (c, X - 1, Y) else 0) -
        ((if (0 < X ∧ X ≤ D.strandCopies j (c, false)) ∧
            (0 < Y ∧ Y ≤ D.strandCopies j (c, true)) then
            cellSign hj s (c, X - 1, Y - 1) * cellDiff G (c, X - 1, Y - 1) else 0) +
          (if X < D.strandCopies j (c, false) ∧ (0 < Y ∧ Y ≤ D.strandCopies j (c, true)) then
            cellSign hj s (c, X, Y - 1) * cellDiff G (c, X, Y - 1) else 0)) := by
  rw [cellForm_apply, sum_eq_single c]
  · set A := D.strandCopies j (c, false)
    set B := D.strandCopies j (c, true)
    set w : ℕ → ℕ → ZMod 3 := fun a b => cellSign hj s (c, a, b) * cellDiff G (c, a, b)
    have h00 : ∀ X Y, ∑ a ∈ range A, ∑ b ∈ range B, (if a = X ∧ b = Y then w a b else 0) =
        if X < A ∧ Y < B then w X Y else 0 := fun X Y => by
      simp [ite_and, sum_ite_eq']
    have hsucc : ∀ (n Z : ℕ) (g : ℕ → ZMod 3), ∑ a ∈ range n, (if a + 1 = Z then g a else 0) =
        if 0 < Z ∧ Z ≤ n then g (Z - 1) else 0 := fun n Z g => by
      rcases Z with _ | Z
      · simp
      · simp [sum_ite_eq']
    calc _ = ∑ a ∈ range A, ∑ b ∈ range B,
          ((if a = X ∧ b = Y then w a b else 0) + (if a + 1 = X ∧ b = Y then w a b else 0) -
            ((if a + 1 = X ∧ b + 1 = Y then w a b else 0) +
              (if a = X ∧ b + 1 = Y then w a b else 0))) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [show cellDiff (Pi.single (c, X, Y) (1 : ZMod 3) :
                Fin D.numCrossings × ℕ × ℕ → ZMod 3) (c, a, b) =
              (if a = X ∧ b = Y then 1 else 0) + (if a + 1 = X ∧ b = Y then 1 else 0) -
                ((if a + 1 = X ∧ b + 1 = Y then 1 else 0) + (if a = X ∧ b + 1 = Y then 1 else 0)) by
            simp [cellDiff, Pi.single_apply]]
          simp only [mul_sub, mul_add, mul_ite, mul_one, mul_zero]
          rfl
      _ = _ := by
          simp only [sum_sub_distrib, sum_add_distrib, h00]
          have e : ∀ a b : ℕ, (if a + 1 = X ∧ b = Y then w a b else 0) =
              if a + 1 = X then (if b = Y then w a b else 0) else 0 := fun a b => ite_and ..
          have e' : ∀ a b : ℕ, (if a + 1 = X ∧ b + 1 = Y then w a b else 0) =
              if a + 1 = X then (if b + 1 = Y then w a b else 0) else 0 := fun a b => ite_and ..
          have e'' : ∀ a b : ℕ, (if a = X ∧ b + 1 = Y then w a b else 0) =
              if a = X then (if b + 1 = Y then w a b else 0) else 0 := fun a b => ite_and ..
          simp only [e, e', e'', sum_ite_irrel, sum_const_zero, hsucc, sum_ite_eq', mem_range, w]
          simp only [ite_and]
  · intro c' _ hc'
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    simp [cellDiff, hc']
  · simp

/-- The straight Gauss sum of a cable at three by the form of the cells. -/
theorem prod_crossingWeight_cellForm [Fact (Nat.Prime 3)] (hD : D.IsPlanar)
    {u : Fin (D.cable j).numCrossings × Fin 4 → ZMod 3} (hu : u ∈ s.potentials (ZMod 3)) :
    ∏ x, crossingWeight 3 2 (s.shaded (x, 0)) false (u (x, 0) - u (x, 2)) =
      ZMod.stdAddChar (cellForm hj s (pointValue hj s u) (pointValue hj s u)) := by
  rw [cellForm_apply, ← sum_cornerPoint fun P =>
    cellSign hj s P * cellDiff (pointValue hj s u) P * cellDiff (pointValue hj s u) P,
    stdAddChar_sum]
  refine prod_congr rfl fun x _ => ?_
  rw [sub_eq_cellDiff (hj := hj) hD hu]
  simp [crossingWeight, cellSign, ← shaded_eq_pointShaded hD, sq]

end LinkDiagram

end Canon

end
