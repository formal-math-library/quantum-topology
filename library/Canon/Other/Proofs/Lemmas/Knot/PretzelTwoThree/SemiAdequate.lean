import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.RationalBracket.Basic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Adequacy

/-!
# The `(-2, 3, a)` pretzel diagram is semi-adequate

Modulo `ε² = 0`, a band of crossings has the coefficients of a few arcs and circles. For `0 ≤ a`
the all-`A` state of the diagram is adequate with three circles, and for `a < 0` the all-`B` state
is adequate with four.

## Main results

* `Canon.Knot.exists_semiAdequate_of_isPretzel`
-/

namespace Canon

namespace UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R] {a b d e : R} {w : R × R}

/-- Crossings with the coefficients `(1, e)`, `e² = 0`, add up to a band with `(1, n e)`. -/
theorem isCombination_integerTangle_of_crossing {z : ℤ} (he : e * e = 0)
    (h : IsCombination a b d (singleCrossing (decide (0 < z))) (1, e)) :
    IsCombination a b d (integerTangle z) (1, z.natAbs * e) := by
  suffices ∀ k : ℕ, IsCombination a b d ((fun T : UnorientedVirtualTangleDiagram 4 =>
      T.sum (singleCrossing (decide (0 < z))))^[k] zeroTangle) (1, k * e) from this _
  intro k
  induction k with
  | zero => simpa using isCombination_zeroTangle a b d
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk := ih.sum h
    rwa [show combMul d (1, k * e) (1, e) = (1, ((k + 1 : ℕ) : R) * e) from
      Prod.ext (one_mul 1) (by simp only [combMul]; push_cast; linear_combination (d * k) * he)]
      at hk

/-- A vertical band has the coefficients of the horizontal one, exchanged. -/
theorem IsCombination.verticalBand {x : ℤ} (h : IsCombination a b d (integerTangle (-x)) w) :
    IsCombination a b d (rationalTangle [0, x]) w.swap := by
  have := ((isCombination_inftyTangle a b d).quarterTurn.2.sum h).quarterTurn.1.sum
    (isCombination_zeroTangle a b d)
  rwa [show combMul d (combMul d (0, 1).swap w).swap (1, 0) = w.swap by simp [combMul, Prod.swap]] at this

/-- The state sum at the all-`A` state of `(-2, 3, z)` for `0 ≤ z`, to the first order. -/
theorem smoothingSum_pretzel_of_nonneg (he : e * e = 0) {z : ℤ} (hz : 0 ≤ z) :
    (pretzelDiagram [-2, 3, z]).smoothingSum 1 e d =
      d ^ 3 + (z.natAbs + 5) * e * d ^ 2 := by
  have hp : IsCombination 1 e d (singleCrossing true) (e, 1) :=
    isCombination_singleCrossing 1 e d true
  have hn : IsCombination 1 e d (singleCrossing false) (1, e) :=
    isCombination_singleCrossing 1 e d false
  have h₁ := ((isCombination_zeroTangle 1 e d).sum hp).sum hp
  rw [show (zeroTangle.sum (singleCrossing true)).sum (singleCrossing true) =
    integerTangle (- -2) from rfl] at h₁
  replace h₁ := h₁.verticalBand
  have h₂ := (isCombination_integerTangle_of_crossing (z := -3) he
    (by rw [decide_eq_false (by decide)]; exact hn)).verticalBand
  have h₃ := (isCombination_integerTangle_of_crossing (z := -z) he
    (by rw [decide_eq_false (by omega)]; exact hn)).verticalBand
  rw [show pretzelDiagram [-2, 3, z] = numeratorClosure (((zeroTangle.sum
      (rationalTangle [0, -2])).sum (rationalTangle [0, 3])).sum (rationalTangle [0, z])) from rfl,
    ((((isCombination_zeroTangle 1 e d).sum h₁).sum h₂).sum h₃).smoothingSum_numeratorClosure]
  simp only [combMul, Int.natAbs_neg, show (3 : ℤ).natAbs = 3 from rfl]
  generalize z.natAbs = n
  simp
  linear_combination (6 * d + 2 * n * d + d ^ 3 + 3 * n * d ^ 3 + e * (3 * d ^ 2 + 7 * n * d ^ 2) +
    e ^ 2 * (3 * n * d)) * he

/-- The state sum at the all-`B` state of `(-2, 3, z)` for `z < 0`, to the first order. -/
theorem smoothingSum_pretzel_of_neg (he : e * e = 0) {z : ℤ} (hz : z < 0) :
    (pretzelDiagram [-2, 3, z]).smoothingSum e 1 d =
      d ^ 4 + (z.natAbs + 5) * e * d ^ 3 := by
  have hp : IsCombination e 1 d (singleCrossing true) (1, e) :=
    isCombination_singleCrossing e 1 d true
  have hn : IsCombination e 1 d (singleCrossing false) (e, 1) :=
    isCombination_singleCrossing e 1 d false
  have h₁ := isCombination_integerTangle_of_crossing (z := 2) he
    (by rw [decide_eq_true (by decide)]; exact hp)
  rw [show (2 : ℤ) = - -2 from rfl] at h₁
  replace h₁ := h₁.verticalBand
  have h₂ := (((isCombination_zeroTangle e 1 d).sum hn).sum hn).sum hn
  rw [show ((zeroTangle.sum (singleCrossing false)).sum (singleCrossing false)).sum
    (singleCrossing false) = integerTangle (-3) from rfl] at h₂
  replace h₂ := h₂.verticalBand
  have h₃ := (isCombination_integerTangle_of_crossing (z := -z) he
    (by rw [decide_eq_true (by omega)]; exact hp)).verticalBand
  rw [show pretzelDiagram [-2, 3, z] = numeratorClosure (((zeroTangle.sum
      (rationalTangle [0, -2])).sum (rationalTangle [0, 3])).sum (rationalTangle [0, z])) from rfl,
    ((((isCombination_zeroTangle e 1 d).sum h₁).sum h₂).sum h₃).smoothingSum_numeratorClosure]
  simp only [combMul, Int.natAbs_neg, show (2 : ℤ).natAbs = 2 from rfl]
  generalize z.natAbs = n
  simp
  linear_combination (9 * d ^ 2 + 3 * n * d ^ 2 + 2 * n * d ^ 4 +
    e * (6 * d + 3 * n * d + d ^ 3 + 6 * n * d ^ 3) + e ^ 2 * (2 * d ^ 2 + 7 * n * d ^ 2) +
    e ^ 3 * (2 * n * d)) * he

end UnorientedVirtualTangleDiagram

namespace Knot

open Polynomial DualNumber Finset

/-- A `(-2, 3, a)` pretzel knot has a diagram that is `A`- or `B`-adequate, with no more circles
than crossings in that state. -/
theorem exists_semiAdequate_of_isPretzel {K : Knot} {a : ℤ} (h : K.IsPretzel [-2, 3, a]) :
    ∃ D : LinkDiagram, D.Represents K.1 ∧
      ((D.IsAAdequate ∧ D.stateCircles ∅ ≤ D.numCrossings) ∨
        (D.IsBAdequate ∧ D.stateCircles univ ≤ D.numCrossings)) := by
  obtain ⟨E, hE, -⟩ := id h
  obtain ⟨D, hD, hiso⟩ : ∃ D : LinkDiagram, D.Represents K.1 ∧
      D.toUnorientedDiagram.IsIso (pretzelDiagram [-2, 3, a]) := by
    rcases h.represents_or_represents_reverse K.2 hE with hK | hK
    · exact ⟨E, hK, hE⟩
    · refine ⟨E.reverse, by simpa [Link.reverse_reverse] using hK.reverse,
        UnorientedDiagram.IsIso.trans ?_ hE⟩
      exact ⟨rfl, Equiv.refl _, fun _ => true, fun x => Prod.ext rfl (sub_add_cancel _ _)⟩
  refine ⟨D, hD, ?_⟩
  have he : (ε : ℤ[X][ε]) * ε = 0 := eps_mul_eps
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨had, hs, hC⟩ := UnorientedDiagram.isAAdequate_of_smoothingSum
      (D := D.toUnorientedDiagram) (s := 3) (C := a.natAbs + 5) <| by
        rw [hiso.smoothingSum_eq, UnorientedVirtualTangleDiagram.smoothingSum_pretzel_of_nonneg
          he ha]
        simp [map_add, map_ofNat]
        ring
    exact .inl ⟨had, by omega⟩
  · obtain ⟨had, hs, hC⟩ := UnorientedDiagram.isBAdequate_of_smoothingSum
      (D := D.toUnorientedDiagram) (s := 4) (C := a.natAbs + 5) <| by
        rw [hiso.smoothingSum_eq, UnorientedVirtualTangleDiagram.smoothingSum_pretzel_of_neg
          he ha]
        simp [map_add, map_ofNat]
        ring
    exact .inr ⟨had, by omega⟩

end Knot

end Canon
