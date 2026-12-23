/-
Values of the surgery formula of Reshetikhin and Turaev on framed diagrams without crossings.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.Lemmas.WRT.TwistedSum
import Canon.Lemmas.Inertia.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The surgery formula on framed unlink diagrams

A framed diagram without crossings is a family of circles with integers.  On such a diagram the
number `WRT.diagramInvariant` is a quotient of products of the values of the Kirby colour on
framed unknots, and the linking matrix is diagonal.  This file evaluates the formula on the
empty diagram and on one circle, at a primitive `4r`-th root of unity and in particular at the
roots `-exp(πi/(2r))` and `exp(πi/(2r))` of `ℂ`.

## Main results

* `WRT.diagramInvariant_of_numCrossings_eq_zero`: the formula on a framed diagram without
  crossings.
* `WRT.diagramInvariant_of_loops_eq_zero`, `WRT.diagramInvariant_circle_zero`,
  `WRT.diagramInvariant_circle_one`, `WRT.diagramInvariant_circle_neg_one`: the empty diagram
  gives `1`, the circle with framing `0` the value of the Kirby colour on the unknot, the circles
  with framing `1` and `-1` give `1`.
* `WRT.diagramInvariant_knot_of_pos`: on a framed knot diagram with positive framing the formula
  is the coloured bracket of the diagram divided by the value of the Kirby colour on the unknot
  with framing `1`.
* `WRT.colouredStabilizer_one_mul_neg_one`: the values of the Kirby colour on the unknots with
  framing `1` and `-1` have product its value on the unknot with framing `0`.
* `WRT.sq_sqrt_mul_sin_mul_colouredStabilizer_zero`: that value is the inverse of the square of
  `√(2/r) sin(π/r)`.
* `WRT.diagramInvariant_three_circle_three`, `WRT.diagramInvariant_three_circle_two`: at the
  level `3` the circle with framing `3` gives `A³` and the circle with framing `2` gives `0`.
-/

namespace WRT

open Polynomial Finset
open scoped Real

section Crossingless

variable {K : Type*} [Field K]

/-- A diagram without crossings has as many components as circles. -/
theorem card_component_of_numCrossings_eq_zero (D : Diagram.PD) (h : D.numCrossings = 0) :
    Fintype.card D.Component = D.loops := by
  have hE : IsEmpty D.Dart := ⟨fun d => by have := d.1.2; omega⟩
  have hQ : IsEmpty (Quotient D.componentSetoid) :=
    ⟨fun q => Quotient.inductionOn q fun d => isEmptyElim d⟩
  have e : D.Component ≃ Fin D.loops := Equiv.emptySum (Quotient D.componentSetoid) (Fin D.loops)
  simpa using Fintype.card_congr e

/-- The real linking matrix of a framed diagram without crossings is the diagonal matrix of the
framings. -/
theorem map_framedLinkingMatrix_of_numCrossings_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) :
    (framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun c => (f c : ℝ) := by
  rw [framedLinkingMatrix_of_numCrossings_eq_zero D o f h]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

/-- The rank of the linking matrix of a framed diagram without crossings is the number of
circles with a framing different from zero. -/
theorem rank_framedLinkingMatrix_of_numCrossings_eq_zero (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) :
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).rank =
      Fintype.card {c // f c ≠ 0} := by
  classical
  rw [map_framedLinkingMatrix_of_numCrossings_eq_zero D o f h, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)

/-- The invariant of a level `r ≠ 1` of a framed diagram without crossings: the product of the
values of the Kirby colour on the unknots with the framings of the circles, divided by its values
on the unknots with framing `1` and `-1`, once for every circle with positive, respectively
negative, framing. -/
theorem diagramInvariant_of_numCrossings_eq_zero (A : Kˣ) (r : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hr : r ≠ 1) :
    diagramInvariant A r D o f = (∏ c, colouredStabilizer A (range (r - 1)) (f c)) /
      (colouredStabilizer A (range (r - 1)) 1 ^ Fintype.card {c // 0 < f c} *
        colouredStabilizer A (range (r - 1)) (-1) ^ Fintype.card {c // f c < 0}) := by
  classical
  unfold diagramInvariant
  rw [if_neg hr, colouredSum_of_numCrossings_eq_zero A _ D o f h,
    map_framedLinkingMatrix_of_numCrossings_eq_zero D o f h, Matrix.posInertia_diagonal,
    Matrix.negInertia_diagonal]
  have h1 : Fintype.card {c // (0 : ℝ) < (f c : ℝ)} = Fintype.card {c // 0 < f c} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)
  have h2 : Fintype.card {c // ((f c : ℤ) : ℝ) < 0} = Fintype.card {c // f c < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)
  rw [h1, h2]

/-- On the empty diagram the invariant is `1`. -/
theorem diagramInvariant_of_loops_eq_zero (A : Kˣ) (r : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 0) :
    diagramInvariant A r D o f = 1 := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl, Fintype.card_eq_zero_iff] at hc
  by_cases hr : r = 1
  · rw [diagramInvariant, if_pos hr]
  rw [diagramInvariant_of_numCrossings_eq_zero A r D o f h hr]
  simp

/-- On one circle with the framing `n`, and no crossing, the invariant of a level `r ≠ 1` is the
value of the Kirby colour on the unknot with framing `n`, divided by its value on the unknot with
framing `1` if `n` is positive and with framing `-1` if `n` is negative. -/
theorem diagramInvariant_of_loops_eq_one (A : Kˣ) (r : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1)
    (n : ℤ) (hf : ∀ c, f c = n) (hr : r ≠ 1) :
    diagramInvariant A r D o f = colouredStabilizer A (range (r - 1)) n /
      (colouredStabilizer A (range (r - 1)) 1 ^ (if 0 < n then 1 else 0) *
        colouredStabilizer A (range (r - 1)) (-1) ^ (if n < 0 then 1 else 0)) := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  rw [diagramInvariant_of_numCrossings_eq_zero A r D o f h hr]
  have hprod : ∏ c, colouredStabilizer A (range (r - 1)) (f c) =
      colouredStabilizer A (range (r - 1)) n := by
    simp only [hf, Finset.prod_const, Finset.card_univ, hc, pow_one]
  have hpos : Fintype.card {c // 0 < f c} = if 0 < n then 1 else 0 := by
    split_ifs with hn
    · rw [← hc]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => by rw [hf]; exact hn)
    · rw [Fintype.card_eq_zero_iff]
      exact ⟨fun c => hn (hf c.1 ▸ c.2)⟩
  have hneg : Fintype.card {c // f c < 0} = if n < 0 then 1 else 0 := by
    split_ifs with hn
    · rw [← hc]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => by rw [hf]; exact hn)
    · rw [Fintype.card_eq_zero_iff]
      exact ⟨fun c => hn (hf c.1 ▸ c.2)⟩
  rw [hprod, hpos, hneg]

/-- The linking matrix of one circle with the framing `n`, and no crossing, has rank `0` if
`n = 0` and rank `1` otherwise. -/
theorem rank_framedLinkingMatrix_of_loops_eq_one (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (n : ℤ)
    (hf : ∀ c, f c = n) :
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).rank = if n = 0 then 0 else 1 := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  rw [rank_framedLinkingMatrix_of_numCrossings_eq_zero D o f h]
  split_ifs with hn
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun c => c.2 (by rw [hf, hn])⟩
  · rw [← hc]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => by rw [hf]; exact hn)

end Crossingless

section Knot

variable {K : Type*} [Field K]

/-- The real linking matrix of a framed diagram with at most one component is the diagonal matrix
of the framing. -/
theorem map_framedLinkingMatrix_of_subsingleton (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) [Subsingleton D.Component] :
    (framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ) = Matrix.diagonal fun c => (f c : ℝ) := by
  ext a b
  obtain rfl : a = b := Subsingleton.elim a b
  simp [framedLinkingMatrix]

/-- The linking matrix of a framed knot diagram with framing different from zero has rank
`1`. -/
theorem rank_framedLinkingMatrix_knot (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (hc : Fintype.card D.Component = 1) (hf : ∀ c, f c ≠ 0) :
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).rank = 1 := by
  classical
  have hs : Subsingleton D.Component := Fintype.card_le_one_iff_subsingleton.mp hc.le
  rw [map_framedLinkingMatrix_of_subsingleton, Matrix.rank_diagonal, ← hc]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => by simpa using hf c)

/-- The surgery formula for a knot with positive framing: on a framed knot diagram with positive
framing the invariant of a level `r ≠ 1` is the coloured bracket of the diagram divided by the
value of the Kirby colour on the unknot with framing `1`. -/
theorem diagramInvariant_knot_of_pos (A : Kˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (hc : Fintype.card D.Component = 1) (hf : ∀ c, 0 < f c)
    (hr : r ≠ 1) :
    diagramInvariant A r D o f =
      colouredSum A (range (r - 1)) D o f / colouredStabilizer A (range (r - 1)) 1 := by
  classical
  have hs : Subsingleton D.Component := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have hpos : Fintype.card {c // (0 : ℝ) < (f c : ℝ)} = 1 := by
    rw [← hc]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => by simpa using hf c)
  have hneg : Fintype.card {c // ((f c : ℤ) : ℝ) < 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun c => by
      have h1 := hf c.1
      have h2 : (f c.1 : ℝ) < 0 := c.2
      have h3 : f c.1 < 0 := by exact_mod_cast h2
      omega⟩
  unfold diagramInvariant
  rw [if_neg hr, map_framedLinkingMatrix_of_subsingleton, Matrix.posInertia_diagonal,
    Matrix.negInertia_diagonal, hpos, hneg, pow_one, pow_zero, mul_one]

end Knot

section Root

variable {K : Type*} [Field K]

/-- The value of the Kirby colour on the unknot with framing `0` is the sum of the squares of
the values of the Chebyshev polynomials. -/
theorem colouredStabilizer_zero_eq_sum (A : Kˣ) (s : Finset ℕ) :
    colouredStabilizer A s 0 =
      ∑ i ∈ s, (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 := by
  rw [colouredStabilizer_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  simp

/-- At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the values of the Kirby colour on the
unknots with framing `1` and `-1` have product its value on the unknot with framing `0`. -/
theorem colouredStabilizer_one_mul_neg_one (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) :
    colouredStabilizer A (range (r - 1)) 1 * colouredStabilizer A (range (r - 1)) (-1) =
      colouredStabilizer A (range (r - 1)) 0 := by
  rw [colouredStabilizer_zero_eq_sum, ← twistedSum_mul_twistedSum_units A r hr hA,
    colouredStabilizer_eq_sum, colouredStabilizer_eq_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp [twistFactor]
  · refine sum_congr rfl fun i _ => ?_
    have h1 : ((-1 : K) ^ i)⁻¹ = (-1) ^ i := by
      rw [← inv_pow, inv_neg_one]
    simp [twistFactor, mul_comm, h1]

/-- At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the square of `A² - A⁻²` times the value
of the Kirby colour on the unknot with framing `0` is `-2r`. -/
theorem sq_mul_colouredStabilizer_zero (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) :
    ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 * colouredStabilizer A (range (r - 1)) 0 =
      -2 * (r : K) := by
  rw [colouredStabilizer_zero_eq_sum]
  exact sq_mul_sum_eval_S_sq hA (Units.mul_inv A) hr

/-- At a primitive `4r`-th root of unity, `r ≥ 2`, the value of the Kirby colour on the unknot
with framing `0` is not zero. -/
theorem colouredStabilizer_zero_ne_zero (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) : colouredStabilizer A (range (r - 1)) 0 ≠ 0 := by
  intro h0
  have key := sq_mul_colouredStabilizer_zero A hr hA
  rw [h0, mul_zero] at key
  have : NeZero (4 * r) := ⟨by omega⟩
  have h4 : ((4 * r : ℕ) : K) ≠ 0 := hA.neZero'.ne
  apply h4
  push_cast
  linear_combination (2 : K) * key

/-- At a primitive `4r`-th root of unity, `r ≥ 2`, the value of the Kirby colour on the unknot
with framing `1` is not zero. -/
theorem colouredStabilizer_one_ne_zero (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) : colouredStabilizer A (range (r - 1)) 1 ≠ 0 := by
  intro h0
  have key := colouredStabilizer_one_mul_neg_one A hr hA
  rw [h0, zero_mul] at key
  exact colouredStabilizer_zero_ne_zero A hr hA key.symm

/-- At a primitive `4r`-th root of unity, `r ≥ 2`, the value of the Kirby colour on the unknot
with framing `-1` is not zero. -/
theorem colouredStabilizer_neg_one_ne_zero (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) : colouredStabilizer A (range (r - 1)) (-1) ≠ 0 := by
  intro h0
  have key := colouredStabilizer_one_mul_neg_one A hr hA
  rw [h0, mul_zero] at key
  exact colouredStabilizer_zero_ne_zero A hr hA key.symm

/-- At a primitive twelfth root of unity `A` the loop value `-A² - A⁻²` is `-1`. -/
theorem loopValue_of_isPrimitiveRoot_twelve (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 12) :
    -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = -1 := by
  have hA' : IsPrimitiveRoot (A : K) (4 * 3) := hA
  have h6 : (A : K) ^ 6 = -1 := pow_two_mul_eq_neg_one hA' (by norm_num)
  have h4 : (A : K) ^ 4 ≠ 1 := pow_ne_one_of_lt hA' (by norm_num) (by norm_num)
  have hAB : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have h2 : (A : K) ^ 2 + 1 ≠ 0 := by
    intro h
    apply h4
    linear_combination ((A : K) ^ 2 - 1) * h
  have hcyc : (A : K) ^ 4 - (A : K) ^ 2 + 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left h2
    linear_combination h6
  linear_combination (-((A⁻¹ : Kˣ) : K) ^ 2) * hcyc +
    ((A : K) ^ 2 - 1) * ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hAB

/-- At a primitive twelfth root of unity `A`, the level `r = 3`, the value of the Kirby colour on
the unknot with framing `n` is `1 + (-A³)ⁿ`. -/
theorem colouredStabilizer_three (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 12) (n : ℤ) :
    colouredStabilizer A (range (3 - 1)) n = 1 + (-(A : K) ^ 3) ^ n := by
  have hloop : -((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) = -1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve A hA
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow, ← Units.val_inv_eq_inv_val]
    exact h
  rw [colouredStabilizer_eq_sum, hloop, show (3 - 1 : ℕ) = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : twistFactor A 0 = 1 := by simp [twistFactor]
  have h1 : ((twistFactor A 1 ^ n : Kˣ) : K) = (-(A : K) ^ 3) ^ n := by
    rw [Units.val_zpow_eq_zpow_val]
    simp [twistFactor]
  rw [h0, h1]
  simp

/-- On one circle with the framing `0`, and no crossing, the invariant of a level `r ≠ 1` is the
value of the Kirby colour on the unknot with framing `0`. -/
theorem diagramInvariant_circle_zero (A : Kˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 0)
    (hr : r ≠ 1) :
    diagramInvariant A r D o f = colouredStabilizer A (range (r - 1)) 0 := by
  rw [diagramInvariant_of_loops_eq_one A r D o f h hl 0 hf hr]
  simp

/-- At a primitive `4r`-th root of unity, `r ≥ 2`, the invariant is `1` on one circle with the
framing `1` and no crossing. -/
theorem diagramInvariant_circle_one (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 1) :
    diagramInvariant A r D o f = 1 := by
  rw [diagramInvariant_of_loops_eq_one A r D o f h hl 1 hf (by omega)]
  simp [div_self (colouredStabilizer_one_ne_zero A hr hA)]

/-- At a primitive `4r`-th root of unity, `r ≥ 2`, the invariant is `1` on one circle with the
framing `-1` and no crossing. -/
theorem diagramInvariant_circle_neg_one (A : Kˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = -1) :
    diagramInvariant A r D o f = 1 := by
  rw [diagramInvariant_of_loops_eq_one A r D o f h hl (-1) hf (by omega)]
  simp [div_self (colouredStabilizer_neg_one_ne_zero A hr hA)]

/-- At a primitive twelfth root of unity `A`, the level `r = 3`, the invariant is `A³` on one
circle with the framing `3` and no crossing. -/
theorem diagramInvariant_three_circle_three (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 12)
    (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0)
    (hl : D.loops = 1) (hf : ∀ c, f c = 3) : diagramInvariant A 3 D o f = (A : K) ^ 3 := by
  have hA' : IsPrimitiveRoot (A : K) (4 * 3) := hA
  have h6 : (A : K) ^ 6 = -1 := pow_two_mul_eq_neg_one hA' (by norm_num)
  have hne := colouredStabilizer_one_ne_zero A (le_refl 3 |>.trans' (by norm_num)) hA'
  rw [colouredStabilizer_three A hA, zpow_one] at hne
  rw [diagramInvariant_of_loops_eq_one A 3 D o f h hl 3 hf (by norm_num),
    colouredStabilizer_three A hA,
    colouredStabilizer_three A hA]
  have h3 : (-(A : K) ^ 3) ^ (3 : ℤ) = (A : K) ^ 3 := by
    rw [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    linear_combination (-(A : K) ^ 3) * h6
  rw [h3, zpow_one]
  simp only [show (0 : ℤ) < 3 by norm_num, if_true, show ¬ ((3 : ℤ) < 0) by norm_num, if_false,
    pow_one, pow_zero, mul_one]
  rw [div_eq_iff hne]
  linear_combination h6

/-- At a primitive twelfth root of unity, the level `r = 3`, the invariant vanishes on one circle
with the framing `2` and no crossing. -/
theorem diagramInvariant_three_circle_two (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 12)
    (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0)
    (hl : D.loops = 1) (hf : ∀ c, f c = 2) : diagramInvariant A 3 D o f = 0 := by
  have hA' : IsPrimitiveRoot (A : K) (4 * 3) := hA
  have h6 : (A : K) ^ 6 = -1 := pow_two_mul_eq_neg_one hA' (by norm_num)
  rw [diagramInvariant_of_loops_eq_one A 3 D o f h hl 2 hf (by norm_num),
    colouredStabilizer_three A hA]
  have h2 : (-(A : K) ^ 3) ^ (2 : ℤ) = -1 := by
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    linear_combination h6
  rw [h2, add_neg_cancel, zero_div]

end Root

section Complex

open Complex

/-- The number `-exp(πi/(2r))` is a primitive `4r`-th root of unity. -/
theorem isPrimitiveRoot_neg_exp {r : ℕ} (hr : 1 ≤ r) :
    IsPrimitiveRoot (-cexp (π * I / (2 * r))) (4 * r) := by
  have hcop : Nat.Coprime (2 * r + 1) (4 * r) := by
    have h1 : Nat.Coprime (2 * r + 1) r := by
      rw [show 2 * r + 1 = 1 + 2 * r by ring, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left r
    have h2 : Nat.Coprime (2 * r + 1) 2 := by
      rw [show 2 * r + 1 = 1 + r * 2 by ring, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left 2
    exact Nat.Coprime.mul_right (show Nat.Coprime (2 * r + 1) 4 from
      Nat.Coprime.pow_right 2 h2) h1
  have h := Complex.isPrimitiveRoot_exp_of_coprime (2 * r + 1) (4 * r) (by omega) hcop
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have he : cexp (2 * π * I * (((2 * r + 1 : ℕ) : ℂ) / ((4 * r : ℕ) : ℂ))) =
      -cexp (π * I / (2 * r)) := by
    rw [show (2 * π * I * (((2 * r + 1 : ℕ) : ℂ) / ((4 * r : ℕ) : ℂ))) =
      π * I / (2 * r) + π * I by push_cast; field_simp; ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rwa [he] at h

/-- The square of `-exp(πi/(2r))` is `exp(πi/r)`. -/
theorem neg_exp_sq (r : ℕ) : (-cexp (π * I / (2 * r))) ^ 2 = cexp (π * I / r) := by
  rw [neg_sq, sq, ← Complex.exp_add]
  congr 1
  ring

/-- At a primitive `4r`-th root of unity `A` with `A² = exp(πi/r)`, `r ≥ 2`, the value of the
Kirby colour on the unknot with framing `0` is the inverse of the square of
`√(2/r) sin(π/r)`. -/
theorem sq_sqrt_mul_sin_mul_colouredStabilizer_zero (A : ℂˣ) {r : ℕ} (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) (hA2 : (A : ℂ) ^ 2 = cexp (π * I / r)) :
    ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ 2 * colouredStabilizer A (range (r - 1)) 0 = 1 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have key := sq_mul_colouredStabilizer_zero A hr hA
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = cexp (-(π * I / r)) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hA2, Complex.exp_neg]
  have hdiff : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 2 * I * (Real.sin (π / r) : ℝ) := by
    rw [hA2, hinv, Complex.ofReal_sin]
    have h1 : π * I / r = ((π / r : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hdiff] at key
  have hb : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ 2 =
      2 / (r : ℂ) * ((Real.sin (π / r) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [hb]
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have key' : ((Real.sin (π / r) : ℝ) : ℂ) ^ 2 * colouredStabilizer A (range (r - 1)) 0 =
      (r : ℂ) / 2 := by
    linear_combination (-(1 : ℂ) / 4) * key +
      ((Real.sin (π / r) : ℝ) : ℂ) ^ 2 * colouredStabilizer A (range (r - 1)) 0 * hI
  rw [mul_assoc, key']
  field_simp

/-- The number `exp(πi/(2r))` is a primitive `4r`-th root of unity. -/
theorem isPrimitiveRoot_exp_pi_div {r : ℕ} (hr : 1 ≤ r) :
    IsPrimitiveRoot (cexp (π * I / (2 * r))) (4 * r) := by
  have h := Complex.isPrimitiveRoot_exp (4 * r) (by omega)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have he : cexp (2 * π * I / ((4 * r : ℕ) : ℂ)) = cexp (π * I / (2 * r)) := by
    congr 1
    push_cast
    field_simp
    ring
  rwa [he] at h

/-- The cube of `exp(πi/6)` is `i`. -/
theorem exp_pi_div_six_pow_three : cexp (π * I / (2 * (3 : ℕ))) ^ 3 = I := by
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (π * I / (2 * ((3 : ℕ) : ℂ))) = ((π / 2 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- The cube of `-exp(πi/6)` is `-i`. -/
theorem neg_exp_pi_div_six_pow_three : (-cexp (π * I / (2 * (3 : ℕ)))) ^ 3 = -I := by
  rw [Odd.neg_pow (by decide), exp_pi_div_six_pow_three]

/-- The number `√(2/r) sin(π/r)` is `1/√2` for `r = 3`. -/
theorem sqrt_mul_sin_three :
    √(2 / ((3 : ℕ) : ℝ)) * Real.sin (π / ((3 : ℕ) : ℝ)) = (√2)⁻¹ := by
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3, Real.sin_pi_div_three, Real.sqrt_div (by norm_num)]
  have hs3 : √3 ≠ 0 := by positivity
  have hs2 : √2 ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

end Complex

end WRT
