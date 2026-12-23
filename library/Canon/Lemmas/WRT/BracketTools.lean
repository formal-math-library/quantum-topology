/-
Tools for evaluating Kauffman brackets and linking matrices of small diagrams.
-/
import Canon.Diagram.Linking
import Canon.LinkPoly.MultiBracket
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.WRT.ChebyshevSum
import Mathlib.Algebra.Field.ZMod

/-!
# Tools for evaluating brackets and linking matrices of small diagrams

This file collects facts used to evaluate surgery formulas on concrete diagrams.  None of them
mentions the surgery formulas themselves.

## Main results

* `Diagram.PD.linking_of_numCrossings_eq_zero`: the linking numbers of a diagram without crossings
  vanish.
* `Diagram.PD.linkingMatrix_ofLink_apply`: the entries of the linking matrix of a diagram are its
  linking numbers.
* `LinkPoly.stateProfile`, `LinkPoly.bracketAt_eq_sum_stateProfile`: the Kauffman state sum from
  the list of the pairs (number of `B`-smoothings, number of circles) of the states.
* `LinkPoly.multiBracketAt_of_numCrossings_eq_zero`: the multi-bracket of a diagram without
  crossings.
* `LinkPoly.bracketAt_cable_one`, `LinkPoly.multiBracketAt_linear_of_unique`,
  `LinkPoly.multiBracketAt_linear_of_two`: the multi-bracket of a diagram with one or two
  components coloured by polynomials of degree at most one;
  `LinkPoly.multiBracketAt_quadratic_of_unique`: one component and degree at most two.
* `LinkPoly.multiBracketAt_C_mul`: the multi-bracket is homogeneous in the colours.
* `Matrix.posInertia_map_intCast_of_diag`, `Matrix.negInertia_map_intCast_of_diag`: the inertia
  of a diagonal integer matrix; `Diagram.PD.posInertia_of_numCrossings_eq_zero`,
  `Diagram.PD.negInertia_of_numCrossings_eq_zero`: the same for the matrix of given diagonal
  entries and the linking numbers of a diagram without crossings.
* `WRT.neg_sq_sub_inv_sq`: the two ways of writing the value `-A² - A⁻²` of a circle.
* `WRT.pow_six_eq_neg_one`, `WRT.pow_four_add_one`: a primitive twelfth root of unity `A` has
  `A ^ 6 = -1` and `A ^ 4 + 1 = A ^ 2`.
* `WRT.isPrimitiveRoot_two_zmod_thirteen`: the class of `2` is a primitive twelfth root of unity
  modulo `13`.
-/

namespace Diagram

namespace PD

/-- In a diagram without crossings all linking numbers, and all writhes of components, vanish. -/
theorem linking_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0)
    (a b : D.Component) : D.linking o a b = 0 := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  unfold linking
  exact Finset.sum_eq_zero fun c _ => isEmptyElim c

/-- The entries of the linking matrix of a link diagram are the linking numbers of the components
and, on the diagonal, the writhes of the components. -/
@[simp]
theorem linkingMatrix_ofLink_apply (D : PD) (o : D.Orientation) (a b : D.Component) :
    (FurtherTheory.GraphPD.ofLink D o).linkingMatrix a b = D.linking o b a :=
  rfl

end PD

end Diagram

namespace LinkPoly

open Diagram

/-- The pairs (number of crossings with the `B`-smoothing, number of circles) of all states of a
diagram. -/
def stateProfile (D : PD) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun s : D.State =>
    ((Finset.univ.filter fun c => s c = true).card, D.numCircles s)

/-- The Kauffman state sum of a diagram at a unit `A`, from the list of the pairs
(number of `B`-smoothings, number of circles) of its states. -/
theorem bracketAt_eq_sum_stateProfile {R : Type*} [CommRing R] (A : Rˣ) (D : PD) :
    bracketAt A D = ((stateProfile D).map fun p : ℕ × ℕ =>
      (A : R) ^ (D.numCrossings - p.1) * ((A⁻¹ : Rˣ) : R) ^ p.1 *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ p.2).sum := by
  unfold bracketAt stateProfile
  rw [Multiset.map_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcard : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = D.numCrossings := by
    have h1 : (Finset.univ.filter fun c => s c = false) =
        (Finset.univ.filter fun c => ¬ s c = true) := by
      ext c
      simp
    rw [h1, add_comm, Finset.card_filter_add_card_filter_not]
    simp [PD.Crossing]
  simp only [Function.comp_apply]
  congr 3
  omega

end LinkPoly

namespace LinkPoly

open Diagram Polynomial

variable {R : Type*} [CommRing R]

/-- The multi-bracket of a diagram without crossings is the product of the values of the colours
at the value of a circle. -/
theorem multiBracketAt_of_numCrossings_eq_zero (A : Rˣ) (D : PD) (h : D.numCrossings = 0)
    (p : D.Component → R[X]) :
    multiBracketAt A D p = ∏ c, (p c).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) :=
  sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero A D h p

/-- The Kauffman state sum of the cable with one copy of every component is that of the
diagram. -/
theorem bracketAt_cable_one (A : Rˣ) (D : PD) :
    bracketAt A (D.cable fun _ => 1) = bracketAt A D := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 D.cable_one_iso
  exact bracketAt_eq_of_isIsoVia A h

/-- The multi-bracket of a diagram with one component coloured by `a + b z` is `a + b ⟨D⟩`. -/
theorem multiBracketAt_linear_of_unique [Nontrivial R] (A : Rˣ) (D : PD) [Unique D.Component]
    (a : ℕ → R) :
    multiBracketAt A D (fun _ => ∑ i ∈ Finset.range 2, C (a i) * Chebyshev.S R i) =
      a 0 + a 1 * bracketAt A D := by
  rw [multiBracketAt_sum_of_unique, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (Chebyshev.S R 0 : R[X]) = X ^ 0 := by simp
  have h1 : (Chebyshev.S R 1 : R[X]) = X ^ 1 := by simp
  have e0 := multiBracketAt_monomial A D (fun _ => 0)
  have e1 := multiBracketAt_monomial A D (fun _ => 1)
  rw [bracketAt_cable_zero] at e0
  rw [bracketAt_cable_one] at e1
  rw [show ((0 : ℕ) : ℤ) = 0 from rfl, show ((1 : ℕ) : ℤ) = 1 from rfl, h0, h1, e0, e1, mul_one]

/-- The multi-bracket of a diagram with one component coloured by `a₀ + a₁ e₁ + a₂ e₂`, where
`e₂ = z² - 1`: it is `a₀ + a₁ ⟨D⟩ + a₂ (⟨D²⟩ - 1)` with `D²` the cable with two parallel
strands. -/
theorem multiBracketAt_quadratic_of_unique [Nontrivial R] (A : Rˣ) (D : PD) [Unique D.Component]
    (a : ℕ → R) :
    multiBracketAt A D (fun _ => ∑ i ∈ Finset.range 3, C (a i) * Chebyshev.S R i) =
      a 0 + a 1 * bracketAt A D + a 2 * (bracketAt A (D.cable fun _ => 2) - 1) := by
  have h2 : (Chebyshev.S R 2 : R[X]) =
      ∑ i ∈ Finset.range 2, C (if i = 0 then (-1 : R) else 1) * X ^ (2 * i) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Chebyshev.S_two]
    ring
  have e0 := multiBracketAt_monomial A D (fun _ => 0)
  have e1 := multiBracketAt_monomial A D (fun _ => 1)
  have e2 := multiBracketAt_monomial A D (fun _ => 2)
  rw [bracketAt_cable_zero] at e0
  rw [bracketAt_cable_one] at e1
  have hS2 : multiBracketAt A D (fun _ => Chebyshev.S R 2) =
      bracketAt A (D.cable fun _ => 2) - 1 := by
    rw [h2, multiBracketAt_sum_of_unique, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [mul_zero, mul_one, if_true, one_ne_zero, if_false]
    rw [e0, e2]
    ring
  have h0 : (Chebyshev.S R 0 : R[X]) = X ^ 0 := by simp
  have h1 : (Chebyshev.S R 1 : R[X]) = X ^ 1 := by simp
  rw [multiBracketAt_sum_of_unique, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, show ((0 : ℕ) : ℤ) = 0 from rfl, show ((1 : ℕ) : ℤ) = 1 from rfl,
    show ((2 : ℕ) : ℤ) = 2 from rfl, hS2, h0, h1, e0, e1, mul_one]

/-- The multi-bracket is homogeneous in the colours: multiplying the colour of each component `c`
by a constant `k c` multiplies the multi-bracket by the product of the constants. -/
theorem multiBracketAt_C_mul (A : Rˣ) (D : PD) (k : D.Component → R) (p : D.Component → R[X]) :
    multiBracketAt A D (fun c => C (k c) * p c) = (∏ c, k c) * multiBracketAt A D p := by
  rw [← multiBracketAt_of_subset A D (fun c => C (k c) * p c) (fun c => (p c).support) fun c => by
    intro n hn
    rw [mem_support_iff, coeff_C_mul] at hn
    exact mem_support_iff.2 (right_ne_zero_of_mul hn)]
  unfold multiBracketAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [coeff_C_mul, Finset.prod_mul_distrib]
  ring

/-- The multi-bracket with the colour `u + v z` on one component, the other colours fixed. -/
theorem multiBracketAt_update_linear (A : Rˣ) (D : PD) (q : D.Component → R[X])
    (j : D.Component) (u v : R) :
    multiBracketAt A D (Function.update q j (C u + C v * X)) =
      u * multiBracketAt A D (Function.update q j 1) +
        v * multiBracketAt A D (Function.update q j X) := by
  have h1 : (C u : R[X]) = u • (1 : R[X]) := by rw [smul_eq_C_mul, mul_one]
  have h2 : (C v : R[X]) * X = v • (X : R[X]) := by rw [smul_eq_C_mul]
  rw [multiBracketAt_update_add, h1, h2, multiBracketAt_update_smul, multiBracketAt_update_smul]

/-- The multi-bracket of a diagram with two components `a ≠ b` coloured by `x + y z`: the sum of
the brackets of the four cables with at most one copy of each component. -/
theorem multiBracketAt_linear_of_two [Nontrivial R] (A : Rˣ) (D : PD) {a b : D.Component}
    (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b) (x y : D.Component → R) :
    multiBracketAt A D (fun c => C (x c) + C (y c) * X) =
      x a * x b + y a * x b * bracketAt A (D.cable fun c => if c = a then 1 else 0) +
        x a * y b * bracketAt A (D.cable fun c => if c = a then 0 else 1) +
        y a * y b * bracketAt A D := by
  set p : D.Component → R[X] := fun c => C (x c) + C (y c) * X with hp
  have key : ∀ i j : ℕ, multiBracketAt A D
      (Function.update (Function.update p a (X ^ i)) b (X ^ j)) =
        bracketAt A (D.cable fun c => if c = a then i else j) := by
    intro i j
    have e : Function.update (Function.update p a (X ^ i)) b (X ^ j) =
        fun c => (X : R[X]) ^ (if c = a then i else j) := by
      funext c
      rcases hall c with rfl | rfl
      · rw [Function.update_of_ne hab, Function.update_self, if_pos rfl]
      · rw [Function.update_self, if_neg (Ne.symm hab)]
    rw [e, multiBracketAt_monomial]
  have step : ∀ t : R[X], multiBracketAt A D (Function.update p a t) =
      x b * multiBracketAt A D (Function.update (Function.update p a t) b 1) +
        y b * multiBracketAt A D (Function.update (Function.update p a t) b X) := by
    intro t
    have e : Function.update (Function.update p a t) b (C (x b) + C (y b) * X) =
        Function.update p a t := by
      rw [Function.update_eq_iff]
      exact ⟨by rw [Function.update_of_ne (Ne.symm hab)], fun _ _ => rfl⟩
    rw [← multiBracketAt_update_linear, e]
  have hpa : p = Function.update p a (C (x a) + C (y a) * X) := by
    rw [eq_comm, Function.update_eq_iff]
    exact ⟨rfl, fun _ _ => rfl⟩
  have c00 : (fun c : D.Component => if c = a then 0 else 0) = fun _ => 0 := by
    funext c
    split_ifs <;> rfl
  have c11 : (fun c : D.Component => if c = a then 1 else 1) = fun _ => 1 := by
    funext c
    split_ifs <;> rfl
  have k00 := key 0 0
  have k10 := key 1 0
  have k01 := key 0 1
  have k11 := key 1 1
  rw [pow_zero, c00, bracketAt_cable_zero] at k00
  rw [pow_one, pow_zero] at k10
  rw [pow_one, pow_zero] at k01
  rw [pow_one, c11, bracketAt_cable_one] at k11
  rw [hpa, multiBracketAt_update_linear, step 1, step X, k00, k10, k01, k11]
  ring

end LinkPoly

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of positive eigenvalues of a diagonal integer matrix is the number of its positive
diagonal entries. -/
theorem posInertia_map_intCast_of_diag (f : n → ℤ) :
    ((Matrix.of fun a b : n => if a = b then f a else 0).map (Int.cast : ℤ → ℝ)).posInertia =
      Fintype.card {c // 0 < f c} := by
  have h : (Matrix.of fun a b : n => if a = b then f a else 0).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun c => (f c : ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  rw [h, posInertia_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)

/-- The number of negative eigenvalues of a diagonal integer matrix is the number of its negative
diagonal entries. -/
theorem negInertia_map_intCast_of_diag (f : n → ℤ) :
    ((Matrix.of fun a b : n => if a = b then f a else 0).map (Int.cast : ℤ → ℝ)).negInertia =
      Fintype.card {c // f c < 0} := by
  have h : (Matrix.of fun a b : n => if a = b then f a else 0).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun c => (f c : ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  rw [h, negInertia_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => by simp)

end Matrix

namespace Diagram.PD

/-- The matrix with given diagonal entries and the linking numbers of a diagram without crossings
elsewhere is diagonal. -/
theorem of_linking_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0)
    (f : D.Component → ℤ) :
    (Matrix.of fun a b => if a = b then f a else D.linking o a b) =
      Matrix.of fun a b => if a = b then f a else 0 := by
  ext a b
  simp [D.linking_of_numCrossings_eq_zero o h]

/-- For a diagram without crossings, the matrix with given diagonal entries and the linking
numbers elsewhere has as many positive eigenvalues as positive diagonal entries. -/
theorem posInertia_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0)
    (f : D.Component → ℤ) :
    ((Matrix.of fun a b => if a = b then f a else D.linking o a b).map
      (Int.cast : ℤ → ℝ)).posInertia = Fintype.card {c // 0 < f c} := by
  rw [D.of_linking_of_numCrossings_eq_zero o h, Matrix.posInertia_map_intCast_of_diag]

/-- For a diagram without crossings, the matrix with given diagonal entries and the linking
numbers elsewhere has as many negative eigenvalues as negative diagonal entries. -/
theorem negInertia_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0)
    (f : D.Component → ℤ) :
    ((Matrix.of fun a b => if a = b then f a else D.linking o a b).map
      (Int.cast : ℤ → ℝ)).negInertia = Fintype.card {c // f c < 0} := by
  rw [D.of_linking_of_numCrossings_eq_zero o h, Matrix.negInertia_map_intCast_of_diag]

end Diagram.PD

namespace WRT

/-- The value of a circle, written with powers of the unit `A` or with powers of its value. -/
theorem neg_sq_sub_inv_sq {R : Type*} [CommRing R] (A : Rˣ) :
    -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  simp

/-- In a field, a quotient equal to `1` has equal numerator and denominator. -/
theorem eq_of_div_eq_one_of_field {K : Type*} [Field K] {a b : K} (h : a / b = 1) : a = b := by
  by_cases hb : b = 0
  · rw [hb, div_zero] at h
    exact absurd h zero_ne_one
  · exact (div_eq_one_iff_eq hb).1 h

variable {K : Type*} [Field K] {A : K}

/-- A primitive twelfth root of unity `A` in a field has `A ^ 6 = -1`. -/
theorem pow_six_eq_neg_one (hA : IsPrimitiveRoot A 12) : A ^ 6 = -1 :=
  pow_two_mul_eq_neg_one (r := 3) hA (by norm_num)

/-- A primitive twelfth root of unity `A` in a field has `A ^ 4 + 1 = A ^ 2`. -/
theorem pow_four_add_one (hA : IsPrimitiveRoot A 12) : A ^ 4 + 1 = A ^ 2 := by
  have h6 := pow_six_eq_neg_one hA
  have h4 : A ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hne : A ^ 2 + 1 ≠ 0 := by
    intro h
    apply h4
    linear_combination (A ^ 2 - 1) * h
  have hmul : (A ^ 2 + 1) * (A ^ 4 + 1 - A ^ 2) = 0 := by linear_combination h6
  rcases mul_eq_zero.1 hmul with h | h
  · exact absurd h hne
  · linear_combination h

/-- The class of `2` is a primitive twelfth root of unity modulo `13`. -/
theorem isPrimitiveRoot_two_zmod_thirteen : IsPrimitiveRoot (2 : ZMod 13) 12 := by
  rw [IsPrimitiveRoot.iff (by norm_num)]
  refine ⟨by decide, fun l hl hl12 => ?_⟩
  interval_cases l <;> decide

end WRT
