/-
Tools for the surgery formula of the SO(3) invariant of a 3-manifold with a framed link:
crossingless diagrams and the roots of unity of order `6` and `10`.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.TracePresentation
import Canon.Lemmas.WRT.OddLevelStabilizer
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tools for the `SO(3)` surgery formula of a pair

The `SO(3)` invariant of a 3-manifold with a framed link divides a coloured Kauffman bracket by
powers of the brackets of the unknots with framing `1` and `-1` coloured by the Kirby colour, one
for each positive and each negative eigenvalue of the linking matrix of the surgery components.
This file contains what is needed to evaluate such a quotient on the smallest diagrams: the
inertia of the linking matrix of the surgery components of a diagram without crossings, the
Kirby colour with two terms on framed unknots, and the arithmetic of the roots of unity of order
`6` and `10`, the cases `N = 3` and `N = 5` of the formula.

## Main results

* `WRT.posInertia_submatrix_of_numCrossings_eq_zero`,
  `WRT.negInertia_submatrix_of_numCrossings_eq_zero`: on a diagram without crossings the linking
  matrix of the surgery components has as many positive and negative eigenvalues as there are
  surgery circles with positive and with negative framing.
* `WRT.colouredStabilizer_range_two`: the colour `1 + ⟨e_1⟩ e_1` on the unknot with framing `k`
  has the bracket `1 + δ² μ_1^k`.
* `WRT.pow_five_of_orderOf_eq_ten`, `WRT.colouredStabilizer_of_orderOf_eq_ten`: at a root of
  unity `ζ` of order `10` these brackets are `ζ - ζ³` and `ζ² - ζ⁴` for the framings `1` and `-1`;
  `WRT.colouredStabilizer_ne_one_of_orderOf_eq_ten`: the first is not `1`.
* `WRT.loop_of_orderOf_eq_six`: at a root of unity of order `6` a circle has the value `1`.
* `WRT.colouredStabilizer_half_ne_zero`: at `A = exp(π i / r)`, `r ≥ 3` odd, the brackets of the
  unknots with framing `1` and `-1` coloured by `∑_{i=0}^{(r-3)/2} ⟨e_i⟩ e_i` are not zero.
-/

open Finset Complex Real Polynomial

namespace WRT

/-- A unit of the complex numbers of order `n` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_of_orderOf_eq {n : ℕ} {ζ : ℂˣ} (h : orderOf ζ = n) :
    IsPrimitiveRoot (ζ : ℂ) n := by
  rw [← h]
  exact IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf ζ)

/-- For every `n ≠ 0` the complex numbers have a unit of order `n`. -/
theorem exists_orderOf_eq (n : ℕ) (hn : n ≠ 0) : ∃ ζ : ℂˣ, orderOf ζ = n := by
  have h : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn
  exact ⟨(h.isUnit hn).unit, (IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)).eq_orderOf.symm⟩

section Crossingless

variable (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool)

/-- On a diagram without crossings the linking matrix of the components marked by `c` is
diagonal, with their framings on the diagonal. -/
theorem submatrix_framedLinkingMatrix_of_numCrossings_eq_zero (h0 : D.numCrossings = 0) :
    (framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _) Subtype.val =
      Matrix.of fun a b : {a // c a = true} => if a = b then f a else 0 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [framedLinkingMatrix]
  · have hab' : (a : D.Component) ≠ b := fun h => hab (Subtype.ext h)
    simp [framedLinkingMatrix, hab, hab', D.linking_of_numCrossings_eq_zero o h0]

/-- On a diagram without crossings the linking matrix of the components marked by `c` has as
many positive eigenvalues as there are marked circles with positive framing. -/
theorem posInertia_submatrix_of_numCrossings_eq_zero (h0 : D.numCrossings = 0) :
    (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).posInertia =
        Fintype.card {a : {a // c a = true} // 0 < f a} := by
  rw [submatrix_framedLinkingMatrix_of_numCrossings_eq_zero D o f c h0,
    Matrix.posInertia_map_intCast_of_diag]

/-- On a diagram without crossings the linking matrix of the components marked by `c` has as
many negative eigenvalues as there are marked circles with negative framing. -/
theorem negInertia_submatrix_of_numCrossings_eq_zero (h0 : D.numCrossings = 0) :
    (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).negInertia =
        Fintype.card {a : {a // c a = true} // f a < 0} := by
  rw [submatrix_framedLinkingMatrix_of_numCrossings_eq_zero D o f c h0,
    Matrix.negInertia_map_intCast_of_diag]

end Crossingless

/-- The bracket of the unknot with framing `k` coloured by `1 + ⟨e_1⟩ e_1` is `1 + δ² μ_1^k`,
where `δ = -A² - A⁻²` is the value of a circle and `μ_1 = -A³` the twist factor of the core. -/
theorem colouredStabilizer_range_two {R : Type*} [CommRing R] (A : Rˣ) (k : ℤ) :
    colouredStabilizer A (Finset.range 2) k =
      1 + (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * ((twistFactor A 1 ^ k : Rˣ) : R) := by
  unfold colouredStabilizer
  rw [twistedColor_range_two, neg_sq_sub_inv_sq]
  simp
  ring

/-- The colour `⟨e_0⟩ e_0 = 1`, the only term of the Kirby colour at `N = 3`, has the bracket `1`
on the unknot with any framing. -/
theorem colouredStabilizer_range_one {R : Type*} [CommRing R] (A : Rˣ) (k : ℤ) :
    colouredStabilizer A (Finset.range 1) k = 1 := by
  unfold colouredStabilizer twistedColor
  rw [Finset.sum_range_one, twistFactor_zero]
  simp

section Ten

variable {ζ : ℂˣ}

/-- A root of unity `ζ` of order `10` has `ζ⁵ = -1` and is a root of the tenth cyclotomic
polynomial `z⁴ - z³ + z² - z + 1`. -/
theorem pow_five_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    (ζ : ℂ) ^ 5 = -1 ∧ (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 - (ζ : ℂ) + 1 = 0 := by
  have hp : IsPrimitiveRoot (ζ : ℂ) 10 := isPrimitiveRoot_of_orderOf_eq h
  have h10 : (ζ : ℂ) ^ 10 = 1 := hp.pow_eq_one
  have h5 : (ζ : ℂ) ^ 5 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : (ζ : ℂ) ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e5 : (ζ : ℂ) ^ 5 = -1 := by
    have h0 : ((ζ : ℂ) ^ 5 - 1) * ((ζ : ℂ) ^ 5 + 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h) h5
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨e5, ?_⟩
  have hne : (ζ : ℂ) + 1 ≠ 0 := by
    intro h
    apply h2
    rw [eq_neg_of_add_eq_zero_left h]
    norm_num
  apply mul_left_cancel₀ hne
  linear_combination e5

/-- At a root of unity `ζ` of order `10` a circle has the value `-ζ² - ζ⁻² = ζ³ - ζ²`, which is
not zero, and the twist factor `-ζ³` of the core is neither `1` nor `-1`. -/
theorem loop_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    -(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2 ∧
      -(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 ∧ ((twistFactor ζ 1 : ℂˣ) : ℂ) ≠ 1 ∧
      ((twistFactor ζ 1 : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
  obtain ⟨e5, -⟩ := pow_five_of_orderOf_eq_ten h
  have hp : IsPrimitiveRoot (ζ : ℂ) 10 := isPrimitiveRoot_of_orderOf_eq h
  have h1 : (ζ : ℂ) ≠ 1 := by
    have := hp.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num : 1 < 10)
    rwa [pow_one] at this
  have h6 : (ζ : ℂ) ^ 6 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hz : (ζ : ℂ) ≠ 0 := ζ.ne_zero
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 4 := by
    linear_combination (-(ζ : ℂ) ^ 4) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e5
  have hδ : -(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2 := by
    rw [hw]
    linear_combination (-(ζ : ℂ) ^ 3) * e5
  refine ⟨hδ, ?_, ?_, ?_⟩
  · rw [hδ, show (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2 = (ζ : ℂ) ^ 2 * ((ζ : ℂ) - 1) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hz) (sub_ne_zero.2 h1)
  · rw [coe_twistFactor_one]
    intro h3
    apply h6
    linear_combination (-(ζ : ℂ) ^ 3 + 1) * h3
  · rw [coe_twistFactor_one]
    intro h3
    apply h6
    linear_combination h3

/-- At `N = 5` the Kirby colour is `ω₅ = 1 - [2] z`, and at a root of unity `ζ` of order `10` the
brackets of the unknots with framing `1` and `-1` coloured by it are `ζ - ζ³` and `ζ² - ζ⁴`; they
are different and not zero. -/
theorem colouredStabilizer_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    colouredStabilizer ζ (Finset.range 2) 1 = (ζ : ℂ) - (ζ : ℂ) ^ 3 ∧
      colouredStabilizer ζ (Finset.range 2) (-1) = (ζ : ℂ) ^ 2 - (ζ : ℂ) ^ 4 ∧
      (ζ : ℂ) - (ζ : ℂ) ^ 3 ≠ 0 ∧ (ζ : ℂ) ^ 2 - (ζ : ℂ) ^ 4 ≠ 0 ∧
      (ζ : ℂ) - (ζ : ℂ) ^ 3 ≠ (ζ : ℂ) ^ 2 - (ζ : ℂ) ^ 4 := by
  obtain ⟨e5, hΦ⟩ := pow_five_of_orderOf_eq_ten h
  obtain ⟨hδ, -, -, -⟩ := loop_of_orderOf_eq_ten h
  have hp : IsPrimitiveRoot (ζ : ℂ) 10 := isPrimitiveRoot_of_orderOf_eq h
  have h1 : (ζ : ℂ) ≠ 1 := by
    have := hp.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num : 1 < 10)
    rwa [pow_one] at this
  have h2 : (ζ : ℂ) ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hz : (ζ : ℂ) ≠ 0 := ζ.ne_zero
  have hμ : ((twistFactor ζ 1 ^ (-1 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 2 := by
    rw [zpow_neg_one, Units.val_inv_eq_inv_val, coe_twistFactor_one]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -e5)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [colouredStabilizer_range_two, hδ, zpow_one, coe_twistFactor_one]
    linear_combination hΦ + (-(ζ : ℂ) ^ 4 + 2 * (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2) * e5
  · rw [colouredStabilizer_range_two, hδ, hμ]
    linear_combination hΦ + ((ζ : ℂ) ^ 3 - 2 * (ζ : ℂ) ^ 2 + (ζ : ℂ)) * e5
  · rw [show (ζ : ℂ) - (ζ : ℂ) ^ 3 = (ζ : ℂ) * (1 - (ζ : ℂ) ^ 2) by ring]
    exact mul_ne_zero hz (sub_ne_zero.2 (Ne.symm h2))
  · rw [show (ζ : ℂ) ^ 2 - (ζ : ℂ) ^ 4 = (ζ : ℂ) ^ 2 * (1 - (ζ : ℂ) ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hz) (sub_ne_zero.2 (Ne.symm h2))
  · intro he
    have h0 : (ζ : ℂ) * ((1 - (ζ : ℂ)) * (1 - (ζ : ℂ) ^ 2)) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h0 with h | h
    · exact hz h
    · rcases mul_eq_zero.1 h with h | h
      · exact h1 (sub_eq_zero.1 h).symm
      · exact h2 (sub_eq_zero.1 h).symm

/-- At a root of unity of order `10` the bracket `⟨(U₊, ω₅)⟩ = 1 + δ² μ` of the unknot with
framing `1` coloured by the Kirby colour is not `1`. -/
theorem colouredStabilizer_ne_one_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    colouredStabilizer ζ (Finset.range 2) 1 ≠ 1 := by
  obtain ⟨-, hδ0, -, -⟩ := loop_of_orderOf_eq_ten h
  intro hS
  rw [colouredStabilizer_range_two, zpow_one] at hS
  have h0 : (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * ((twistFactor ζ 1 : ℂˣ) : ℂ) = 0 := by
    linear_combination hS
  rcases mul_eq_zero.1 h0 with h2 | h2
  · exact hδ0 (pow_eq_zero_iff (by norm_num) |>.1 h2)
  · exact (twistFactor ζ 1).ne_zero h2

end Ten

/-- At a root of unity `ζ` of order `6` a circle has the value `-ζ² - ζ⁻² = 1`, and
`(ζ² - ζ⁻²)² = -3`. -/
theorem loop_of_orderOf_eq_six {ζ : ℂˣ} (h : orderOf ζ = 6) :
    -(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 ∧
      ((ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = -3 := by
  have hp : IsPrimitiveRoot (ζ : ℂ) 6 := isPrimitiveRoot_of_orderOf_eq h
  have h6 : (ζ : ℂ) ^ 6 = 1 := hp.pow_eq_one
  have h3 : (ζ : ℂ) ^ 3 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : (ζ : ℂ) ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e3 : (ζ : ℂ) ^ 3 = -1 := by
    have h0 : ((ζ : ℂ) ^ 3 - 1) * ((ζ : ℂ) ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h) h3
    · exact eq_neg_of_add_eq_zero_left h
  have hne : (ζ : ℂ) + 1 ≠ 0 := by
    intro h
    apply h2
    rw [eq_neg_of_add_eq_zero_left h]
    norm_num
  have hΦ : (ζ : ℂ) ^ 2 - (ζ : ℂ) + 1 = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination e3
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 2 := by
    linear_combination (-(ζ : ℂ) ^ 2) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e3
  rw [hw]
  constructor
  · linear_combination (-1 : ℂ) * hΦ + (-(ζ : ℂ)) * e3
  · linear_combination hΦ + ((ζ : ℂ) + ((ζ : ℂ) ^ 2 - 2) * ((ζ : ℂ) ^ 3 - 1)) * e3

section Exp

/-- A sum over `0 ≤ i ≤ r - 2`, `r` odd, of a function with `g (r - 2 - i) = g i` is twice the
sum over the first half `0 ≤ i ≤ (r - 3) / 2`. -/
theorem sum_range_eq_two_mul_sum_half {M : Type*} [NonAssocSemiring M] {r : ℕ} (hr : Odd r)
    (g : ℕ → M) (hg : ∀ i, i < r - 1 → g (r - 2 - i) = g i) :
    ∑ i ∈ range (r - 1), g i = 2 * ∑ i ∈ range ((r - 1) / 2), g i := by
  obtain ⟨n, rfl⟩ := hr
  have e1 : 2 * n + 1 - 1 = n + n := by omega
  have e2 : (n + n) / 2 = n := by omega
  rw [e1, e2, sum_range_add, two_mul]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [← hg i (by omega)]
  congr 1
  omega

/-- At `A = exp(π i / r)` with `r ≥ 3` odd, the value on the unknot with framing `ε` of the colour
with all the `e_i`, `0 ≤ i ≤ r - 2`, is twice the value of the colour with the first half
`0 ≤ i ≤ (r - 3) / 2` of them. -/
theorem colouredStabilizer_range_eq_two_mul_half {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) (ε : ℤ) :
    colouredStabilizer A (range (r - 1)) ε
      = 2 * colouredStabilizer A (range ((r - 1) / 2)) ε := by
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum, loopValue_of_coe_eq A hA]
  refine sum_range_eq_two_mul_sum_half hr _ fun i hi => ?_
  rw [eval_chebyshevS_reflect hr h3 hi]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, coe_twistFactor_of_coe_eq A hA,
    coe_twistFactor_of_coe_eq A hA, twist_reflect hr hi]

/-- At `A = exp(π i / r)` with `r ≥ 3` odd the brackets of the unknots with framing `1` and `-1`
coloured by `∑_{i=0}^{(r-3)/2} ⟨e_i⟩ e_i` are not zero. -/
theorem colouredStabilizer_half_ne_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    colouredStabilizer A (range ((r - 1) / 2)) 1 ≠ 0 ∧
      colouredStabilizer A (range ((r - 1) / 2)) (-1) ≠ 0 := by
  have h1 := mu_mul_colouredStabilizer_one hr h3 A hA
  have h2 := mu_mul_colouredStabilizer_neg_one hr h3 A hA
  rw [colouredStabilizer_range_eq_two_mul_half hr h3 A hA] at h1 h2
  constructor
  · intro h0
    rw [h0, mul_zero, mul_zero] at h1
    exact Complex.exp_ne_zero _ h1.symm
  · intro h0
    rw [h0, mul_zero, mul_zero] at h2
    exact Complex.exp_ne_zero _ h2.symm

/-- The unit `exp(π i / N)` of the complex numbers has order `2N`, for `N ≥ 1`. -/
theorem orderOf_eq_two_mul_of_coe_eq {N : ℕ} (hN : 1 ≤ N) {ζ : ℂˣ}
    (hζ : (ζ : ℂ) = cexp (π * I / N)) : orderOf ζ = 2 * N := by
  have h := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  have e : (2 * π * I / ((2 * N : ℕ) : ℂ)) = π * I / N := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  rw [e, ← hζ] at h
  exact (IsPrimitiveRoot.coe_units_iff.1 h).eq_orderOf.symm

end Exp

end WRT
