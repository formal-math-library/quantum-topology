/-
Values on which the tests of the Turaev–Viro invariant at an odd level rest.
-/
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.TuraevViro.Colouring
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Manifold.SphereConnected
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Connected.Clopen

/-!
# Values at the levels `3` and `5`

Facts used by the tests of the Turaev–Viro invariant of odd level with the factor of the Betti
numbers, none of which mentions that invariant.

* The constant `η_r = 2 sin (2π/r) / √r`: `η₃ = 1` and `η₅² = (5 + √5)/10`.
* The quantum integers at `e^(2πi/3)`: `[2] = -1`.
* Values of the quantum `6j`-symbol `QuantumGroup.turaevViroSixJSymbol` at the levels `3` and `5`.
* Sums over the admissible colourings: at the level `3` the only one with even colours is zero; on
  the rotated tetrahedron they are `(0, 0)` and `(1, 0)` at the level `3`, and those with even
  colours at the level `5` are `(0, 0)`, `(2, 0)` and `(2, 2)`.
* The second homology with coefficients `ℤ/2` of the 3-sphere and of the closed 3-ball vanishes,
  and the number of the connected components of a connected space that avoid a set is `1` if the
  set is empty and `0` otherwise.
* The point of a tetrahedron on the cut at a vertex.
-/

namespace TuraevViro

open QuantumGroup

/-! ### The constant `η_r` -/

/-- `η₃ = 2 sin (2π/3) / √3 = 1`. -/
theorem eta_three : 2 * Real.sin (2 * Real.pi / ((3 : ℕ) : ℝ)) / Real.sqrt ((3 : ℕ) : ℝ) = 1 := by
  have h : Real.sin (2 * Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [h]
  push_cast
  field_simp

/-- `η₅² = (2 sin (2π/5) / √5)² = (5 + √5)/10`. -/
theorem eta_five_sq :
    (2 * Real.sin (2 * Real.pi / ((5 : ℕ) : ℝ)) / Real.sqrt ((5 : ℕ) : ℝ)) ^ 2 =
      (5 + Real.sqrt 5) / 10 := by
  have hc : Real.cos (2 * Real.pi / ((5 : ℕ) : ℝ)) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / ((5 : ℕ) : ℝ) = 2 * (Real.pi / 5) by push_cast; ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8) * h5
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi / ((5 : ℕ) : ℝ))
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [hc] at hs
  rw [div_pow, mul_pow]
  push_cast
  rw [h5]
  linear_combination (4 / 5) * hs - (1 / 20) * h5

/-- `η₅ = 2 sin (2π/5) / √5` is neither `0` nor `1`. -/
theorem eta_five_ne :
    2 * Real.sin (2 * Real.pi / ((5 : ℕ) : ℝ)) / Real.sqrt ((5 : ℕ) : ℝ) ≠ 0 ∧
      2 * Real.sin (2 * Real.pi / ((5 : ℕ) : ℝ)) / Real.sqrt ((5 : ℕ) : ℝ) ≠ 1 := by
  have h := eta_five_sq
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro h0
    rw [h0] at h
    nlinarith
  · intro h1
    rw [h1] at h
    nlinarith

/-! ### Quantum integers and `6j`-symbols at the levels `3` and `5` -/

/-- At `q = e^(2πi/3)`, `[2] = -1`. -/
theorem qInt_turaevViroRoot_three_two : QuantumGroup.qInt (turaevViroRoot 3) 2 = (-1 : ℂ) := by
  have h := balancedInt_turaevViroRoot_sub (r := 3) (by norm_num) 1
  rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num, balancedInt_eq_qInt, balancedInt_eq_qInt,
    qInt_one] at h
  exact h

/-- The number `2 sin (2π/r)`, as a complex number, is not zero for `r ≥ 3`. -/
theorem turaevViroZeta_ne_zero {r : ℕ} (hr : 3 ≤ r) : (turaevViroZeta r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr).ne'

/-- For `r ≥ 3` the `6j`-symbol of `(0, 0, 0, 0, 0, 0)` is `1`. -/
theorem turaevViroSixJSymbol_zero {r : ℕ} (hr : 3 ≤ r) :
    turaevViroSixJSymbol r 0 0 0 0 0 0 = 1 := by
  have hζ := turaevViroZeta_ne_zero hr
  rw [turaevViroSixJSymbol, triangleCoefficient_turaevViroRoot_zero r]
  simp [racahSum, racahFaceSum, racahQuadSum, balancedFactorial_zero, balancedFactorial_one,
    Fin.prod_univ_four, Fin.prod_univ_three, hζ]

/-- At the level `3` the `6j`-symbol of `(1, 0, 1, 1, 0, 1)` is `1`. -/
theorem turaevViroSixJSymbol_three_one_zero_one : turaevViroSixJSymbol 3 1 0 1 1 0 1 = 1 := by
  have hζ := turaevViroZeta_ne_zero (r := 3) le_rfl
  have h2 : balancedInt (turaevViroRoot 3) 2 = -1 := qInt_turaevViroRoot_three_two
  have hΔ : (triangleCoefficient (turaevViroRoot 3) (((1 : ℕ) : ℚ) / 2) (((1 : ℕ) : ℚ) / 2)
      (((0 : ℕ) : ℚ) / 2)) = Complex.I := by
    rw [triangleCoefficient_turaevViroRoot 3 1 1 0, show (1 + 1 - 0) / 2 = 1 from rfl,
      show (1 + 0 - 1) / 2 = 0 from rfl, show (1 + 1 + 0) / 2 + 1 = 2 from rfl,
      balancedFactorial_zero, balancedFactorial_one, balancedFactorial_two, h2]
    norm_num [neg_one_cpow_half]
  have hΔ1 : (triangleCoefficient (turaevViroRoot 3) (((1 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)
      (((1 : ℕ) : ℚ) / 2)) = Complex.I := by
    rw [triangleCoefficient_turaevViroRoot_rotate, triangleCoefficient_turaevViroRoot_rotate, hΔ]
  have hΔ2 : (triangleCoefficient (turaevViroRoot 3) (((0 : ℕ) : ℚ) / 2) (((1 : ℕ) : ℚ) / 2)
      (((1 : ℕ) : ℚ) / 2)) = Complex.I := by
    rw [triangleCoefficient_turaevViroRoot_rotate, hΔ]
  rw [turaevViroSixJSymbol, hΔ, hΔ1, hΔ2]
  simp [racahSum, racahFaceSum, racahQuadSum, balancedFactorial_zero, balancedFactorial_one,
    balancedFactorial_two, h2, Fin.prod_univ_four, Fin.prod_univ_three]
  field_simp

/-- At the level `5` the `6j`-symbol of `(2, 0, 2, 2, 0, 2)` is `1/[3]`. -/
theorem turaevViroSixJSymbol_five_two_zero_two :
    turaevViroSixJSymbol 5 2 0 2 2 0 2 = (QuantumGroup.qInt (turaevViroRoot 5) 3)⁻¹ := by
  have hζ := turaevViroZeta_ne_zero (r := 5) (by norm_num)
  have h2 : balancedInt (turaevViroRoot 5) 2 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 2) (by norm_num)
      (by norm_num)
  have h3 : balancedInt (turaevViroRoot 5) 3 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 3) (by norm_num)
      (by norm_num)
  have hΔ := triangleCoefficient_turaevViroRoot_two_two_zero_sq (r := 5) le_rfl (by decide)
  have hΔ1 : (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)
      (((2 : ℕ) : ℚ) / 2)) = (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2)
      (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)) := by
    rw [triangleCoefficient_turaevViroRoot_rotate, triangleCoefficient_turaevViroRoot_rotate]
  have hΔ2 : (triangleCoefficient (turaevViroRoot 5) (((0 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
      (((2 : ℕ) : ℚ) / 2)) = (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2)
      (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)) := by
    rw [triangleCoefficient_turaevViroRoot_rotate]
  have hI8 : Complex.I ^ 8 = 1 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  rw [turaevViroSixJSymbol, hΔ1, hΔ2, ← balancedInt_eq_qInt,
    show (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
        (((0 : ℕ) : ℚ) / 2)) * (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2)
        (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)) *
      (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
          (((0 : ℕ) : ℚ) / 2)) * (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2)
          (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2)) =
      ((triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2) (((0 : ℕ) : ℚ) / 2))
          ^ 2) ^ 2 by ring, hΔ]
  simp [racahSum, racahFaceSum, racahQuadSum, balancedFactorial_zero, balancedFactorial_two,
    balancedFactorial_three, Fin.prod_univ_four, Fin.prod_univ_three, hI8]
  field_simp

/-- At the level `5` the `6j`-symbol of `(2, 2, 2, 2, 2, 2)` is `-1/[4]!`. -/
theorem turaevViroSixJSymbol_five_two_two_two :
    turaevViroSixJSymbol 5 2 2 2 2 2 2 =
      -(QuantumGroup.qInt (turaevViroRoot 5) 2 * QuantumGroup.qInt (turaevViroRoot 5) 3 *
        QuantumGroup.qInt (turaevViroRoot 5) 4)⁻¹ := by
  have hζ := turaevViroZeta_ne_zero (r := 5) (by norm_num)
  have h2 : balancedInt (turaevViroRoot 5) 2 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 2) (by norm_num)
      (by norm_num)
  have h3 : balancedInt (turaevViroRoot 5) 3 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 3) (by norm_num)
      (by norm_num)
  have h4 : balancedInt (turaevViroRoot 5) 4 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 4) (by norm_num)
      (by norm_num)
  have h5 := balancedInt_turaevViroRoot_five_five
  have hΔ := triangleCoefficient_turaevViroRoot_two_two_two_sq 5
  have hI : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
  have hI12 : Complex.I ^ 12 = 1 := by
    rw [show 12 = 4 * 3 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  rw [turaevViroSixJSymbol, ← balancedInt_eq_qInt, ← balancedInt_eq_qInt, ← balancedInt_eq_qInt,
    show (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
        (((2 : ℕ) : ℚ) / 2)) * (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2)
        (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)) *
      (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)
          (((2 : ℕ) : ℚ) / 2)) * (triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2)
          (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2)) =
      ((triangleCoefficient (turaevViroRoot 5) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2) (((2 : ℕ) : ℚ) / 2))
          ^ 2) ^ 2 by ring, hΔ]
  simp [racahSum, racahFaceSum, racahQuadSum, hI, balancedFactorial_zero, balancedFactorial_one,
    balancedFactorial_four, balancedFactorial_five, h5, Fin.prod_univ_four, Fin.prod_univ_three,
    hI12]
  field_simp

/-- The `6j`-symbol of `(2, 0, 0, 2, 2, 2)`, whose sum is empty, is `0` at every level. -/
theorem turaevViroSixJSymbol_two_zero_zero_two_two_two (r : ℕ) :
    turaevViroSixJSymbol r 2 0 0 2 2 2 = 0 := by
  simp [turaevViroSixJSymbol, racahSum, racahFaceSum, racahQuadSum]

/-- At `q = e^(2πi/5)`, `[3] [3]⁻¹ = 1`: the weight of the colouring `(2, 0)` of the rotated
tetrahedron. -/
theorem qInt_five_three_mul_inv :
    QuantumGroup.qInt (turaevViroRoot 5) 3 * (QuantumGroup.qInt (turaevViroRoot 5) 3)⁻¹ =
      (1 : ℂ) := by
  have h3 : balancedInt (turaevViroRoot 5) 3 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 3) (by norm_num)
      (by norm_num)
  exact mul_inv_cancel₀ h3

/-- At `q = e^(2πi/5)`, `[3]² · (-1/[4]!) = -1`: the weight of the colouring `(2, 2)` of the
rotated tetrahedron. -/
theorem qInt_five_three_sq_mul_neg_inv :
    QuantumGroup.qInt (turaevViroRoot 5) 3 * QuantumGroup.qInt (turaevViroRoot 5) 3 *
      -(QuantumGroup.qInt (turaevViroRoot 5) 2 * QuantumGroup.qInt (turaevViroRoot 5) 3 *
        QuantumGroup.qInt (turaevViroRoot 5) 4)⁻¹ = (-1 : ℂ) := by
  have h2 : balancedInt (turaevViroRoot 5) 2 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 2) (by norm_num)
      (by norm_num)
  have h3 : balancedInt (turaevViroRoot 5) 3 = -balancedInt (turaevViroRoot 5) 2 := by
    rw [balancedInt_turaevViroRoot_five_three, balancedInt_turaevViroRoot_five_two]
    push_cast
    ring
  rw [← balancedInt_eq_qInt, ← balancedInt_eq_qInt, ← balancedInt_eq_qInt, h3,
    balancedInt_turaevViroRoot_five_four]
  field_simp

/-- At `q = e^(2πi/5)`, `1 - 1/[3] - 1/[4]! = 0`: with `[2] = 1/φ`, `[3] = -1/φ` and `[4] = -1`
this is `1 + φ - φ² = 0` for the golden ratio `φ`. -/
theorem one_sub_inv_qInt_five_three_sub_inv :
    (1 : ℂ) - (QuantumGroup.qInt (turaevViroRoot 5) 3)⁻¹ -
      (QuantumGroup.qInt (turaevViroRoot 5) 2 * QuantumGroup.qInt (turaevViroRoot 5) 3 *
        QuantumGroup.qInt (turaevViroRoot 5) 4)⁻¹ = 0 := by
  have h2 : balancedInt (turaevViroRoot 5) 2 ≠ 0 := by
    exact_mod_cast balancedInt_turaevViroRoot_ne_zero (r := 5) (by decide) (n := 2) (by norm_num)
      (by norm_num)
  have h3 : balancedInt (turaevViroRoot 5) 3 = -balancedInt (turaevViroRoot 5) 2 := by
    rw [balancedInt_turaevViroRoot_five_three, balancedInt_turaevViroRoot_five_two]
    push_cast
    ring
  have hx : balancedInt (turaevViroRoot 5) 2 ^ 2 + balancedInt (turaevViroRoot 5) 2 - 1 = 0 := by
    have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [balancedInt_turaevViroRoot_five_two]
    push_cast
    linear_combination (1 / 4 : ℂ) * h5
  rw [← balancedInt_eq_qInt, ← balancedInt_eq_qInt, ← balancedInt_eq_qInt, h3,
    balancedInt_turaevViroRoot_five_four]
  field_simp
  linear_combination hx

/-! ### Sums over admissible colourings -/

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- At the level `3` the only admissible colouring with even colours is zero. -/
theorem sum_filter_even_admissibleColourings_three {N : Type*} [AddCommMonoid N]
    (T : GluedTetrahedra M) (F : (T.Edge → ℕ) → N) :
    ∑ c ∈ (T.admissibleColourings 3).filter fun c => ∀ e, Even (c e), F c = F fun _ => 0 := by
  classical
  have h : ((T.admissibleColourings 3).filter fun c => ∀ e, Even (c e)) = {fun _ => 0} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hc, -⟩, he⟩
      funext e
      have h1 := hc e
      have h2 := he e
      rw [Nat.even_iff] at h2
      omega
    · rintro rfl
      exact ⟨⟨fun _ => Nat.zero_lt_two, fun x => by simp [sideColours, colour, Admissible]⟩,
        fun _ => Even.zero⟩
  rw [h, Finset.sum_singleton]

end GluedTetrahedra

namespace rotatedTetrahedron

open GluedTetrahedra

/-- The admissible colourings of the rotated tetrahedron at the level `3` are `(0, 0)` and
`(1, 0)`. -/
theorem sum_admissibleColourings_three {N : Type*} [AddCommMonoid N]
    (F : (rotatedTetrahedron.Edge → ℕ) → N) :
    ∑ c ∈ rotatedTetrahedron.admissibleColourings 3, F c =
      F (colouring 0 0) + F (colouring 1 0) := by
  rw [sum_admissibleColourings]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero]

/-- The admissible colourings with even colours of the rotated tetrahedron at the level `5` are
`(0, 0)`, `(2, 0)` and `(2, 2)`. -/
theorem sum_filter_even_admissibleColourings_five {N : Type*} [AddCommMonoid N]
    (F : (rotatedTetrahedron.Edge → ℕ) → N) :
    ∑ c ∈ (rotatedTetrahedron.admissibleColourings 5).filter fun c => ∀ e, Even (c e), F c =
      F (colouring 0 0) + F (colouring 2 0) + F (colouring 2 2) := by
  rw [Finset.sum_filter, sum_admissibleColourings]
  simp only [forall_even_colouring]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, if_false,
    add_zero, and_true, and_false, add_assoc]

end rotatedTetrahedron

/-! ### Homology and connected components -/

/-- The second homology of the 3-sphere with coefficients `ℤ/2` has dimension `0`. -/
theorem finrank_singularHomology_two_sphere :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) = 0 := by
  have := AlgebraicTopology.subsingleton_singularHomology_sphere
    (M := ModuleCat.of (ZMod 2) (ZMod 2)) (k := 2) (d := 3) (by norm_num) (by norm_num)
  exact Module.finrank_zero_of_subsingleton

/-- The closed unit ball of `ℝ³` is contractible. -/
theorem contractibleSpace_closedBall :
    ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The second homology of the closed 3-ball with coefficients `ℤ/2` has dimension `0`. -/
theorem finrank_singularHomology_two_closedBall :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))) = 0 := by
  have := contractibleSpace_closedBall
  have := AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of (ZMod 2) (ZMod 2)) (n := 2) (by norm_num)
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact Module.finrank_zero_of_subsingleton

/-- A connected space has one connected component. -/
theorem natCard_connectedComponents {X : Type*} [TopologicalSpace X] [ConnectedSpace X] :
    Nat.card (ConnectedComponents X) = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- In a connected space the number of the connected components that do not meet the empty set
is `1`. -/
theorem natCard_components_avoiding_empty {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {S : Set X} (hS : S = ∅) :
    Nat.card {C : ConnectedComponents X // ∀ x : X, ConnectedComponents.mk x = C → x ∉ S} = 1 := by
  subst hS
  rw [← natCard_connectedComponents (X := X)]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun C x _ => Set.notMem_empty x)

/-- In a connected space no connected component avoids a nonempty set. -/
theorem natCard_components_avoiding_of_nonempty {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {S : Set X} (hS : S.Nonempty) :
    Nat.card {C : ConnectedComponents X // ∀ x : X, ConnectedComponents.mk x = C → x ∉ S} = 0 := by
  obtain ⟨x, hx⟩ := hS
  have : IsEmpty {C : ConnectedComponents X //
      ∀ x : X, ConnectedComponents.mk x = C → x ∉ S} :=
    ⟨fun C => C.2 x (Subsingleton.elim _ _) hx⟩
  exact Nat.card_of_isEmpty

/-- In a connected space the one connected component meets every nonempty set. -/
theorem natCard_components_meeting_of_nonempty {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {S : Set X} (hS : S.Nonempty) :
    Nat.card {C : ConnectedComponents X // ∃ x : X, ConnectedComponents.mk x = C ∧ x ∈ S} = 1 := by
  obtain ⟨x, hx⟩ := hS
  rw [← natCard_connectedComponents (X := X)]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun C => ⟨x, Subsingleton.elim _ _, hx⟩)

/-! ### A point on the cut at a vertex -/

/-- The point of the tetrahedron with the coordinate `2 / 3` at the vertex `a` and `1 / 9` at the
three other vertices: the centre of the cut at `a`. -/
noncomputable def cutCentre (a : Fin 4) : Fin 4 → ℝ := fun b => if b = a then 2 / 3 else 1 / 9

/-- The centre of the cut at a vertex lies in the truncated tetrahedron. -/
theorem cutCentre_mem (I : Fin 4 → Prop) (a : Fin 4) : cutCentre a ∈ truncatedTetrahedron I := by
  refine ⟨⟨fun b => ?_, ?_⟩, fun b _ => ?_⟩
  · unfold cutCentre
    split_ifs <;> norm_num
  · fin_cases a <;> simp [cutCentre, Fin.sum_univ_four] <;> norm_num
  · unfold cutCentre
    split_ifs <;> norm_num

/-- The coordinate of the centre of the cut at `a` at the vertex `a` is `2 / 3`. -/
theorem cutCentre_self (a : Fin 4) : cutCentre a a = 2 / 3 :=
  if_pos rfl

end TuraevViro
