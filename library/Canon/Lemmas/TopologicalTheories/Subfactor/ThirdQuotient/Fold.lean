/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Arm
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.ComplexScaled
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The larger 2D2 graph folded by the exchange of its arms

The quotient of the larger 2D2 graph by the signed exchange of the arms has two vertices over each
fixed vertex and one over each pair. The folding is a biunitary connection of dimension `√2`,
with cells in the Gaussian integers up to scales, whose product with its conjugate receives
morphisms from the unit and from the exchange.

## Main definitions

* `FarTopology.Subfactor.ThirdQuotient.foldGraph`, `foldData`, `foldConn`.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.fold_unit_mem_flat`, `fold_arm_mem_flat`.
-/

open Subfactor SmallIndexSubfactors
open scoped ComplexConjugate ComplexOrder

namespace FarTopology.Subfactor.ThirdQuotient

open TwoDTwo

/-- The edges of the folded graph. -/
def foldAdjTable (a b : Fin 11) : Bool :=
  (a, b) ∈ ([(0, 6), (1, 7), (2, 6), (3, 7), (2, 8), (3, 8), (4, 8), (5, 8), (5, 9), (5, 10)] :
    List (Fin 11 × Fin 11)) ||
  (b, a) ∈ ([(0, 6), (1, 7), (2, 6), (3, 7), (2, 8), (3, 8), (4, 8), (5, 8), (5, 9), (5, 10)] :
    List (Fin 11 × Fin 11))

/-- The even vertices of the folded graph. -/
def foldEven (a : Fin 11) : Bool :=
  decide (a.val < 6)

/-- The numbers of vertices of the larger graph over those of the folded one. -/
def foldSize : Fin 11 → ℕ :=
  ![1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1]

/-- A vertex of the larger graph over each vertex of the folded one. -/
def foldRepresentative : Fin 11 → Fin 10 :=
  ![0, 0, 1, 1, 2, 3, 6, 6, 7, 9, 9]

/-- The Perron vector of the folded graph without the factor of the colour and `√2`. -/
def foldWeight (a : Fin 11) : CellRing :=
  (foldSize a : CellRing) * bigWeight (foldRepresentative a)

/-- The weights of the folded graph are positive. -/
theorem foldWeight_pos : ∀ a, IsPos (foldWeight a) := by
  decide

/-- The folded graph. -/
@[reducible] noncomputable def foldGraph : StringGraph where
  V := Fin 11
  adj a b := foldAdjTable a b = true
  adj_symm {a b} h := by revert a b; decide
  start a := foldEven a = true
  start_iff_not {a b} h := by revert a b; decide
  μ a := (Real.sqrt 2)⁻¹ * (colourFactor (foldEven a) * value (foldWeight a))
  μ_pos a := mul_pos (inv_pos.2 (Real.sqrt_pos.2 two_pos))
    (mul_pos (colourFactor_pos _) (value_pos (foldWeight_pos a)))
  β := modulus
  β_pos := modulus_pos
  sum_μ a := by
    refine (Finset.sum_congr rfl fun b _ => (mul_ite_zero _ _ _).symm).trans ?_
    rw [← Finset.mul_sum,
      sum_weight_eq foldAdjTable foldEven foldWeight (by decide) (by decide +kernel) a]
    ring

/-- The upper ends of the fourteen vertical edges of the folding. -/
def foldUpper : Fin 14 → Fin 10 :=
  ![0, 0, 1, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 9]

/-- The lower ends of the fourteen vertical edges of the folding. -/
def foldLower : Fin 14 → Fin 11 :=
  ![0, 1, 2, 3, 4, 5, 5, 4, 6, 7, 8, 8, 9, 10]

/-- The scales of the folding. -/
def foldScale : Fin 14 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]

/-- The cells of the folding without their scales. -/
def foldCell (e e' : Fin 14) : GaussianInt :=
  match e.1, e'.1 with
  | 3, 11 | 11, 3 =>
    ⟨-1, 0⟩
  | 6, 13 | 12, 6 =>
    ⟨0, -1⟩
  | 6, 12 | 13, 6 =>
    ⟨0, 1⟩
  | 2, 10 | 2, 11 | 3, 10 | 4, 10 | 5, 10 | 5, 12 | 5, 13 | 6, 11 | 7, 11 | 10, 2 | 10, 3
  | 10, 4 | 10, 5 | 11, 2 | 11, 6 | 11, 7 | 12, 5 | 13, 5 =>
    ⟨1, 0⟩
  | 0, 8 | 1, 9 | 2, 8 | 3, 9 | 8, 0 | 8, 2 | 9, 1 | 9, 3 =>
    ⟨2, 0⟩
  | _, _ => 0

/-- A positive natural number has positive image. -/
theorem toComplex_natCast_pos {n : ℕ} (h : 0 < n) :
    0 < GaussianInt.toComplex (n : GaussianInt) := by
  rw [map_natCast]
  exact_mod_cast h

/-- The scaled data of the folding. -/
noncomputable def foldData :
    ComplexScaledData GaussianInt.toComplex bigGraph foldGraph where
  E := Fin 14
  s := foldUpper
  t := foldLower
  start_iff := by decide
  S := foldCell
  Δ e := (foldScale e : GaussianInt)
  νK _ := 1
  νL b := (foldSize b : GaussianInt)
  k := 2
  Δ_pos e := toComplex_natCast_pos (by revert e; decide)
  νK_pos _ := by
    rw [map_one]
    exact one_pos
  νL_pos b := toComplex_natCast_pos (by revert b; decide)
  k_pos := toComplex_natCast_pos (n := 2) two_pos
  herm e e' := by
    rw [← GaussianInt.toComplex_star]
    exact congrArg _ ((show ∀ e e', star (foldCell e e') = foldCell e' e by decide +kernel) e e')
  supp := by decide +kernel
  hν e e' h _ := by
    have hc : ∀ e, foldEven (foldLower e) = bigEven (foldUpper e) := by decide
    have hw : ∀ e, foldWeight (foldLower e) =
        (foldSize (foldLower e) : CellRing) * bigWeight (foldUpper e) := by decide
    change (GaussianInt.toComplex (foldSize (foldLower e') : GaussianInt)).re *
        (GaussianInt.toComplex 1).re *
        ((colourFactor (bigEven (foldUpper e')) * value (bigWeight (foldUpper e'))) *
          ((Real.sqrt 2)⁻¹ *
            (colourFactor (foldEven (foldLower e)) * value (foldWeight (foldLower e))))) =
      colourFactor (bigEven (foldUpper e)) * value (bigWeight (foldUpper e)) *
          ((Real.sqrt 2)⁻¹ *
            (colourFactor (foldEven (foldLower e')) * value (foldWeight (foldLower e')))) *
        ((GaussianInt.toComplex (foldSize (foldLower e) : GaussianInt)).re *
          (GaussianInt.toComplex 1).re)
    rw [hc, hc, hw, hw, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast,
      map_one, Complex.natCast_re, Complex.natCast_re]
    ring
  left := by decide +kernel
  right := by decide +kernel
  dim := Real.sqrt 2
  dim_pos := Real.sqrt_pos.2 two_pos
  sum_μ_t a := by
    have hc : ∀ e, foldEven (foldLower e) = bigEven (foldUpper e) := by decide
    have hw : ∀ a, ∑ e, (if foldUpper e = a then foldWeight (foldLower e) else 0) =
        2 * bigWeight a := by decide +kernel
    have h : ∀ e, (if foldUpper e = a then (Real.sqrt 2)⁻¹ *
        (colourFactor (foldEven (foldLower e)) * value (foldWeight (foldLower e))) else 0) =
        (Real.sqrt 2)⁻¹ * colourFactor (bigEven a) *
          value (if foldUpper e = a then foldWeight (foldLower e) else 0) := fun e => by
      split_ifs with he
      · rw [hc, he, mul_assoc]
      · rw [map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun e _ => h e).trans ?_
    rw [← Finset.mul_sum, ← map_sum, hw, map_mul, map_ofNat]
    change (Real.sqrt 2)⁻¹ * colourFactor (bigEven a) * (2 * value (bigWeight a)) =
      Real.sqrt 2 * (colourFactor (bigEven a) * value (bigWeight a))
    field_simp
    rw [Real.sq_sqrt two_pos.le]
    ring
  sum_μ_s b := by
    have hc : ∀ e, bigEven (foldUpper e) = foldEven (foldLower e) := by decide
    have hw : ∀ b, ∑ e, (if foldLower e = b then bigWeight (foldUpper e) else 0) =
        foldWeight b := by decide +kernel
    have h : ∀ e, (if foldLower e = b then colourFactor (bigEven (foldUpper e)) *
        value (bigWeight (foldUpper e)) else 0) =
        colourFactor (foldEven b) *
          value (if foldLower e = b then bigWeight (foldUpper e) else 0) := fun e => by
      split_ifs with he
      · rw [hc, he]
      · rw [map_zero, mul_zero]
    refine (Finset.sum_congr rfl fun e _ => h e).trans ?_
    rw [← Finset.mul_sum, ← map_sum, hw]
    change _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * _)
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.2 two_pos).ne']
  β_eq := rfl

/-- The folding. -/
noncomputable abbrev foldConn : Connection bigGraph foldGraph :=
  foldData.toConnection

/-- The product of the folding with its conjugate, in the category of connections. -/
noncomputable abbrev foldObj : ConnCat bigGraph :=
  foldConn.comp foldConn.dual

/-- The scaled presentation of the product of the folding with its conjugate. -/
noncomputable def foldSquareScaling :
    ComplexScaling GaussianInt.toComplex (fun a => (GaussianInt.toComplex (foldData.νK a)).re)
      (fun a => (GaussianInt.toComplex (foldData.νK a)).re) (foldConn.comp foldConn.dual) :=
  foldData.scaling.comp (fun a => re_pos_of_pos _ (foldData.νK_pos a))
    (fun b => re_pos_of_pos _ (foldData.νL_pos b)) foldData.dualScaling

/-- The scaled presentation of the unit. -/
noncomputable def unitComplexScaling :
    ComplexScaling GaussianInt.toComplex (fun a => (GaussianInt.toComplex (foldData.νK a)).re)
      (fun a => (GaussianInt.toComplex (foldData.νK a)).re) (Connection.one bigGraph) :=
  ComplexScaling.ofAut _ _ _ _ (fun _ => rfl) (fun a => re_pos_of_pos _ (foldData.νK_pos a))

/-- The scaled presentation of the exchange. -/
noncomputable def armComplexScaling :
    ComplexScaling GaussianInt.toComplex (fun a => (GaussianInt.toComplex (foldData.νK a)).re)
      (fun a => (GaussianInt.toComplex (foldData.νK a)).re) armConn where
  S a b := if bigAdjTable a b = true then ((armUnit a b : ℤ) : GaussianInt) else 0
  D _ := 1
  D_pos _ := by
    rw [map_one]
    exact one_pos
  κ := 1
  κ_pos := by
    rw [map_one]
    exact one_pos
  W_eq a b := by
    change (if bigAdjTable a b = true then ((armUnit a b : ℤ) : ℂ) else 0) =
      GaussianInt.toComplex (if bigAdjTable a b = true then ((armUnit a b : ℤ) : GaussianInt)
        else 0) * ((Real.sqrt (GaussianInt.toComplex 1).re *
        Real.sqrt (GaussianInt.toComplex 1).re *
        Real.sqrt ((GaussianInt.toComplex 1).re / (GaussianInt.toComplex 1).re) /
          (GaussianInt.toComplex 1).re : ℝ) : ℂ)
    rw [map_one, Complex.one_re]
    simp only [div_one, Real.sqrt_one, mul_one, Complex.ofReal_one]
    split_ifs
    · rw [map_intCast]
    · rw [map_zero]

/-- The partner of a vertical edge of the folding under the exchange. -/
def foldPartner : Fin 14 → Fin 14 :=
  ![0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 11, 10, 12, 13]

/-- The field from the unit on the pairs of equal edges. -/
def foldUnitEntry : Fin 14 → GaussianInt :=
  ![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]

/-- The field from the exchange on the pairs of partners. -/
def foldArmEntry : Fin 14 → GaussianInt :=
  ![⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩,
    ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩]

/-- A non-zero flat field from the unit to the product of the folding with its conjugate. -/
theorem fold_unit_mem_flat :
    ∃ c, c ∈ Connection.Flat (Connection.one bigGraph) (foldConn.comp foldConn.dual) ∧ c ≠ 0 := by
  refine ⟨_, flat_of_complexScaling _ unitComplexScaling foldSquareScaling
    (fun (p : {p : Fin 14 × Fin 14 // foldLower p.1 = foldLower p.2}) (x : Fin 10) =>
      if p.1.1 = p.1.2 ∧ foldUpper p.1.1 = x then foldUnitEntry p.1.1 else 0)
    ?_ ?_, flat_of_complexScaling_ne_zero _ _ _ _ ⟨((0 : Fin 14), (0 : Fin 14)), rfl⟩
      (0 : Fin 10) ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [if_pos ⟨rfl, by decide⟩]
    exact (toComplex_natCast_pos (n := 2) two_pos).ne'

/-- A non-zero flat field from the exchange to the product of the folding with its conjugate. -/
theorem fold_arm_mem_flat :
    ∃ c, c ∈ Connection.Flat armConn (foldConn.comp foldConn.dual) ∧ c ≠ 0 := by
  refine ⟨_, flat_of_complexScaling _ armComplexScaling foldSquareScaling
    (fun (p : {p : Fin 14 × Fin 14 // foldLower p.1 = foldLower p.2}) (x : Fin 10) =>
      if foldPartner p.1.1 = p.1.2 ∧ foldUpper p.1.1 = x then foldArmEntry p.1.1 else 0)
    ?_ ?_, flat_of_complexScaling_ne_zero _ _ _ _ ⟨((0 : Fin 14), (0 : Fin 14)), rfl⟩
      (0 : Fin 10) ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [if_pos ⟨by decide, by decide⟩]
    exact (toComplex_natCast_pos (n := 2) two_pos).ne'

end FarTopology.Subfactor.ThirdQuotient
