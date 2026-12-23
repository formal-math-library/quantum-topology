/-
Colours of a curve numbered by all integers.
-/
import Canon.Lemmas.WRT.LarsenWang.CurvePair

/-!
# Colours numbered by the integers

The integers `l` and `-1 - l` stand for one colour.  In this numbering the neighbours of `l` are
`l + 1` and `l - 1` for every colour, the middle one included, and two-step paths have one
relation.

## Main definitions

* `WRT.LarsenWang.colourIndex`, `WRT.LarsenWang.intProj`.

## Main results

* `WRT.LarsenWang.IsCurveOperator.apply_eq_add_int`: the image lies in the two neighbours;
* `WRT.LarsenWang.IsCurveOperator.int_path`: the relation of two-step paths.
-/

noncomputable section

open Finset Polynomial
open scoped InnerProductSpace

namespace WRT.LarsenWang

variable {A : ℂˣ} {m : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {x y w : Module.End ℂ V}

/-- The colour of an integer. -/
def colourIndex (l : ℤ) : ℕ := if 0 ≤ l then l.toNat else (-1 - l).toNat

/-- The projection to the colour of an integer. -/
def intProj (A : ℂˣ) (m : ℕ) (x : Module.End ℂ V) (l : ℤ) : Module.End ℂ V :=
  colourProj A m x (colourIndex l)

/-- The value of the colour of an integer. -/
theorem colourValue_colourIndex (A : ℂˣ) (l : ℤ) :
    colourValue A (colourIndex l) = colourValue A l := by
  unfold colourIndex
  split_ifs with h
  · rw [Int.toNat_of_nonneg h]
  · rw [Int.toNat_of_nonneg (by omega), colourValue_reflect]

/-- A natural number is its own colour. -/
theorem colourIndex_natCast (k : ℕ) : colourIndex k = k := by simp [colourIndex]

/-- Two integers have one colour when they are equal or add up to `-1`. -/
theorem colourIndex_eq_iff (l l' : ℤ) :
    colourIndex l = colourIndex l' ↔ l = l' ∨ l + l' = -1 := by
  unfold colourIndex
  split_ifs <;> omega

/-- Polynomials in commuting operators commute. -/
theorem aeval_commute_aeval (h : Commute x w) (P Q : ℂ[X]) :
    Commute (aeval x P) (aeval w Q) := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' => rw [map_add]; exact hP.add_left hP'
  | monomial n a =>
    rw [aeval_monomial]
    refine (Algebra.commute_algebraMap_left _ _).mul_left (Commute.pow_left ?_ n)
    induction Q using Polynomial.induction_on' with
    | add Q Q' hQ hQ' => rw [map_add]; exact hQ.add_right hQ'
    | monomial k b =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_right _ _).mul_right (h.pow_right k)

/-- Commuting operators have commuting projections. -/
theorem colourProj_comm (h : Commute x w) (i k : ℕ) (v : V) :
    colourProj A m x i (colourProj A m w k v) = colourProj A m w k (colourProj A m x i v) := by
  unfold colourProj
  split_ifs
  · exact LinearMap.congr_fun
      (aeval_commute_aeval h (Lagrange.basis _ _ i) (Lagrange.basis _ _ k)).eq v
  all_goals simp

/-- An operator that commutes with `x` commutes with its projections. -/
theorem colourProj_apply_comm (h : Commute x w) (i : ℕ) (v : V) :
    colourProj A m x i (w v) = w (colourProj A m x i v) := by
  unfold colourProj
  split_ifs
  · have := aeval_commute_aeval h (Lagrange.basis (range m)
      (fun i : ℕ => colourValue A i) i) X
    rw [aeval_X] at this
    exact LinearMap.congr_fun this.eq v
  · simp

/-- The weight of the neighbour above. -/
theorem weight_up (A : ℂˣ) (l : ℤ) :
    2 * colourValue A l - powerValue A 2 * colourValue A (l + 1) =
      -(powerDiff A 2 * powerDiff A (2 * l + 3)) := by
  have h1 := powerValue_add_powerValue A (2 * (l + 1) + 1) 2
  have h2 := powerValue_sub_powerValue A (2 * l + 3) 2
  simp only [colourValue]
  ring_nf at h1 h2 ⊢
  linear_combination h1 - h2

/-- The weight of the neighbour below. -/
theorem weight_down (A : ℂˣ) (l : ℤ) :
    2 * colourValue A l - powerValue A 2 * colourValue A (l - 1) =
      powerDiff A 2 * powerDiff A (2 * l - 1) := by
  have h1 := powerValue_add_powerValue A (2 * (l - 1) + 1) 2
  have h2 := powerValue_sub_powerValue A (2 * l - 1) 2
  simp only [colourValue]
  ring_nf at h1 h2 ⊢
  linear_combination h1 + h2

/-- The two neighbours of a colour have values differing by a product of two differences. -/
theorem neighbour_sub (A : ℂˣ) (l : ℤ) :
    colourValue A (l + 1) - colourValue A (l - 1) = powerDiff A (2 * l + 1) * powerDiff A 2 := by
  rw [colourValue, colourValue, ← powerValue_sub_powerValue]
  ring_nf

section Root

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
include hA

/-- A difference with a non-zero exponent less than half the order. -/
theorem powerDiff_ne_zero_of_bound {n : ℤ} (h0 : n ≠ 0) (hlo : -(2 * m + 1 : ℤ) < n)
    (hhi : n < 2 * m + 1) : powerDiff A n ≠ 0 :=
  powerDiff_ne_zero hA fun ⟨c, hc⟩ => by
    push_cast at hc
    rcases lt_trichotomy c 0 with hn | hn | hn
    · nlinarith
    · subst hn; omega
    · nlinarith

/-- The sum of a square and its inverse is not zero. -/
theorem powerValue_two_ne_zero (hm : 0 < m) : powerValue A 2 ≠ 0 := fun h => by
  have h4 : powerDiff A 4 = powerDiff A 2 * powerValue A 2 := by
    simp only [powerDiff, powerValue, show (4 : ℤ) = 2 + 2 from rfl, zpow_add₀ A.ne_zero]
    ring
  rw [h, mul_zero] at h4
  refine powerDiff_ne_zero hA (n := 4) ?_ h4
  intro hd
  have h1 : (2 * m + 1 : ℕ) ∣ 4 := by exact_mod_cast hd
  have h2 := Nat.le_of_dvd (by norm_num) h1
  obtain rfl : m = 1 := by omega
  omega

end Root

namespace IsCurveOperator

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hx : IsCurveOperator A m x)
include hA hx

/-- The projection lands in the colour. -/
theorem apply_intProj (l : ℤ) (v : V) :
    x (intProj A m x l v) = colourValue A l • intProj A m x l v := by
  rw [intProj, hx.apply_colourProj hA, colourValue_colourIndex]

/-- A projection on an eigenvector. -/
theorem intProj_of_eigen {l : ℤ} {v : V} (hl : colourIndex l ≤ m)
    (hv : x v = colourValue A l • v) (t : ℤ) :
    intProj A m x t v = if colourIndex t = colourIndex l then v else 0 :=
  hx.colourProj_of_eigen hA hl (by rw [colourValue_colourIndex]; exact hv) _

/-- A vector in a colour is its own projection. -/
theorem intProj_self {l : ℤ} {v : V} (hl : colourIndex l ≤ m)
    (hv : x v = colourValue A l • v) : intProj A m x l v = v := by
  rw [hx.intProj_of_eigen hA hl hv, if_pos rfl]

variable (hy : SerreRelation A x y) {l : ℤ} {v : V} (hl : colourIndex l < m)
  (hv : x v = colourValue A l • v)
include hy hl hv

/-- **The image lies in the two neighbours.** -/
theorem apply_eq_add_int :
    y v = intProj A m x (l + 1) (y v) + intProj A m x (l - 1) (y v) := by
  have h := hx.apply_eq_add hA hy hl (v := v) (by rw [colourValue_colourIndex]; exact hv)
  unfold intProj
  by_cases h0 : 0 < l
  · rw [show colourIndex (l + 1) = colourIndex l + 1 by unfold colourIndex; split_ifs <;> omega,
      show colourIndex (l - 1) = colourIndex l - 1 by unfold colourIndex; split_ifs <;> omega]
    rw [add_comm]
    exact h
  by_cases h1 : l = 0
  · subst h1
    rw [add_comm]
    exact h
  · rw [show colourIndex (l + 1) = colourIndex l - 1 by unfold colourIndex; split_ifs <;> omega,
      show colourIndex (l - 1) = colourIndex l + 1 by unfold colourIndex; split_ifs <;> omega]
    exact h

/-- A colour which is no neighbour is not reached. -/
theorem intProj_apply_eq_zero {t : ℤ} (h1 : colourIndex t ≠ colourIndex (l + 1))
    (h2 : colourIndex t ≠ colourIndex (l - 1)) : intProj A m x t (y v) = 0 := by
  rw [hx.apply_eq_add_int hA hy hl hv, map_add, intProj, intProj, intProj,
    hx.colourProj_colourProj hA, hx.colourProj_colourProj hA, if_neg h1, if_neg h2, add_zero]

/-- **The relation of two-step paths.** -/
theorem int_path (hyx : SerreRelation A y x) (t : ℤ) :
    (colourValue A t + colourValue A l - powerValue A 2 * colourValue A (l + 1)) •
          intProj A m x t (y (intProj A m x (l + 1) (y v))) +
        (colourValue A t + colourValue A l - powerValue A 2 * colourValue A (l - 1)) •
          intProj A m x t (y (intProj A m x (l - 1) (y v))) =
      -(powerDiff A 2 ^ 2 * colourValue A l) • intProj A m x t v := by
  classical
  have h := hx.sum_path hA (by omega) hyx (i := colourIndex t) (j := colourIndex l) (v := v)
    (by rw [colourValue_colourIndex]; exact hv)
  rw [colourValue_colourIndex, colourValue_colourIndex] at h
  rw [intProj, ← h]
  have hne : colourIndex (l + 1) ≠ colourIndex (l - 1) := by
    rw [Ne, colourIndex_eq_iff]
    omega
  rw [← sum_congr_of_eq_on_inter (s₁ := {colourIndex (l + 1), colourIndex (l - 1)})
    (fun i _ hi => ?_) (fun i _ hi => ?_) fun _ _ _ => rfl, sum_pair hne, colourValue_colourIndex,
    colourValue_colourIndex]
  · rfl
  · rw [colourProj, colourProj, if_neg (c := i < m) (by simpa using hi), LinearMap.zero_apply,
      map_zero, map_zero, smul_zero]
  · simp only [mem_insert, mem_singleton, not_or] at hi
    have h0 := hx.intProj_apply_eq_zero hA hy hl hv (t := (i : ℤ))
      (by rw [colourIndex_natCast]; exact hi.1) (by rw [colourIndex_natCast]; exact hi.2)
    rw [intProj, colourIndex_natCast] at h0
    rw [h0, map_zero, map_zero, smul_zero]

end IsCurveOperator

end WRT.LarsenWang

end
