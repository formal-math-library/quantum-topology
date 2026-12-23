import Canon.Lemmas.SmallIndexSubfactors.Vines.FamilyEquation

/-!
# The moduli of the spokes with one univalent branch

A stable quadruple spoke with one univalent branch and modulus `d`, `4 < d ^ 2 < 5`, has among
the lengths of its other three sides a `1`, one of `1`, `2`, `3` and any `k`; the graph equations
then make `d * cheb d k` a fixed rational multiple of `cheb d (k + 1)`. In `x = q ^ 2`,
`d = q + q⁻¹`, each of the three resulting relations is `x ^ (k + 3) * g x = g' x`, two families
of translates by the parity of `k`. The square of the modulus is cyclotomic only for the sides
`1, 1, 1`, the spoke of the `2221` subfactors.

## Main results

* `SmallIndexSubfactors.eq_one_of_oneLeaf_modulus`: the sides `1, 1, k` need `k = 1`.
* `SmallIndexSubfactors.notMem_of_oneLeaf_modulus_two`,
  `SmallIndexSubfactors.notMem_of_oneLeaf_modulus_three`: the sides `1, 2, k` and `1, 3, k` give
  no cyclotomic square.
-/

open Polynomial GapArithmetic

namespace SmallIndexSubfactors

namespace Translates

/-- The arms `1, 1, k`, the length `k + 1` even. -/
def oneLeafOneEven : Family where
  g := [-2, -3, -1, 1]
  m₀ := 2
  s := 1
  a := [-3, 0, 1]
  b := [-5, -6, 0, 1]
  den := 4
  pts := [(-8, -7), (-5, -3), (11, 12)]
  S := [(3, 7, 2), (12, 13, 2)]
  C := [(4, 13, 5), (5, 11, 3), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23,
    2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 37, 3), (20, 41, 2), (21, 127,
    25), (22, 23, 5), (24, 73, 7), (26, 53, 4), (28, 29, 2), (30, 31, 3), (36, 37, 2), (42, 43, 3)]
  ps := [2, 2, 5, 3, 2, 13, 7, 2, 5, 17, 2, 29, 5, 2, 5, 3, 2, 11, 5, 2, 5, 3, 2, 31, 13, 2, 7, 5,
    2, 23, 5, 2, 5, 3, 2, 31, 7, 2, 5, 3, 2, 23, 5, 2, 5, 5, 2, 11, 5]
  exc := [0]

/-- The arms `1, 1, k`, the length `k + 1` odd. -/
def oneLeafOneOdd : Family where
  g := [-2, -3, -1, 1]
  m₀ := 3
  s := 2
  a := [-4, -1, 1]
  b := [-1, -5, -1, 1]
  den := 5
  pts := [(-9, -8), (-2, -1), (14, 15)]
  S := [(3, 7, 2), (8, 17, 2)]
  C := [(4, 5, 2), (5, 11, 3), (6, 7, 3), (7, 29, 7), (9, 19, 4), (10, 11, 2), (11, 23, 2), (12, 13,
    2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (18, 19, 2), (20, 41, 2), (21, 127,
    25), (22, 23, 5), (24, 73, 7), (26, 53, 4), (28, 29, 2), (30, 31, 3), (36, 37, 2), (42, 43, 3)]
  ps := [3, 13, 2, 11, 7, 11, 3, 5, 2, 3, 11, 2, 5, 17, 2, 3, 19, 5, 3, 11, 2, 7, 5, 2, 3, 7, 2, 3,
    17, 13, 11, 13, 2, 3, 13, 2, 3, 5, 2, 7, 11, 11, 3, 13, 2, 3, 7, 2, 13]
  exc := []

/-- The arms `1, 2, k`, the length `k + 1` even. -/
def oneLeafTwoEven : Family where
  g := [-2, -3, -4, -2, -1, 1]
  m₀ := 4
  s := 1
  a := [-1, -6, -6, 0, 1]
  b := [1, 2, -6, -7, 0, 1]
  den := 8
  pts := [(-15, -14), (-11, -10), (-3, -2), (3, 4), (23, 24)]
  S := [(3, 7, 2), (18, 19, 2)]
  C := [(4, 5, 2), (5, 11, 3), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23,
    2), (12, 13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (17, 103, 8), (19, 191,
    5), (20, 41, 2), (21, 43, 9), (22, 23, 5), (24, 73, 7), (25, 101, 5), (26, 53, 4), (27, 109, 3),
    (28, 29, 2), (30, 31, 3), (32, 97, 19), (33, 67, 4), (34, 103, 3), (36, 37, 2), (38, 191, 11),
    (40, 41, 6), (42, 43, 3), (44, 89, 5), (48, 97, 2), (50, 101, 4), (54, 109, 12), (60, 61, 2),
    (66, 67, 2)]
  ps := [3, 5, 3, 3, 7, 19, 3, 37, 3, 3, 13, 3, 3, 7, 19, 3, 7, 3, 3, 11, 3, 3, 13, 19, 3, 13, 3, 3,
    37, 3, 3, 5, 7, 3, 11, 3, 3, 17, 3, 3, 7, 19, 3, 13, 3, 3, 5, 3]
  exc := []

/-- The arms `1, 2, k`, the length `k + 1` odd. -/
def oneLeafTwoOdd : Family where
  g := [-2, -3, -4, -2, -1, 1]
  m₀ := 3
  s := 2
  a := [-1, -4, -1, 1]
  b := [0, -2, -5, -1, 1]
  den := 5
  pts := [(-8, -7), (-3, -2), (-1, 1), (14, 15)]
  S := [(3, 7, 2), (4, 5, 2)]
  C := [(5, 11, 3), (6, 13, 4), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2), (12,
    13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (17, 103, 8), (18, 19, 2), (19,
    191, 5), (20, 41, 2), (21, 43, 9), (22, 23, 5), (24, 73, 7), (25, 101, 5), (26, 53, 4), (27,
    109, 3), (28, 29, 2), (30, 31, 3), (32, 97, 19), (33, 67, 4), (34, 103, 3), (36, 37, 2), (38,
    191, 11), (40, 41, 6), (42, 43, 3), (44, 89, 5), (48, 97, 2), (50, 101, 4), (54, 109, 12), (60,
    61, 2), (66, 67, 2)]
  ps := [7, 7, 5, 13, 29, 13, 7, 23, 5, 5, 13, 5, 7, 7, 5, 7, 11, 5, 7, 13, 29, 7, 29, 5, 13, 7, 11,
    7, 19, 5, 7, 11, 5, 17, 23, 13, 7, 7, 5, 5, 23, 5, 7, 23, 5, 11, 19]
  exc := []

/-- The arms `1, 3, k`, the length `k + 1` even. -/
def oneLeafThreeEven : Family where
  g := [-2, -5, -7, -7, -6, -3, 0, 1]
  m₀ := 4
  s := 1
  a := [3, -2, -12, -7, 1, 1]
  b := [-1, 7, 2, -13, -8, 1, 1]
  den := 20
  pts := [(-38, -37), (-33, -32), (-26, -25), (2, 3), (12, 13), (59, 60)]
  S := [(3, 7, 2), (5, 11, 3), (30, 31, 3)]
  C := [(4, 5, 2), (6, 7, 3), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2), (12, 13,
    2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 97, 8), (17, 103, 8), (18, 19, 2), (19, 191,
    5), (20, 41, 2), (21, 43, 9), (22, 23, 5), (23, 47, 2), (24, 73, 7), (25, 101, 5), (26, 53, 4),
    (27, 109, 3), (28, 29, 2), (29, 59, 3), (32, 97, 19), (33, 67, 4), (34, 103, 3), (35, 71, 2),
    (36, 37, 2), (38, 191, 11), (39, 79, 2), (40, 41, 6), (42, 43, 3), (44, 89, 5), (45, 181, 3),
    (46, 47, 5), (48, 97, 2), (50, 101, 4), (52, 53, 2), (54, 109, 12), (56, 113, 9), (58, 59, 2),
    (60, 61, 2), (66, 67, 2), (70, 71, 7), (72, 73, 5), (78, 79, 3), (84, 337, 9), (90, 181, 4)]
  ps := [13, 3, 13, 11, 5, 7, 11, 3, 19, 11, 11, 3, 11, 3, 13, 19, 5, 3, 11, 3, 17, 7, 5, 19, 11, 3,
    17, 11, 13, 3, 11, 3, 19, 7, 5, 3, 11, 3, 13, 11, 11, 7, 11, 3, 13, 7, 5, 3, 17, 3, 17, 7, 5, 3,
    11, 3, 13, 7, 13, 13, 11, 3, 19, 11, 5, 3, 11, 3, 17, 7, 11, 3, 7, 3, 17, 17, 5, 7]
  exc := []

/-- The arms `1, 3, k`, the length `k + 1` odd. -/
def oneLeafThreeOdd : Family where
  g := [-2, -5, -7, -7, -6, -3, 0, 1]
  m₀ := 5
  s := 2
  a := [1, 2, -6, -7, 0, 1]
  b := [-2, 5, 8, -6, -8, 0, 1]
  den := 40
  pts := [(-73, -72), (-56, -55), (-41, -39), (12, 13), (35, 36), (119, 120)]
  S := [(3, 7, 2), (5, 11, 3)]
  C := [(4, 5, 2), (6, 13, 4), (7, 29, 7), (8, 17, 2), (9, 19, 4), (10, 11, 2), (11, 23, 2), (12,
    13, 2), (13, 53, 10), (14, 29, 4), (15, 31, 7), (16, 17, 3), (17, 103, 8), (18, 19, 2), (19,
    191, 5), (20, 41, 2), (21, 43, 9), (22, 23, 5), (23, 47, 2), (24, 73, 7), (25, 101, 5), (26, 53,
    4), (27, 109, 3), (28, 29, 2), (29, 59, 3), (30, 31, 3), (32, 97, 19), (33, 67, 4), (34, 103,
    3), (35, 71, 2), (36, 37, 2), (38, 191, 11), (39, 79, 2), (40, 41, 6), (42, 43, 3), (44, 89, 5),
    (45, 181, 3), (46, 47, 5), (48, 97, 2), (50, 101, 4), (52, 53, 2), (54, 109, 12), (56, 113, 9),
    (58, 59, 2), (60, 61, 2), (66, 67, 2), (70, 71, 7), (72, 73, 5), (78, 79, 3), (84, 337, 9), (90,
    181, 4)]
  ps := [11, 5, 3, 7, 2, 7, 5, 11, 2, 13, 7, 3, 43, 7, 13, 7, 2, 3, 11, 7, 2, 5, 7, 7, 7, 7, 3, 23,
    2, 3, 11, 5, 13, 19, 7, 3, 5, 7, 3, 7, 2, 5, 11, 7, 2, 7]
  exc := []

/-- The check of `oneLeafOneEven`. -/
theorem oneLeafOneEven_check : oneLeafOneEven.check = true := by decide +kernel

/-- The check of `oneLeafOneOdd`. -/
theorem oneLeafOneOdd_check : oneLeafOneOdd.check = true := by decide +kernel

/-- The check of `oneLeafTwoEven`. -/
theorem oneLeafTwoEven_check : oneLeafTwoEven.check = true := by decide +kernel

/-- The check of `oneLeafTwoOdd`. -/
theorem oneLeafTwoOdd_check : oneLeafTwoOdd.check = true := by decide +kernel

/-- The check of `oneLeafThreeEven`. -/
theorem oneLeafThreeEven_check : oneLeafThreeEven.check = true := by decide +kernel

/-- The check of `oneLeafThreeOdd`. -/
theorem oneLeafThreeOdd_check : oneLeafThreeOdd.check = true := by decide +kernel

end Translates

/-- **The sides `1, 1, k`**: the square of the modulus is cyclotomic only for `k = 1`. -/
theorem eq_one_of_oneLeaf_modulus {d : ℝ} (hd : 2 < d) {k : ℕ} (hk : 1 ≤ k)
    (h : (d ^ 2 - 1) * (d * cheb d k) = (d ^ 4 - 4 * d ^ 2 + 1) * cheb d (k + 1))
    (hcyc : ((d ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) : k = 1 := by
  have hrel : aeval d (coeffPoly [0, -1, 0, 1]) * cheb d (k + 1 + 1) =
      aeval d (coeffPoly [-1, 0, 3]) * cheb d (k + 1) := by
    simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast, map_zero]
    rw [cheb_add_two]
    push_cast
    linear_combination -h
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h0 := Vines.mem_familyLengths Translates.oneLeafOneOdd_check (σ := [0, -1, 0, 1])
      (τ := [-1, 0, 3]) (c := [1]) (by decide +kernel) hd (r := 2) (by omega : 2 ≤ k + 1)
      (by simp only [Translates.oneLeafOneOdd]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafOneOdd, List.range_succ] at h0
  · have h0 := Vines.mem_familyLengths Translates.oneLeafOneEven_check (σ := [0, -1, 0, 1])
      (τ := [-1, 0, 3]) (c := [1]) (by decide +kernel) hd (r := 2) (by omega : 2 ≤ k + 1)
      (by simp only [Translates.oneLeafOneEven]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafOneEven, List.range_succ] at h0
    omega

/-- **The sides `1, 2, k`**: the square of the modulus is not cyclotomic. -/
theorem notMem_of_oneLeaf_modulus_two {d : ℝ} (hd : 2 < d) {k : ℕ} (hk : 2 ≤ k)
    (h : (d ^ 4 - 3 * d ^ 2 + 2) * (d * cheb d k) =
      (d ^ 6 - 6 * d ^ 4 + 9 * d ^ 2 - 3) * cheb d (k + 1)) :
    ((d ^ 2 : ℝ) : ℂ) ∉ maxCyclotomic ℂ := by
  intro hcyc
  have hrel : aeval d (coeffPoly [0, 2, 0, -3, 0, 1]) * cheb d (k + 1 + 1) =
      aeval d (coeffPoly [3, 0, -7, 0, 3]) * cheb d (k + 1) := by
    simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast, map_zero]
    rw [cheb_add_two]
    push_cast
    linear_combination -h
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h0 := Vines.mem_familyLengths Translates.oneLeafTwoOdd_check (σ := [0, 2, 0, -3, 0, 1])
      (τ := [3, 0, -7, 0, 3]) (c := [1]) (by decide +kernel) hd (r := 3)
      (by omega : 3 ≤ k + 1) (by simp only [Translates.oneLeafTwoOdd]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafTwoOdd, List.range_succ] at h0
  · have h0 := Vines.mem_familyLengths Translates.oneLeafTwoEven_check (σ := [0, 2, 0, -3, 0, 1])
      (τ := [3, 0, -7, 0, 3]) (c := [1]) (by decide +kernel) hd (r := 3)
      (by omega : 3 ≤ k + 1) (by simp only [Translates.oneLeafTwoEven]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafTwoEven, List.range_succ] at h0

/-- **The sides `1, 3, k`**: the square of the modulus is not cyclotomic. -/
theorem notMem_of_oneLeaf_modulus_three {d : ℝ} (hd : 2 < d) {k : ℕ} (hk : 3 ≤ k)
    (h : (d ^ 6 - 4 * d ^ 4 + 4 * d ^ 2 - 1) * (d * cheb d k) =
      (d ^ 8 - 7 * d ^ 6 + 14 * d ^ 4 - 8 * d ^ 2 + 1) * cheb d (k + 1)) :
    ((d ^ 2 : ℝ) : ℂ) ∉ maxCyclotomic ℂ := by
  intro hcyc
  have hrel : aeval d (coeffPoly [0, -1, 0, 4, 0, -4, 0, 1]) * cheb d (k + 1 + 1) =
      aeval d (coeffPoly [-1, 0, 7, 0, -10, 0, 3]) * cheb d (k + 1) := by
    simp only [coeffPoly, map_add, map_mul, aeval_X, eq_intCast, map_intCast, map_zero]
    rw [cheb_add_two]
    push_cast
    linear_combination -h
  rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
  · have h0 := Vines.mem_familyLengths Translates.oneLeafThreeOdd_check
      (σ := [0, -1, 0, 4, 0, -4, 0, 1]) (τ := [-1, 0, 7, 0, -10, 0, 3]) (c := [1])
      (by decide +kernel)
      hd (r := 4)
      (by omega : 4 ≤ k + 1) (by simp only [Translates.oneLeafThreeOdd]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafThreeOdd, List.range_succ] at h0
  · have h0 := Vines.mem_familyLengths Translates.oneLeafThreeEven_check
      (σ := [0, -1, 0, 4, 0, -4, 0, 1]) (τ := [-1, 0, 7, 0, -10, 0, 3]) (c := [1])
      (by decide +kernel)
      hd (r := 4)
      (by omega : 4 ≤ k + 1) (by simp only [Translates.oneLeafThreeEven]; omega) hrel hcyc
    simp [Vines.familyLengths, Translates.oneLeafThreeEven, List.range_succ] at h0

end SmallIndexSubfactors
