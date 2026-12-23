/-
Integer-valued functions of the linking integral of two strands on the complete resolutions of a
singular string link.
-/
import Canon.Lemmas.Tangle.StrandLinking

/-!
# The integer part of the linking number on a complete resolution

The linking integral of two strands of a string link changes by `8π` when a crossing of the two
strands is changed, so that its integer part after division by `8π` changes by `1`. The
alternating sum over a complete resolution of a function of this integer is therefore a forward
difference with step `1`; this gives invariants with values in any commutative ring whose
alternating sums are known: powers and an exponential.
-/

namespace TangleB

open Finset

/-- An iterated forward difference with step `c > 0` of a function of the integer part of
`x / c` is the iterated forward difference with step `1` of that function. -/
theorem fwdDiff_iter_comp_floor_div {R A : Type*} [Ring R] [AddCommGroup A] {c : ℝ} (hc : 0 < c)
    (g : R → A) (k : ℕ) (y : ℝ) :
    (fwdDiff c)^[k] (fun x : ℝ => g ((⌊x / c⌋ : ℤ) : R)) y =
      (fwdDiff (1 : R))^[k] g ((⌊y / c⌋ : ℤ) : R) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : (y + m • c) / c = y / c + m := by
    rw [nsmul_eq_mul]
    field_simp
  rw [e, Int.floor_add_natCast, nsmul_one, Int.cast_add, Int.cast_natCast]

/-- The integer part of the linking integral of the strands `i` and `j` of a tangle divided by
`8π`, as an element of a ring `R`. For a string link and `i ≠ j` it is an invariant of isotopy
with fixed end points. -/
noncomputable def linkingFloor (R : Type*) [Ring R] {n : ℕ} (i j : Fin n) (T : TangleB n 0) : R :=
  ((⌊T.strandLinking i j / (8 * Real.pi)⌋ : ℤ) : R)

/-- The integer part of the linking integral divided by `8π` is an invariant of string links up
to isotopy with fixed end points. -/
theorem IsStringLink.linkingFloor_eq_of_fixedEndIsotopic (R : Type*) [Ring R] {n : ℕ}
    {p : Fin n → ℝ} {T T' : TangleB n 0} (hT : T.IsStringLink p) (hT' : T'.IsStringLink p)
    (h : T.FixedEndIsotopic T') {i j : Fin n} (hij : i ≠ j) :
    linkingFloor R i j T = linkingFloor R i j T' := by
  unfold linkingFloor
  rw [hT.strandLinking_eq_of_fixedEndIsotopic hT' h hij]

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ}

/-- On a complete resolution of a singular string link with `k` double points, the alternating
sum of the `d`-th powers of the integer parts of the linking numbers of two distinct strings
vanishes for `d < k`. -/
theorem IsResolution.sum_linkingFloor_pow_eq_zero (R : Type*) [CommRing R]
    {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T)
    {i j : Fin n} (hij : i ≠ j) {d : ℕ} (hdk : d < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        linkingFloor R i j (T ε) ^ d = 0 := by
  have key := hT.sum_comp_strandLinking hij
    fun x : ℝ => (((⌊x / (8 * Real.pi)⌋ : ℤ) : R)) ^ d
  refine key.trans ?_
  split_ifs
  · rw [fwdDiff_iter_comp_floor_div (by positivity) (fun r : R => r ^ d),
      fwdDiff_iter_pow_eq_zero_of_lt hdk]
    rfl
  · rfl

/-- On a complete resolution of a singular string link all of whose `k` double points join the
strings `i` and `j`, the alternating sum of the `k`-th powers of the integer parts of the linking
numbers of these strings is `k!`. -/
theorem IsResolution.sum_linkingFloor_pow_self (R : Type*) [CommRing R]
    {K : SingularStringLink p k} {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T)
    {i j : Fin n} (hij : i ≠ j)
    (hmix : ∀ m, ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
      ((K.branch m true).1 = j ∧ (K.branch m false).1 = i)) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        linkingFloor R i j (T ε) ^ k = (k.factorial : R) := by
  have key := hT.sum_comp_strandLinking hij
    fun x : ℝ => (((⌊x / (8 * Real.pi)⌋ : ℤ) : R)) ^ k
  refine key.trans ?_
  rw [if_pos hmix, fwdDiff_iter_comp_floor_div (by positivity) (fun r : R => r ^ k),
    fwdDiff_iter_eq_factorial]
  simp

/-- On a complete resolution of a singular string link all of whose `k` double points join the
strings `i` and `j`, the alternating sum of the powers of `2` with exponent the integer part of
the linking number of these strings is its value on the all-negative resolution. -/
theorem IsResolution.sum_two_zpow_linkingFloor {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) {i j : Fin n} (hij : i ≠ j)
    (hmix : ∀ m, ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
      ((K.branch m true).1 = j ∧ (K.branch m false).1 = i)) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        (2 : ℚ) ^ (linkingFloor ℤ i j (T ε)) =
      (2 : ℚ) ^ (linkingFloor ℤ i j (T fun _ => false)) := by
  have key := hT.sum_comp_strandLinking hij
    fun x : ℝ => (2 : ℚ) ^ (((⌊x / (8 * Real.pi)⌋ : ℤ) : ℤ))
  have hiter : ∀ (m : ℕ) (z : ℤ), (fwdDiff (1 : ℤ))^[m] (fun r : ℤ => (2 : ℚ) ^ r) z =
      (2 : ℚ) ^ z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply']
      show (fwdDiff (1 : ℤ))^[m] (fun r : ℤ => (2 : ℚ) ^ r) (z + 1) -
        (fwdDiff (1 : ℤ))^[m] (fun r : ℤ => (2 : ℚ) ^ r) z = _
      rw [ih, ih, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
  have e := fwdDiff_iter_comp_floor_div (R := ℤ) (c := 8 * Real.pi) (by positivity)
    (fun r : ℤ => (2 : ℚ) ^ r) k ((T fun _ => false).strandLinking i j)
  simp only [Int.cast_id] at e
  refine key.trans ?_
  rw [if_pos hmix, e, hiter]
  rfl

end SingularStringLink

end TangleB
