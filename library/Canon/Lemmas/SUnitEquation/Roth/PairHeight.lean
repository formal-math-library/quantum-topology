import Mathlib.NumberTheory.Height.NumberField

/-!
# The height of a vector and the heights of its pairs of coordinates

The multiplicative height of a non-zero vector `b` with `n` coordinates in a number field is at
most the product, over the coordinates `j` different from a fixed coordinate `j₁` with
`b j₁ ≠ 0`, of the heights of the pairs `(b j, b j₁)`.  Hence one of these pairs has height at
least `H(b) ^ (1 / (n - 1))`.

## Main results

* `Height.mulHeight_le_prod_mulHeight₁`: `H(c) ≤ ∏ j ∈ s, H(c j)` for a vector `c` which is `1`
  outside the finite set `s` of coordinates.
* `Height.mulHeight_le_prod_mulHeight_pair`: `H(b) ≤ ∏ j ≠ j₁, H(b j, b j₁)`.
* `SUnitEquation.exists_pair_log_mulHeight_le`: a pair `(b j₂, b j₁)` of coordinates with
  `log H(b) ≤ (n - 1) log H(b j₂, b j₁)`.
-/

open Finset

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- The height of the vector with the coordinate `x` at the place `a` and `1` elsewhere is at
most the height of `x`. -/
theorem mulHeight_update_one_le [DecidableEq ι] (a : ι) (x : K) :
    mulHeight (Function.update (1 : ι → K) a x) ≤ mulHeight₁ x := by
  rw [mulHeight₁_eq_mulHeight]
  have h : Function.update (1 : ι → K) a x = ![x, 1] ∘ fun i => if i = a then 0 else 1 := by
    ext i
    by_cases hi : i = a <;> simp [hi]
  rw [h]
  exact mulHeight_comp_le _ _

/-- The height of a vector that is `1` outside a finite set `s` of coordinates is at most the
product of the heights of its coordinates in `s`. -/
theorem mulHeight_le_prod_mulHeight₁ [DecidableEq ι] (s : Finset ι) (c : ι → K) :
    mulHeight (fun i => if i ∈ s then c i else 1) ≤ ∏ j ∈ s, mulHeight₁ (c j) := by
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : ι => (1 : K)) = 1 from rfl]
  | insert a s ha ih =>
    have h : (fun i => if i ∈ insert a s then c i else 1) =
        (fun i => if i ∈ s then c i else 1) * Function.update (1 : ι → K) a (c a) := by
      ext i
      by_cases hi : i = a
      · subst hi
        simp [ha]
      · simp [hi]
    rw [h, Finset.prod_insert ha, mul_comm (mulHeight₁ (c a))]
    exact (mulHeight_mul_le _ _).trans (mul_le_mul ih (mulHeight_update_one_le a (c a))
      (mulHeight_pos _).le (Finset.prod_nonneg fun j _ => mulHeight₁_nonneg _))

/-- The height of a vector `b` with `b j₁ ≠ 0` is at most the product of the heights of the pairs
`(b j, b j₁)` over the coordinates `j ≠ j₁`. -/
theorem mulHeight_le_prod_mulHeight_pair [Fintype ι] [DecidableEq ι] (b : ι → K) {j₁ : ι}
    (hj₁ : b j₁ ≠ 0) :
    mulHeight b ≤ ∏ j ∈ Finset.univ.erase j₁, mulHeight ![b j, b j₁] := by
  have h : b = b j₁ • fun i => if i ∈ Finset.univ.erase j₁ then b i / b j₁ else 1 := by
    ext i
    by_cases hi : i = j₁
    · subst hi
      simp
    · simp [hi, mul_div_cancel₀ _ hj₁]
  conv_lhs => rw [h]
  rw [mulHeight_smul_eq_mulHeight _ hj₁]
  refine (mulHeight_le_prod_mulHeight₁ _ _).trans (le_of_eq ?_)
  exact Finset.prod_congr rfl fun j _ => mulHeight₁_div_eq_mulHeight _ _

end Height

namespace SUnitEquation

open Height

/-- A non-zero vector `b` with at least two coordinates in a number field has two different
coordinates `j₁`, `j₂` with `b j₁ ≠ 0` such that
`log H(b) ≤ (n - 1) log H(b j₂, b j₁)`, where `n` is the number of coordinates. -/
theorem exists_pair_log_mulHeight_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) (b : ι → K) (hb : b ≠ 0) :
    ∃ j₁ j₂ : ι, j₂ ≠ j₁ ∧ b j₁ ≠ 0 ∧
      Real.log (mulHeight b) ≤
        (Fintype.card ι - 1 : ℝ) * Real.log (mulHeight ![b j₂, b j₁]) := by
  classical
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.1 hb
  rw [Pi.zero_apply] at hj₁
  have hcard : (Finset.univ.erase j₁).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ]
  have hne : (Finset.univ.erase j₁).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  obtain ⟨j₂, hj₂, hmax⟩ := Finset.exists_max_image (Finset.univ.erase j₁)
    (fun j => mulHeight ![b j, b j₁]) hne
  refine ⟨j₁, j₂, Finset.ne_of_mem_erase hj₂, hj₁, ?_⟩
  have hle : mulHeight b ≤ mulHeight ![b j₂, b j₁] ^ (Fintype.card ι - 1) := by
    rw [← hcard]
    refine (mulHeight_le_prod_mulHeight_pair b hj₁).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun j _ => (mulHeight_pos _).le) hmax
  have hlog := Real.log_le_log (mulHeight_pos b) hle
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one] at hlog
  exact hlog

end SUnitEquation
