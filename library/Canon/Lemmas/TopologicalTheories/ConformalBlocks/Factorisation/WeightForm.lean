/-
The form of two weights of `sl N` in the two sets of coordinates.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The form of weights along the diagonal

For coordinates `a` at the simple coroots of `sl (m + 1)` the vector `diagonalCoordinates a` has
the successive differences `a` and the sum zero, and the form of two weights by the inverse
`min i j - i j / (m + 1)` of the Cartan matrix is the scalar product of these vectors; for a
weight and itself shifted by `2ρ` this is the Casimir value on a highest vector.

## Main results

* `FarTopology.ConformalBlocks.sum_min_form`.
* `FarTopology.ConformalBlocks.sum_min_form_casimir`.
-/

noncomputable section

namespace FarTopology.ConformalBlocks

variable {F : Type*} [Field F] [CharZero F] {m : ℕ}

/-- The coordinates along the diagonal of a weight given at the simple coroots. -/
def diagonalCoordinates (a : Fin m → F) (i : Fin (m + 1)) : F :=
  ∑ j : Fin m, ((if i.val ≤ j.val then 1 else 0) - ((j.val + 1 : ℕ) : F) / (m + 1 : ℕ)) * a j

/-- The successive differences of the diagonal coordinates. -/
theorem diagonalCoordinates_sub (a : Fin m → F) (i : Fin m) :
    diagonalCoordinates a i.castSucc - diagonalCoordinates a i.succ = a i := by
  rw [diagonalCoordinates, diagonalCoordinates, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · simp [sub_mul]
  · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rw [if_neg h.not_ge, if_neg ((Nat.lt_succ_of_le h.le).not_ge)]; ring
    · rw [if_pos h.le, if_pos (Nat.succ_le_of_lt h)]; ring

omit [CharZero F] in
/-- The number of indices up to `j`. -/
theorem sum_ite_le (j : Fin m) :
    ∑ i : Fin (m + 1), (if i.val ≤ j.val then (1 : F) else 0) = ((j.val + 1 : ℕ) : F) := by
  rw [Finset.sum_boole]
  congr 1
  calc (Finset.univ.filter fun i : Fin (m + 1) => i.val ≤ j.val).card
      = (Finset.Iic j.castSucc).card := by
        congr 1
        ext i
        simp [Fin.le_def]
    _ = j.val + 1 := by simp

/-- The diagonal coordinates have sum zero. -/
theorem sum_diagonalCoordinates (a : Fin m → F) : ∑ i, diagonalCoordinates a i = 0 := by
  simp only [diagonalCoordinates]
  rw [Finset.sum_comm, Finset.sum_eq_zero]
  intro j _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_ite_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)),
    sub_self, zero_mul]

/-- **The inverse Cartan matrix is the scalar product along the diagonal.** -/
theorem sum_min_form (a c : Fin m → F) :
    ∑ i : Fin m, ∑ j : Fin m, (((min i.val j.val + 1 : ℕ) : F) -
        ((i.val + 1) * (j.val + 1) : ℕ) / (m + 1 : ℕ)) * a i * c j =
      ∑ k, diagonalCoordinates a k * diagonalCoordinates c k := by
  have hm : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  simp only [diagonalCoordinates, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : ∑ k : Fin (m + 1), (if k.val ≤ i.val then (1 : F) else 0) *
      (if k.val ≤ j.val then 1 else 0) = ((min i.val j.val + 1 : ℕ) : F) := by
    rw [show min i.val j.val = (min i j).val from rfl, ← sum_ite_le (min i j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_mul, one_mul, zero_mul, ← ite_and]
    exact if_congr le_min_iff.symm rfl rfl
  have hk : ∀ (u v A B : F) (k : Fin (m + 1)),
      ((if k.val ≤ i.val then 1 else 0) - u) * A * (((if k.val ≤ j.val then 1 else 0) - v) * B) =
      ((if k.val ≤ i.val then (1 : F) else 0) * (if k.val ≤ j.val then 1 else 0) -
        v * (if k.val ≤ i.val then 1 else 0) - u * (if k.val ≤ j.val then 1 else 0) + u * v) *
          (A * B) := fun u v A B k => by ring
  simp only [hk, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hij, sum_ite_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The Casimir value by the inverse Cartan matrix.** -/
theorem sum_min_form_casimir (a : Fin m → F) :
    ∑ i : Fin m, ∑ j : Fin m, (((min i.val j.val + 1 : ℕ) : F) -
        ((i.val + 1) * (j.val + 1) : ℕ) / (m + 1 : ℕ)) * a i * (a j + 2) =
      ∑ i, (diagonalCoordinates a i ^ 2 + ∑ j ∈ Finset.univ.filter (i < ·),
        (diagonalCoordinates a i - diagonalCoordinates a j)) := by
  set l := diagonalCoordinates a
  set r := diagonalCoordinates fun _ : Fin m => (2 : F)
  have hr : ∀ i, r i = r 0 - 2 * (i.val : F) := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := diagonalCoordinates_sub (fun _ : Fin m => (2 : F)) i
      rw [Fin.val_succ]
      simp only [Fin.val_castSucc] at ih
      push_cast
      linear_combination ih - h
  have hr0 : r 0 = (m : F) := by
    have h := sum_diagonalCoordinates fun _ : Fin m => (2 : F)
    rw [Finset.sum_congr rfl fun i _ => hr i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun i => i) (m + 1), sub_eq_zero] at h
    have h2 : ((∑ i ∈ Finset.range (m + 1), i : ℕ) : F) * 2 = ((m + 1) * m : ℕ) := by
      exact_mod_cast Finset.sum_range_id_mul_two (m + 1)
    push_cast at h h2
    exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero m) (by linear_combination h + h2)
  have hleft : ∀ i j : Fin m, (((min i.val j.val + 1 : ℕ) : F) -
      ((i.val + 1) * (j.val + 1) : ℕ) / (m + 1 : ℕ)) * a i * (a j + 2) =
      (((min i.val j.val + 1 : ℕ) : F) -
        ((i.val + 1) * (j.val + 1) : ℕ) / (m + 1 : ℕ)) * a i * a j +
      (((min i.val j.val + 1 : ℕ) : F) -
        ((i.val + 1) * (j.val + 1) : ℕ) / (m + 1 : ℕ)) * a i * 2 := fun i j => mul_add _ _ _
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hleft i j]
  simp only [Finset.sum_add_distrib]
  rw [sum_min_form, sum_min_form a fun _ => (2 : F)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (sq _).symm) ?_
  -- each of the coordinates enters the differences once for each later and each earlier index
  have hswap : ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (i < ·), l j =
      ∑ j : Fin (m + 1), (j.val : F) * l j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j) (by simp)]
    simp [Fin.card_Iio, nsmul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (Finset.univ.filter (i < ·)).card = m - i.val := by
    rw [show Finset.univ.filter (i < ·) = Finset.Ioi i by ext; simp, Fin.card_Ioi]
    omega
  rw [hc, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  rw [show diagonalCoordinates (fun _ : Fin m => (2 : F)) i = r i from rfl, hr, hr0]
  ring

end FarTopology.ConformalBlocks
