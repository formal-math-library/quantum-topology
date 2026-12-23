/-
Sums over the consecutive faces of an arc of a triangular curve in a pair of pants.
-/
import Canon.Lemmas.Surface.PantsPattern.TriangularArc

/-!
# Sums over the consecutive faces of an arc

The faces `Surface.PantsPattern.arcFace p i n r l` crossed by an arc in a pair of pants come in
blocks: `r` turns of four faces around the first curve, the passage, and `s` turns of four
faces backwards around the second curve.  A quantity which is a sum, over the steps of the arc,
of a function of the two faces of the step is therefore `r` times its sum over a turn, plus its
sum over the passage, plus `s` times its sum over a backward turn.

## Main statements

* `Surface.PantsPattern.sum_arcFace_succ`: the sum of a function of two consecutive faces
  along an arc.
-/

namespace Surface

namespace PantsPattern

variable {P : Type*}

/-- In `Fin 3`, subtracting one is adding two. -/
private theorem sub_one_eq_add_two (j : Fin 3) : j - 1 = j + 2 := by
  fin_cases j <;> rfl

/-- The faces of the turns backwards repeat with the period four. -/
theorem arcFace_zero_add_four_mul (p : P) (j m : Fin 3) (l s : ℕ) :
    arcFace p j m 0 (l + 2 + 4 * s) = arcFace p j m 0 (l + 2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [show l + 2 + 4 * (s + 1) = l + 4 * s + 6 by omega, arcFace_zero_add_six,
      show l + 4 * s + 2 = l + 2 + 4 * s by omega, ih]

/-- A sum over `K + 4` numbers: the first four terms and the others. -/
private theorem sum_range_four_add {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ l ∈ Finset.range (K + 4), g l =
      g 0 + g 1 + g 2 + g 3 + ∑ l ∈ Finset.range K, g (l + 4) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  abel

/-- A sum over `K + 4` numbers: the last four terms and the others. -/
private theorem sum_range_add_four {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ l ∈ Finset.range (K + 4), g l =
      ∑ l ∈ Finset.range K, g l + (g K + g (K + 1) + g (K + 2) + g (K + 3)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  abel

/-- **(JUNCTION)** The sum of a function of two consecutive faces along an arc: `r` times the
sum over a turn around the first curve, the sum over the passage, and `s` times the sum over a
turn backwards around the second curve. -/
theorem sum_arcFace_succ {M : Type*} [AddCommMonoid M]
    (φ : P × (Bool ⊕ Fin 3) → P × (Bool ⊕ Fin 3) → M) (p : P) (i n : Fin 3) (r s : ℕ) :
    ∑ l ∈ Finset.range (4 * r + 4 * s + 2), φ (arcFace p i n r l) (arcFace p i n r (l + 1)) =
      r • (φ (p, .inr i) (p, .inl true) + φ (p, .inl true) (p, .inr (i - 1)) +
          φ (p, .inr (i - 1)) (p, .inl false) + φ (p, .inl false) (p, .inr i)) +
        (φ (p, .inr i) (p, .inl true) + φ (p, .inl true) (p, .inr n)) +
        s • (φ (p, .inr n) (p, .inl false) + φ (p, .inl false) (p, .inr (n - 1)) +
          φ (p, .inr (n - 1)) (p, .inl true) + φ (p, .inl true) (p, .inr n)) := by
  rw [sub_one_eq_add_two i, sub_one_eq_add_two n]
  induction r with
  | zero =>
    induction s with
    | zero =>
      rw [show 4 * 0 + 4 * 0 + 2 = 0 + 1 + 1 from rfl, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, arcFace_zero_right, arcFace_zero_one,
        arcFace_zero_two, zero_nsmul, zero_nsmul, zero_add, zero_add, add_zero]
    | succ s ih =>
      have e : ∀ u, arcFace p i n 0 (4 * 0 + 4 * s + 2 + u) = arcFace p i n 0 (u + 2) :=
        fun u => by
          rw [show 4 * 0 + 4 * s + 2 + u = u + 2 + 4 * s by omega, arcFace_zero_add_four_mul]
      calc ∑ l ∈ Finset.range (4 * 0 + 4 * (s + 1) + 2),
            φ (arcFace p i n 0 l) (arcFace p i n 0 (l + 1))
          = ∑ l ∈ Finset.range (4 * 0 + 4 * s + 2),
              φ (arcFace p i n 0 l) (arcFace p i n 0 (l + 1)) +
            (φ (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 0)) (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 1)) +
              φ (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 1))
                (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 2)) +
              φ (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 2))
                (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 3)) +
              φ (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 3))
                (arcFace p i n 0 (4 * 0 + 4 * s + 2 + 4))) :=
            sum_range_add_four (fun l => φ (arcFace p i n 0 l) (arcFace p i n 0 (l + 1))) _
        _ = _ := by
            rw [ih, e 0, e 1, e 2, e 3, e 4, arcFace_zero_two, arcFace_zero_three,
              arcFace_zero_four, arcFace_zero_five, arcFace_zero_add_six, arcFace_zero_two,
              succ_nsmul]
            abel
  | succ r ih =>
    rw [show 4 * (r + 1) + 4 * s + 2 = 4 * r + 4 * s + 2 + 4 by omega]
    calc ∑ l ∈ Finset.range (4 * r + 4 * s + 2 + 4),
          φ (arcFace p i n (r + 1) l) (arcFace p i n (r + 1) (l + 1))
        = φ (arcFace p i n (r + 1) 0) (arcFace p i n (r + 1) 1) +
            φ (arcFace p i n (r + 1) 1) (arcFace p i n (r + 1) 2) +
            φ (arcFace p i n (r + 1) 2) (arcFace p i n (r + 1) 3) +
            φ (arcFace p i n (r + 1) 3) (arcFace p i n (r + 1) (0 + 4)) +
          ∑ l ∈ Finset.range (4 * r + 4 * s + 2),
            φ (arcFace p i n (r + 1) (l + 4)) (arcFace p i n (r + 1) (l + 1 + 4)) :=
          sum_range_four_add
            (fun l => φ (arcFace p i n (r + 1) l) (arcFace p i n (r + 1) (l + 1))) _
      _ = φ (p, .inr i) (p, .inl true) + φ (p, .inl true) (p, .inr (i + 2)) +
            φ (p, .inr (i + 2)) (p, .inl false) + φ (p, .inl false) (p, .inr i) +
          ∑ l ∈ Finset.range (4 * r + 4 * s + 2),
            φ (arcFace p i n r l) (arcFace p i n r (l + 1)) := by
          rw [arcFace_zero_right, arcFace_succ_one, arcFace_succ_two, arcFace_succ_three,
            arcFace_succ_add_four, arcFace_zero_right]
          exact congrArg _ (Finset.sum_congr rfl fun l _ => by
            rw [arcFace_succ_add_four, arcFace_succ_add_four])
      _ = _ := by
          rw [ih, succ_nsmul]
          abel

end PantsPattern

end Surface
