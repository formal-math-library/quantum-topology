import Canon.Lemmas.MelvinMorton.WeightShift

/-!
# Intertwining identities for the weights of a crossing

The weights `MelvinMorton.wpos` and `MelvinMorton.wneg` of a positive and of a negative
crossing satisfy the relations that express that the operator of a crossing on the labels
`(k, l)` of its two strands commutes with the lowering operator
`|k, l⟩ ↦ [k + 1] Q ^ l |k + 1, l⟩ + [l + 1] |k, l + 1⟩`, where `[j] = Q ^ j - 1`.

The proofs rest on the absorption identities `MelvinMorton.gaussBinom_absorb` of the Gaussian
binomial coefficients.

## Main statements

* `MelvinMorton.wpos_intertwine_zero`, `MelvinMorton.wpos_intertwine_succ`: the relations for
  a positive crossing.
* `MelvinMorton.wneg_intertwine_zero`, `MelvinMorton.wneg_intertwine_succ`: the relations for
  a negative crossing.
-/

namespace MelvinMorton

variable {R : Type*} [CommRing R]

/-- The relation between the weights of a positive crossing when no unit changes strands. -/
theorem wpos_intertwine_zero (t Q : Rˣ) (k l : ℕ) :
    ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ l * wpos t Q (k + 1) l 0 =
      wpos t Q k l 0 * ((Q : R) ^ (k + 1) - 1) := by
  have h1 : (Q : R) ^ l * ((Q⁻¹ : Rˣ) : R) ^ l = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  simp only [wpos, gaussBinom, Finset.range_zero, Finset.prod_empty, mul_one]
  rw [show l * (k + 1 + 1) = l * (k + 1) + l from by ring, pow_add]
  linear_combination ((Q : R) ^ (k + 1) - 1) * (t : R) ^ l * ((Q⁻¹ : Rˣ) : R) ^ (l * (k + 1)) * h1

/-- The relation between the weights of a positive crossing when `n + 1` units change
strands, for `n ≤ k`. -/
theorem wpos_intertwine_succ (t Q : Rˣ) (k l n : ℕ) (hn : n ≤ k) :
    ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ l * wpos t Q (k + 1) l (n + 1) +
        ((Q : R) ^ (l + 1) - 1) * wpos t Q k (l + 1) n =
      wpos t Q k l n * (((Q : R) ^ (l + n + 1) - 1) * (Q : R) ^ (k - n)) +
        wpos t Q k l (n + 1) * ((Q : R) ^ (k - n) - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hx : (Q : R) ^ l * ((Q⁻¹ : Rˣ) : R) ^ l = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hy : (Q : R) ^ (n + 1) * ((Q⁻¹ : Rˣ) : R) ^ (n + 1) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hi : gaussBinom (Q : R) (l + n + 1) (n + 1) * ((Q : R) ^ (n + 1) - 1) =
      gaussBinom (Q : R) (l + n) n * ((Q : R) ^ (l + n + 1) - 1) := by
    linear_combination -(gaussBinom_absorb (Q : R) l n).2
  have hii : gaussBinom (Q : R) (l + n + 1) n * ((Q : R) ^ (l + 1) - 1) =
      gaussBinom (Q : R) (l + n + 1) (n + 1) * ((Q : R) ^ (n + 1) - 1) := by
    linear_combination -(gaussBinom_absorb (Q : R) l n).1 + (gaussBinom_absorb (Q : R) l n).2
  have hP1 : ∏ a ∈ Finset.range (n + 1),
        (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (n + d + 1 - a)) =
      (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (n + d + 1)) *
        ∏ a ∈ Finset.range n, (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (n + d - a)) := by
    rw [Finset.prod_range_succ', mul_comm]
    simp
  have hP2 := Finset.prod_range_succ
    (fun a => (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (n + d - a))) n
  simp only [wpos]
  rw [hP1, hP2, Nat.add_sub_cancel_left, show l + (n + 1) = l + n + 1 from rfl,
    show l + 1 + n = l + n + 1 from by omega]
  generalize (∏ a ∈ Finset.range n, (1 - (t : R) * ((Q⁻¹ : Rˣ) : R) ^ (n + d - a))) = P
  generalize gaussBinom (Q : R) (l + n + 1) (n + 1) = A at hi hii ⊢
  generalize gaussBinom (Q : R) (l + n + 1) n = G2 at hii ⊢
  generalize gaussBinom (Q : R) (l + n) n = G1 at hi ⊢
  generalize ((Q⁻¹ : Rˣ) : R) = qi at hx hy ⊢
  generalize (Q : R) = q at hx hy hi hii ⊢
  generalize (t : R) = τ
  linear_combination
    (τ ^ l * qi ^ (l * (n + d + 1)) * P * (q ^ d * q ^ (n + 1) - 1) * A *
      (1 - τ * qi ^ d * qi ^ (n + 1))) * hx +
    (τ ^ l * qi ^ (l * (n + d + 1)) * P * τ * qi ^ d * qi ^ (n + 1)) * hii +
    (τ ^ l * qi ^ (l * (n + d + 1)) * P * q ^ d) * hi +
    (τ ^ l * qi ^ (l * (n + d + 1)) * P * A * τ * (qi ^ d - q ^ d * qi ^ d)) * hy

/-- The relation between the weights of a negative crossing when no unit changes strands. -/
theorem wneg_intertwine_zero (t Q : Rˣ) (k l : ℕ) :
    ((Q : R) ^ (l + 1) - 1) * wneg t Q k (l + 1) 0 =
      wneg t Q k l 0 * (((Q : R) ^ (l + 1) - 1) * (Q : R) ^ k) := by
  simp only [wneg, gaussBinom, Finset.range_zero, Finset.prod_empty, mul_one, Nat.sub_zero]
  rw [show k * (l + 1 + 1) = k * (l + 1) + k from by ring, pow_add]
  ring

/-- The relation between the weights of a negative crossing when `n + 1` units change
strands, for `n ≤ l`. -/
theorem wneg_intertwine_succ (t Q : Rˣ) (k l n : ℕ) (hn : n ≤ l) :
    ((Q : R) ^ (k + 1) - 1) * (Q : R) ^ l * wneg t Q (k + 1) l n +
        ((Q : R) ^ (l + 1) - 1) * wneg t Q k (l + 1) (n + 1) =
      wneg t Q k l (n + 1) * (((Q : R) ^ (l - n) - 1) * (Q : R) ^ (k + n + 1)) +
        wneg t Q k l n * ((Q : R) ^ (k + n + 1) - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hi : gaussBinom (Q : R) (k + n + 1) (n + 1) * ((Q : R) ^ (n + 1) - 1) =
      gaussBinom (Q : R) (k + n) n * ((Q : R) ^ (k + n + 1) - 1) := by
    linear_combination -(gaussBinom_absorb (Q : R) k n).2
  have hii : gaussBinom (Q : R) (k + n + 1) n * ((Q : R) ^ (k + 1) - 1) =
      gaussBinom (Q : R) (k + n + 1) (n + 1) * ((Q : R) ^ (n + 1) - 1) := by
    linear_combination -(gaussBinom_absorb (Q : R) k n).1 + (gaussBinom_absorb (Q : R) k n).2
  have hS1 : ∏ a ∈ Finset.range (n + 1),
        (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (n + e + 1 - a)) =
      (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (n + e + 1)) *
        ∏ a ∈ Finset.range n, (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (n + e - a)) := by
    rw [Finset.prod_range_succ', mul_comm]
    simp
  have hS2 := Finset.prod_range_succ
    (fun a => (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (n + e - a))) n
  simp only [wneg]
  rw [hS1, hS2, Nat.add_sub_cancel_left, show n + e + 1 - (n + 1) = e from by omega,
    show k + (n + 1) = k + n + 1 from rfl, show k + 1 + n = k + n + 1 from by omega]
  generalize (∏ a ∈ Finset.range n, (1 - ((t⁻¹ : Rˣ) : R) * (Q : R) ^ (n + e - a))) = S
  generalize gaussBinom (Q : R) (k + n + 1) (n + 1) = B at hi hii ⊢
  generalize gaussBinom (Q : R) (k + n + 1) n = G2 at hii ⊢
  generalize gaussBinom (Q : R) (k + n) n = G1 at hi ⊢
  generalize ((t⁻¹ : Rˣ) : R) = ti
  generalize (Q : R) = q at hi hii ⊢
  cases e with
  | zero =>
    rw [show n + 0 - (n + 1) = 0 from by omega]
    linear_combination (ti ^ k * q ^ k * S * ti * q ^ (n + 1)) * hii + (ti ^ k * q ^ k * S) * hi
  | succ e =>
    rw [show n + (e + 1) - (n + 1) = e from by omega]
    linear_combination
      (ti ^ k * q ^ (k * (e + 1)) * S * ti * q ^ (n + (e + 1) + k + (e + 1) + 1)) * hii +
      (ti ^ k * q ^ (k * (e + 1)) * S * q ^ k) * hi

end MelvinMorton
