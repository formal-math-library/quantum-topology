import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Other.Proofs.Lemmas.Braid.Garside.Classical

/-!
# The half twist mirrors the positions

Conjugation by the half twist mirrors Artin's generators, and its permutation reverses the order
of the positions.

## Main results

* `Canon.BraidGroup.halfTwist_mul_σ`
* `Canon.BraidGroup.toPerm_halfTwist`
-/

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The half twist carries a generator to the mirrored one. -/
theorem halfTwist_mul_σ (i : Fin (n - 1)) :
    halfTwist n * σ i = σ (Fin.rev i) * halfTwist n := by
  have h := congrArg PositiveBraidMonoid.toBraidGroup
    (PositiveBraidMonoid.twist_mul_gen (n := n) (i := (i : ℕ)) i.isLt le_rfl)
  rw [map_mul, map_mul, PositiveBraidMonoid.toBraidGroup_twist_eq,
    PositiveBraidMonoid.gen_of_lt i.isLt,
    PositiveBraidMonoid.gen_of_lt (by omega : n - 1 - 1 - (i : ℕ) < n - 1),
    PositiveBraidMonoid.toBraidGroup_σ, PositiveBraidMonoid.toBraidGroup_σ] at h
  rw [h]
  congr 2
  ext
  rw [Fin.val_rev]
  dsimp only
  omega

/-- A row of generators rotates its positions by one place. -/
theorem toPerm_row (k : ℕ) (hk : k ≤ n - 1) (x : Fin n) :
    (toPerm (PositiveBraidMonoid.toBraidGroup (PositiveBraidMonoid.row n k)) x : ℕ) =
      if (x : ℕ) < k then (x : ℕ) + 1 else if (x : ℕ) = k then 0 else (x : ℕ) := by
  induction k generalizing x with
  | zero => simp [PositiveBraidMonoid.row]
  | succ k ih =>
    rw [PositiveBraidMonoid.row, map_mul, map_mul, Equiv.Perm.mul_apply, ih (by omega),
      PositiveBraidMonoid.gen_of_lt (by omega : k < n - 1), PositiveBraidMonoid.toBraidGroup_σ,
      toPerm_σ]
    simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

/-- The half twist reverses the order of the positions. -/
theorem toPerm_halfTwist (x : Fin n) : toPerm (halfTwist n) x = Fin.rev x := by
  have h : ∀ k, k ≤ n - 1 → ∀ y : Fin n,
      (toPerm (PositiveBraidMonoid.toBraidGroup (PositiveBraidMonoid.twist n k)) y : ℕ) =
        if (y : ℕ) ≤ k then k - (y : ℕ) else (y : ℕ) := by
    intro k
    induction k with
    | zero => intro _ y; simp [PositiveBraidMonoid.twist]
    | succ k ih =>
      intro hk y
      rw [PositiveBraidMonoid.twist, map_mul, map_mul, Equiv.Perm.mul_apply,
        toPerm_row (k + 1) hk, ih (by omega)]
      split_ifs <;> omega
  ext
  rw [← PositiveBraidMonoid.toBraidGroup_twist_eq, h (n - 1) le_rfl, if_pos (by omega),
    Fin.val_rev]
  omega

end Canon.BraidGroup
