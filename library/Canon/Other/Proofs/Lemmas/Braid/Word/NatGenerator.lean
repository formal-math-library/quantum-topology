import Canon.Other.Proofs.Braid.Basic

/-!
# Artin's generators indexed by natural numbers

The generator with a natural number as index, extended by the identity outside the range, with the
braid relations.
-/

namespace Canon.BraidGroup

variable (n : ℕ)

/-- Artin's generator indexed by a natural number, extended by the identity. -/
def natGen (i : ℕ) : BraidGroup n := if h : i < n - 1 then σ ⟨i, h⟩ else 1

variable {n}

theorem natGen_of_lt {i : ℕ} (h : i < n - 1) : natGen n i = σ ⟨i, h⟩ := dif_pos h

theorem natGen_val (i : Fin (n - 1)) : natGen n (i : ℕ) = σ i := natGen_of_lt i.2

theorem commute_natGen {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Commute (natGen n i) (natGen n j) := by
  unfold natGen
  split_ifs with hi hj
  · exact commute_σ h
  all_goals simp

theorem natGen_braid {i : ℕ} (h : i + 2 < n) :
    natGen n i * natGen n (i + 1) * natGen n i =
      natGen n (i + 1) * natGen n i * natGen n (i + 1) := by
  rw [natGen_of_lt (by omega), natGen_of_lt (by omega)]
  exact σ_braid rfl

theorem inclusion_natGen {m : ℕ} (h : m ≤ n) {i : ℕ} (hi : i < m - 1) :
    inclusion h (natGen m i) = natGen n i := by
  rw [natGen_of_lt hi, inclusion_σ, natGen_of_lt (by omega)]

@[simp]
theorem toPerm_natGen_sq (n i : ℕ) : toPerm (natGen n i ^ 2) = 1 := by
  unfold natGen
  split_ifs <;> simp [pow_two]

end Canon.BraidGroup
