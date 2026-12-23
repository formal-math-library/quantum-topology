import Canon.Lemmas.ModularInvariant.SlTwo.Exceptional
import Canon.Lemmas.ModularInvariant.SlTwo.Extension
import Canon.Lemmas.ModularInvariant.SlTwo.Permutation

/-!
# The classification of the invariants

## Main results

* `ModularInvariant.SlTwo.IsInvariant.classification`: every invariant is of type `A`, `D` or one
  of `E₆`, `E₇`, `E₈`.
-/

namespace ModularInvariant.SlTwo.IsInvariant

/-- Every invariant agrees on the labels `0 < a, b < n` with one of the candidates. -/
theorem classification {n : ℕ} {Z : ℕ → ℕ → ℤ} (hZ : IsInvariant n Z) (hn : 2 < n) :
    ∃ C : ℕ → ℕ → ℤ,
      (C = candA ∨ (n % 2 = 0 ∧ C = candD n) ∨ (n = 12 ∧ C = candE6) ∨ (n = 18 ∧ C = candE7) ∨
        (n = 30 ∧ C = candE8)) ∧
      ∀ a b, 0 < a → a < n → 0 < b → b < n → Z a b = C a b := by
  rcases hZ.vacuumRow_cases hn with h | ⟨h4, hl, h⟩ | ⟨rfl, h7, h⟩ | ⟨rfl, h11, h19, h29, h⟩
  · rcases hZ.eq_candA_or_candD_of_single hn h with hA | ⟨h4, hD⟩
    · exact ⟨candA, .inl rfl, hA⟩
    · exact ⟨candD n, .inr (.inl ⟨by omega, rfl⟩), hD⟩
  · rcases hZ.eq_candD_or_candE7_of_pair ⟨⟨h4, hn⟩, hl, h⟩ with hD | ⟨rfl, hE⟩
    · exact ⟨candD n, .inr (.inl ⟨by omega, rfl⟩), hD⟩
    · exact ⟨candE7, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩))), hE⟩
  · exact ⟨candE6, .inr (.inr (.inl ⟨rfl, rfl⟩)),
      fun _ _ ha₀ ha hb₀ hb => hZ.eq_candE6 h7 h ha₀ ha hb₀ hb⟩
  · exact ⟨candE8, .inr (.inr (.inr (.inr ⟨rfl, rfl⟩))),
      fun _ _ ha₀ ha hb₀ hb => hZ.eq_candE8 h11 h19 h29 h ha₀ ha hb₀ hb⟩

end ModularInvariant.SlTwo.IsInvariant
