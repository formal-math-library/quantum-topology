import Canon.Lemmas.ModularInvariant.SlTwo.Matrix

/-!
# Modular invariants on labels and on shifted labels

The classification of the modular invariants of affine `sl₂` works with a predicate
`ModularInvariant.SlTwo.IsInvariant n` on integer functions of two natural numbers. The official
`AffineSl2.IsModularInvariant k` is a predicate on complex matrices with the labels `0, …, k`. For
`n = k + 2` they agree once both labels are shifted by one. The official predicate says nothing
about values off the labels, where the other one asks them to be non-negative.

## Main results

* `SharedLemmas.isInvariant_iff_isModularInvariant`: a function is invariant exactly when it is
  non-negative and its matrix is a modular invariant.
* `SharedLemmas.isModularInvariant_iff_exists_isInvariant`: the modular invariants are the matrices
  of the invariant functions.
* `SharedLemmas.isInvariant_iff_of_lt_two`: for `n < 2` there are no labels and no level, and little
  is left of the condition.
-/

open AffineSl2 ModularInvariant.SlTwo

namespace SharedLemmas

variable {k : ℕ}

/-- A function on shifted labels is invariant exactly when its values are non-negative and its
matrix on the labels `0, …, k` is a modular invariant at level `k`. -/
theorem isInvariant_iff_isModularInvariant {Z : ℕ → ℕ → ℤ} :
    IsInvariant (k + 2) Z ↔ (∀ a b, 0 ≤ Z a b) ∧
      IsModularInvariant k (Matrix.of fun a b => (Z ((a : ℕ) + 1) ((b : ℕ) + 1) : ℂ)) := by
  refine ⟨fun h => ⟨h.nonneg, isModularInvariant_toMatrix h⟩, fun ⟨h₀, h⟩ => ?_⟩
  obtain ⟨z, hz, he⟩ := exists_isInvariant h
  have key : ∀ a b, 0 < a → a < k + 2 → 0 < b → b < k + 2 → Z a b = z a b := by
    intro a b ha₀ ha hb₀ hb
    have := congrFun (congrFun he ⟨a - 1, by omega⟩) ⟨b - 1, by omega⟩
    simpa only [toMatrix, Matrix.of_apply, Nat.sub_add_cancel ha₀, Nat.sub_add_cancel hb₀,
      Int.cast_inj] using this
  refine ⟨h₀, ?_, fun a b ha₀ ha hb₀ hb => ?_, fun a b ha₀ ha hb₀ hb => ?_⟩
  · rw [key 1 1 (by omega) (by omega) (by omega) (by omega), hz.vacuum]
  · rw [key a b ha₀ ha hb₀ hb]
    exact hz.sq_modEq a b ha₀ ha hb₀ hb
  · rw [Finset.sum_congr rfl fun c hc => by
        rw [key c b (Finset.mem_Ioo.1 hc).1 (Finset.mem_Ioo.1 hc).2 hb₀ hb],
      hz.comm a b ha₀ ha hb₀ hb]
    exact Finset.sum_congr rfl fun c hc => by
      rw [key a c ha₀ ha (Finset.mem_Ioo.1 hc).1 (Finset.mem_Ioo.1 hc).2]

/-- A matrix is a modular invariant at level `k` exactly when its entries are the values of an
invariant function, with both labels shifted by one. -/
theorem isModularInvariant_iff_exists_isInvariant {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} :
    IsModularInvariant k M ↔
      ∃ Z, IsInvariant (k + 2) Z ∧ ∀ a b, M a b = (Z ((a : ℕ) + 1) ((b : ℕ) + 1) : ℂ) := by
  refine ⟨fun h => ?_, fun ⟨Z, hZ, h⟩ => ?_⟩
  · obtain ⟨Z, hZ, rfl⟩ := exists_isInvariant h
    exact ⟨Z, hZ, fun _ _ => rfl⟩
  · convert (isInvariant_iff_isModularInvariant.1 hZ).2
    exact Matrix.ext h

/-- For `n < 2` no natural number lies strictly between `0` and `n`, and the condition on a
function only asks for non-negative values and the value `1` at `(1, 1)`. -/
theorem isInvariant_iff_of_lt_two {n : ℕ} (hn : n < 2) {Z : ℕ → ℕ → ℤ} :
    IsInvariant n Z ↔ (∀ a b, 0 ≤ Z a b) ∧ Z 1 1 = 1 :=
  ⟨fun h => ⟨h.nonneg, h.vacuum⟩, fun ⟨h₀, h₁⟩ => ⟨h₀, h₁,
    fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ => by omega⟩⟩

end SharedLemmas
