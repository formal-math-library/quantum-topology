import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.Exceptional
import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.Extension
import Canon.Lemmas.SharedLemmas.Switch.AffineSl2.Permutation

/-!
# Completeness of the list of modular invariants, on the official matrices

The proof in the library first classifies functions on shifted labels, with a second copy of the
matrices of types `D` and `E`, and then carries the result over. Here every step is about a modular
invariant and ends with one of the official matrices.
-/

open SharedLemmas.SlTwo

namespace AffineSl2

/-- **Completeness.** A modular invariant at positive level `k` is the identity, the matrix of type
`D_{k/2+2}` for even `k`, or the exceptional matrix of type `E₆`, `E₇` or `E₈` when `k` is `10`,
`16` or `28`. -/
theorem isModularInvariant_classification_switched (k : ℕ) (hk : 1 ≤ k)
    (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hZ : IsModularInvariant k Z) :
    Z = 1 ∨ (Even k ∧ Z = dSeriesMatrix k) ∨
      (∃ h : k = 10, Z = exceptionalE6.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h))) ∨
      (∃ h : k = 16, Z = exceptionalE7.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h))) ∨
      ∃ h : k = 28, Z = exceptionalE8.submatrix (Fin.cast (congrArg (· + 1) h))
        (Fin.cast (congrArg (· + 1) h)) := by
  rcases vacuumRow_cases hZ rfl (by omega) with
    h | ⟨h4, hl, h⟩ | ⟨hn, h7, h⟩ | ⟨hn, h11, h19, h29, h⟩
  · rcases eq_one_or_eq_dSeriesMatrix_of_single hZ rfl (by omega) h with hA | ⟨h4, hD⟩
    · exact .inl hA
    · exact .inr (.inl ⟨Nat.even_iff.2 (by omega), hD⟩)
  · rcases eq_dSeriesMatrix_or_eq_exceptionalE7_of_pair hZ rfl ⟨⟨h4, by omega⟩, hl, h⟩ with hD | hE
    · exact .inr (.inl ⟨Nat.even_iff.2 (by omega), hD⟩)
    · exact .inr (.inr (.inr (.inl hE)))
  · obtain rfl : k = 10 := by omega
    exact .inr (.inr (.inl ⟨rfl, eq_exceptionalE6 hZ h7 h⟩))
  · obtain rfl : k = 28 := by omega
    exact .inr (.inr (.inr (.inr ⟨rfl, eq_exceptionalE8 hZ h11 h19 h29 h⟩)))

end AffineSl2
