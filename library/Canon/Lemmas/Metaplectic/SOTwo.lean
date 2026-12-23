/-
The weights of the simple objects of `SO(2r+1)₂` for every rank.
-/
import Canon.Lemmas.Metaplectic.RankOne
import Canon.Lemmas.Metaplectic.TypeB

/-!
# `SO(2r+1)₂`

The Cartan datum of type `B_r` at `q = exp (πi / 2(2r+1))` is `A₁` at `ℓ = 6` for `r = 1` and
has `ℓ = 2(2r+1)` with the lacing number `2` otherwise.

## Main results

* `Metaplectic.exists_isLevelTwoWeights_of_cartan_eq`: in both cases the weights of the alcove
  behave like the simple objects of `SO(2r+1)₂`.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Metaplectic

/-- The weights of the simple objects of `SO(2r+1)₂` in type `B_r`, for every `r ≥ 1`. -/
theorem exists_isLevelTwoWeights_of_cartan_eq (r : ℕ) (hr : 1 ≤ r) (C : CartanDatum (Fin r))
    (hcartan : C.cartan = (CartanMatrix.B r).transpose)
    (hd : ∀ i, C.d i = if i.val + 1 = r then 1 else 2) :
    ∃ (κ : ℕ) (hN : Odd (2 * r + 1)) (wt : Label (2 * r + 1) hN → Fin r → ℤ) (w : List (Fin r)),
      IsLevelTwoWeights C κ (2 * r + 1) wt w ∧ C.IsSimple ∧ C.dualCoxeterNumber ≤ κ ∧
        C.lacingNumber * κ = 2 * (2 * r + 1) := by
  obtain rfl : C = FiniteTypes.typeB r := by
    obtain ⟨A, d, h₁, h₂, h₃, h₄⟩ := C
    simp only at hcartan hd
    obtain rfl : A = (FiniteTypes.typeB r).cartan := hcartan
    obtain rfl : d = (FiniteTypes.typeB r).d := funext hd
    rfl
  obtain rfl | ⟨n, rfl⟩ : r = 1 ∨ ∃ n, r = n + 2 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · exact .inl (by omega)
    · exact .inr ⟨r - 2, by omega⟩
  · have h : FiniteTypes.typeB 1 = typeA 1 := by
      have h1 : (FiniteTypes.typeB 1).cartan = (typeA 1).cartan := by decide
      have h2 : (FiniteTypes.typeB 1).d = (typeA 1).d := by decide
      generalize FiniteTypes.typeB 1 = A at h1 h2
      cases A
      cases h1
      cases h2
      rfl
    rw [h]
    exact ⟨6, by decide, rankOneWeight, [0], isLevelTwoWeights_typeA_one_six,
      isSimple_typeA le_rfl, by rw [typeA_dualCoxeterNumber]; norm_num,
      by rw [typeA_lacingNumber le_rfl]⟩
  · have hN : Odd (2 * n + 5) := ⟨n + 2, by omega⟩
    obtain ⟨w, h⟩ := exists_isLevelTwoWeights_typeB n (hN := hN)
    have e : 2 * (n + 2) + 1 = 2 * n + 5 := by omega
    rw [e]
    exact ⟨2 * n + 5, hN, typeBWeight, w, h, FiniteTypes.isSimple_typeB,
      by rw [FiniteTypes.dualCoxeterNumber_typeB]; omega,
      by rw [FiniteTypes.lacingNumber_typeB]⟩

end Metaplectic
